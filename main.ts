// PNG screenshot squeezer: lossless re-encode of 1280x720 RGBA screenshots.
//
// Strategy (written from scratch for this bounty):
//  1. Colour-type reduction per instance: palette (<=256 colours), grey, grey+alpha,
//     RGB, RGBA, or RGB/grey + a tRNS key for a single transparent colour.
//  2. Per-row adaptive PNG filter choice: min-sum and a log-cost (entropy proxy)
//     heuristic, screened against each other with zlib level 6.
//  3. A custom DEFLATE encoder: lazy LZ77 matching over hash chains, optimal
//     (length-limited) Huffman codes per block, block splitting, dynamic-vs-fixed
//     choice per block. Falls back to the zlib level-6 stream when it is smaller.
// Deterministic: all effort is budgeted by data size, never by the clock.
import { inflateSync, deflateSync, constants } from 'node:zlib';
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const W = 1280;
const H = 720;

// ---------- CRC-32 / Adler-32 ----------

const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();

function crc32(bytes, start, end) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

function adler32(bytes) {
  let a = 1;
  let b = 0;
  for (let i = 0; i < bytes.length; ) {
    const end = Math.min(bytes.length, i + 5552);
    for (; i < end; i++) {
      a += bytes[i];
      b += a;
    }
    a %= 65521;
    b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

// ---------- PNG read / write ----------

const SIG = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);

function pngOf(chunks) {
  let size = SIG.length;
  for (const [, data] of chunks) size += 12 + data.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set(SIG, 0);
  let at = SIG.length;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    for (let i = 0; i < 4; i++) out[at + 4 + i] = type.charCodeAt(i);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}

function ihdrOf(width, height, colourType) {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, width);
  v.setUint32(4, height);
  d[8] = 8;
  d[9] = colourType;
  return d;
}

function paeth(a, b, c) {
  const p = a + b - c;
  const pa = p > a ? p - a : a - p;
  const pb = p > b ? p - b : b - p;
  const pc = p > c ? p - c : c - p;
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}

// Decode a PNG file to RGBA. Handles colour types 0,2,3,4,6, bit depth 8, filters 0-4.
function decodePng(bytes) {
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = SIG.length;
  let header = null;
  let palette = null;
  let trns = null;
  const idat = [];
  let ended = false;
  while (at < bytes.length) {
    if (ended) throw new Error('bytes after IEND');
    const len = view.getUint32(at);
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (type === 'IHDR') {
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      header = { width: dv.getUint32(0), height: dv.getUint32(4), depth: data[8], colourType: data[9] };
    } else if (type === 'PLTE') palette = data;
    else if (type === 'tRNS') trns = data;
    else if (type === 'IDAT') idat.push(data);
    else if (type === 'IEND') ended = true;
  }
  if (!header || header.depth !== 8) throw new Error('bad header');
  const { width, height, colourType } = header;
  const ch = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 }[colourType];
  const stride = width * ch;
  const raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat));
  const samples = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const ft = raw[y * (stride + 1)];
    const src = y * (stride + 1) + 1;
    const o = y * stride;
    const p = o - stride;
    if (ft === 0) samples.set(raw.subarray(src, src + stride), o);
    else if (ft === 1) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (i >= ch ? samples[o + i - ch] : 0);
    } else if (ft === 2) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (y > 0 ? samples[p + i] : 0);
    } else if (ft === 3) {
      for (let i = 0; i < stride; i++) {
        samples[o + i] = raw[src + i] + (((i >= ch ? samples[o + i - ch] : 0) + (y > 0 ? samples[p + i] : 0)) >> 1);
      }
    } else if (ft === 4) {
      for (let i = 0; i < stride; i++) {
        const a = i >= ch ? samples[o + i - ch] : 0;
        const b = y > 0 ? samples[p + i] : 0;
        const c = y > 0 && i >= ch ? samples[p + i - ch] : 0;
        samples[o + i] = raw[src + i] + paeth(a, b, c);
      }
    } else throw new Error(`bad filter ${ft}`);
  }
  const n = width * height;
  const rgba = new Uint8Array(n * 4);
  if (colourType === 6) rgba.set(samples);
  else if (colourType === 2) {
    const key = trns === null ? -1 : (trns[1] << 16) | (trns[3] << 8) | trns[5];
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      rgba[d] = samples[s];
      rgba[d + 1] = samples[s + 1];
      rgba[d + 2] = samples[s + 2];
      rgba[d + 3] = ((samples[s] << 16) | (samples[s + 1] << 8) | samples[s + 2]) === key ? 0 : 255;
    }
  } else if (colourType === 0) {
    const key = trns === null ? -1 : trns[1];
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const g = samples[i];
      rgba[d] = rgba[d + 1] = rgba[d + 2] = g;
      rgba[d + 3] = g === key ? 0 : 255;
    }
  } else if (colourType === 4) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) {
      rgba[d] = rgba[d + 1] = rgba[d + 2] = samples[s];
      rgba[d + 3] = samples[s + 1];
    }
  } else {
    const entries = palette.length / 3;
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const e = samples[i];
      rgba[d] = palette[e * 3];
      rgba[d + 1] = palette[e * 3 + 1];
      rgba[d + 2] = palette[e * 3 + 2];
      rgba[d + 3] = trns !== null && e < trns.length ? trns[e] : 255;
    }
  }
  return { rgba, width, height };
}

// ---------- PNG filters ----------

function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) out.set(cur);
  else if (type === 1) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  } else if (type === 2) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]);
  } else if (type === 3) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
  } else {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
      out[i] = cur[i] - paeth(a, b, c);
    }
  }
}

function signedSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}

// Filter every row of `samples` by one fixed type, or by a per-row heuristic:
// 'minsum' (least sum of |signed byte|), 'pairs' (fewest distinct byte pairs),
// 'logcost' (least sum of -log2 byte frequency, frequencies taken from a
// first minsum pass), or 'brute' (least zlib level-4 bytes of the row, after
// the 32 KiB written before it — the kit scale's brute force).
function filterImage(samples, width, height, bpp, choose) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const trial = [];
  for (let t = 0; t < 5; t++) trial.push(new Uint8Array(stride));
  let logCost = null;
  const pairSeen = new Uint32Array(65536);
  let pairStamp = 0;
  if (choose === 'logcost') {
    // First pass: minsum, to learn byte frequencies of filtered data.
    const first = filterImage(samples, width, height, bpp, 'minsum');
    const freq = new Float64Array(256);
    for (let i = 0; i < first.length; i++) freq[first[i]]++;
    const total = first.length;
    logCost = new Int32Array(256);
    for (let v = 0; v < 256; v++) {
      logCost[v] = Math.round(-256 * Math.log2((freq[v] + 1) / (total + 256)));
    }
  }
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choose === 'number') {
      raw[at] = choose;
      filterRow(choose, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    let type = 0;
    let best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t]);
      let cost;
      if (choose === 'minsum') cost = signedSum(trial[t]);
      else if (choose === 'pairs') {
        cost = 0;
        const stamp = ++pairStamp;
        const row = trial[t];
        for (let i = 1; i < row.length; i++) {
          const pair = (row[i - 1] << 8) | row[i];
          if (pairSeen[pair] !== stamp) {
            pairSeen[pair] = stamp;
            cost++;
          }
        }
      } else if (choose === 'brute') {
        // Trial row behind its filter byte, compressed after the context.
        const buf = new Uint8Array(stride + 1);
        buf[0] = t;
        buf.set(trial[t], 1);
        const before = raw.subarray(Math.max(0, at - 32768), at);
        cost = deflateSync(buf, before.length === 0 ? { level: 4, memLevel: 9 } : { level: 4, memLevel: 9, dictionary: before }).length;
      } else {
        cost = 0;
        const lc = logCost;
        const row = trial[t];
        for (let i = 0; i < row.length; i++) cost += lc[row[i]];
      }
      if (cost < best) {
        best = cost;
        type = t;
      }
    }
    raw[at] = type;
    raw.set(trial[type], at + 1);
  }
  return raw;
}

// ---------- Image analysis / colour forms ----------

function analyse(rgba) {
  const n = rgba.length >>> 2;
  let opaque = true;
  let grey = true;
  const counts = new Map();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    const r = rgba[d];
    const g = rgba[d + 1];
    const b = rgba[d + 2];
    const a = rgba[d + 3];
    if (a !== 255) opaque = false;
    if (r !== g || r !== b) grey = false;
    if (!many) {
      const key = ((r << 24) | (g << 16) | (b << 8) | a) >>> 0;
      const k = counts.get(key);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(key, 1);
      } else counts.set(key, k + 1);
    }
  }
  let colours = null;
  if (!many) {
    colours = [...counts.entries()].map(([key, count]) => ({
      r: (key >>> 24) & 0xff,
      g: (key >>> 16) & 0xff,
      b: (key >>> 8) & 0xff,
      a: key & 0xff,
      word: key,
      count,
    }));
  }
  return { opaque, grey, colours };
}

// The one fully transparent value the image may key by tRNS instead of an
// alpha channel, or null. `grey` says the image is grey.
function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}

function paletteForm(rgba, colours, order) {
  const lum = (c) => 299 * c.r + 587 * c.g + 114 * c.b;
  const entries = [...colours].sort((x, y) => {
    const ta = x.a === 255 ? 1 : 0;
    const tb = y.a === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.a !== y.a) return x.a - y.a;
    if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
    return y.count - x.count || x.word - y.word;
  });
  const index = new Map(entries.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.r;
    plte[i * 3 + 1] = c.g;
    plte[i * 3 + 2] = c.b;
    if (c.a !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.a);
  const n = rgba.length >>> 2;
  const indices = new Uint8Array(n);
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    const key = ((rgba[d] << 24) | (rgba[d + 1] << 16) | (rgba[d + 2] << 8) | rgba[d + 3]) >>> 0;
    indices[i] = index.get(key);
  }
  return { colourType: 3, bpp: 1, samples: indices, plte, trns };
}

function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 3];
    } else {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 1];
      out[s + 2] = rgba[d + 2];
    }
  }
  return out;
}

function channelForm(rgba, opaque, grey) {
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct;
  let trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  return { colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns };
}

// ---------- DEFLATE: length / distance code tables ----------

const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];

// Lookup tables built once: length value -> [symbol, extraBits, extraValue].
const LEN_SYM = new Int32Array(259);
const LEN_EBITS = new Int32Array(259);
const LEN_EVAL = new Int32Array(259);
for (let s = 0; s < 29; s++) {
  const base = LEN_BASE[s];
  const top = s === 28 ? 258 : LEN_BASE[s + 1] - 1;
  for (let v = base; v <= top; v++) {
    LEN_SYM[v] = 257 + s;
    LEN_EBITS[v] = LEN_EXTRA[s];
    LEN_EVAL[v] = v - base;
  }
}
const DIST_SYM = new Int32Array(32769);
const DIST_EBITS = new Int32Array(32769);
const DIST_EVAL = new Int32Array(32769);
for (let s = 0; s < 30; s++) {
  const base = DIST_BASE[s];
  const top = s === 29 ? 32768 : DIST_BASE[s + 1] - 1;
  for (let v = base; v <= top; v++) {
    DIST_SYM[v] = s;
    DIST_EBITS[v] = DIST_EXTRA[s];
    DIST_EVAL[v] = v - base;
  }
}

// Fixed Huffman code lengths (RFC 1951).
const FIXED_LIT_LEN = new Int32Array(288);
for (let s = 0; s < 288; s++) FIXED_LIT_LEN[s] = s < 144 ? 8 : s < 256 ? 9 : s < 280 ? 7 : 8;
function fixedLitCode(sym) {
  if (sym < 144) return [0x30 + sym, 8];
  if (sym < 256) return [0x190 + sym - 144, 9];
  if (sym < 280) return [sym - 256, 7];
  return [0xc0 + sym - 280, 8];
}

// ---------- Huffman: length-limited code lengths ----------

// Build code lengths (max `maxBits`) from symbol frequencies. Uses a Huffman
// tree, then the zlib-style overflow fix when a length exceeds maxBits.
function buildLengths(freq, maxBits) {
  const n = freq.length;
  const lengths = new Int32Array(n);
  const syms = [];
  for (let s = 0; s < n; s++) if (freq[s] > 0) syms.push(s);
  if (syms.length === 0) return lengths;
  if (syms.length === 1) {
    lengths[syms[0]] = 1;
    return lengths;
  }
  // Huffman tree: nodes as [freq, symbol|-1, left, right]; simple sorted list.
  let nodes = syms.map((s) => ({ f: freq[s], s, l: null, r: null }));
  nodes.sort((a, b) => a.f - b.f || a.s - b.s);
  while (nodes.length > 1) {
    const a = nodes.shift();
    const b = nodes.shift();
    const m = { f: a.f + b.f, s: -1, l: a, r: b };
    let i = 0;
    while (i < nodes.length && (nodes[i].f < m.f || (nodes[i].f === m.f && nodes[i].s !== -1 && m.s === -1))) i++;
    nodes.splice(i, 0, m);
  }
  const depth = (node, d) => {
    if (node.s >= 0) lengths[node.s] = d;
    else {
      depth(node.l, d + 1);
      depth(node.r, d + 1);
    }
  };
  depth(nodes[0], 0);
  let maxLen = 0;
  for (const s of syms) if (lengths[s] > maxLen) maxLen = lengths[s];
  if (maxLen <= maxBits) return lengths;
  // Length-limit fix: clamp the counts, then repair the Kraft sum.
  // Work in units of 2^-maxBits: a complete code sums to 2^maxBits. Clamping
  // only shortens codes, so the clamped sum S is >= target; each repair step
  // below lowers S by exactly 1 while keeping the symbol count fixed:
  // split one code of length b into two of length b+1 (Kraft-neutral) and
  // drop one code of length maxBits (Kraft -1).
  const blCount = new Int32Array(maxBits + 1);
  for (const s of syms) blCount[Math.min(lengths[s], maxBits)]++;
  let S = 0;
  for (let b = 1; b <= maxBits; b++) S += blCount[b] * (1 << (maxBits - b));
  const T = 1 << maxBits;
  while (S > T) {
    let b = maxBits - 1;
    while (b > 0 && blCount[b] === 0) b--;
    if (b === 0) break; // cannot happen for a clamped complete code
    blCount[b]--;
    blCount[b + 1] += 2;
    blCount[maxBits]--;
    S -= 1;
  }
  // Reassign: most frequent symbols get the shortest lengths.
  const sorted = [...syms].sort((a, b) => freq[b] - freq[a] || a - b);
  let idx = 0;
  for (let b = 1; b <= maxBits; b++) {
    for (let k = 0; k < blCount[b]; k++) {
      if (idx < sorted.length) lengths[sorted[idx++]] = b;
    }
  }
  return lengths;
}

// Canonical Huffman codes from lengths: returns Int32Array of codes.
function canonicalCodes(lengths) {
  const maxBits = Math.max(0, ...lengths);
  const blCount = new Int32Array(maxBits + 1);
  for (let i = 0; i < lengths.length; i++) if (lengths[i] > 0) blCount[lengths[i]]++;
  const nextCode = new Int32Array(maxBits + 1);
  let code = 0;
  for (let b = 1; b <= maxBits; b++) {
    code = (code + blCount[b - 1]) << 1;
    nextCode[b] = code;
  }
  const codes = new Int32Array(lengths.length);
  for (let s = 0; s < lengths.length; s++) {
    if (lengths[s] > 0) codes[s] = nextCode[lengths[s]]++;
  }
  return codes;
}

// Reverse the low `len` bits of `code` (DEFLATE writes Huffman codes MSB-first).
function reverseBits(code, len) {
  let r = 0;
  for (let i = 0; i < len; i++) {
    r = (r << 1) | (code & 1);
    code >>>= 1;
  }
  return r;
}

// ---------- Bit writer ----------

class BitWriter {
  constructor() {
    this.bytes = [];
    this.acc = 0;
    this.nbits = 0;
  }
  write(value, len) {
    this.acc |= (value & ((1 << len) - 1)) << this.nbits;
    this.nbits += len;
    while (this.nbits >= 8) {
      this.bytes.push(this.acc & 0xff);
      this.acc >>>= 8;
      this.nbits -= 8;
    }
  }
  writeCode(code, len) {
    this.write(reverseBits(code, len), len);
  }
  finish() {
    if (this.nbits > 0) {
      this.bytes.push(this.acc & 0xff);
      this.acc = 0;
      this.nbits = 0;
    }
    return Uint8Array.from(this.bytes);
  }
}

// ---------- Lazy LZ77 parse ----------

const BLOCK = 262144; // filtered bytes per DEFLATE block
const MAX_CHAIN = 4096; // hash-chain candidates per position

function hash3(d, p) {
  return ((d[p] << 10) ^ (d[p + 1] << 5) ^ d[p + 2]) & 0xffff;
}

// Parse `data` into tokens. Longest-match lazy LZ77 over hash chains.
// Returns {sym, dist, len, ends} where ends[k] is the token count at the
// end of block k.
function parseTokens(data) {
  const n = data.length;
  const sym = [];
  const dist = [];
  const lenArr = [];
  const ends = [];
  const head = new Int32Array(65536).fill(-1);
  const prev = new Int32Array(n).fill(-1);
  let insertedUpTo = -1;
  const insertUpTo = (p) => {
    if (p >= n) p = n - 1;
    for (let q = insertedUpTo + 1; q <= p; q++) {
      const h = hash3(data, q);
      prev[q] = head[h];
      head[h] = q;
    }
    insertedUpTo = p;
  };
  // Bit cost of a match under fixed Huffman codes (for the worth check).
  const matchCost = (len, d) => FIXED_LIT_LEN[LEN_SYM[len]] + LEN_EBITS[len] + 5 + DIST_EBITS[d];
  // A match only pays when it costs less than the literals it covers.
  const worthwhile = (len, d) => len >= 3 && matchCost(len, d) < len * 8;
  // The longest match at `pos` (smallest distance on a tie: the chain walks
  // newest-first and only a strictly longer match replaces the best).
  const findMatch = (pos, maxLen) => {
    let bestLen = 0;
    let bestDist = 0;
    let cand = prev[pos];
    let count = 0;
    const limit = pos > 32768 ? pos - 32768 : -1;
    while (cand > limit && count < MAX_CHAIN) {
      count++;
      if (bestLen > 0 && data[cand + bestLen] !== data[pos + bestLen]) {
        cand = prev[cand];
        continue;
      }
      let l = 0;
      while (l < maxLen && data[cand + l] === data[pos + l]) l++;
      if (l > bestLen) {
        bestLen = l;
        bestDist = pos - cand;
        if (l >= maxLen) break;
        if (l >= 128) break;
      }
      cand = prev[cand];
    }
    return [bestLen, bestDist];
  };
  let nextBlockEnd = BLOCK;
  let pos = 0;
  while (pos < n) {
    insertUpTo(pos);
    const maxLen = Math.min(258, n - pos);
    let len1 = 0;
    let dist1 = 0;
    if (maxLen >= 3) [len1, dist1] = findMatch(pos, maxLen);
    if (!worthwhile(len1, dist1)) len1 = 0;
    if (len1 >= 3 && pos + 1 < n) {
      insertUpTo(pos + 1);
      const maxLen2 = Math.min(258, n - pos - 1);
      let len2 = 0;
      if (maxLen2 >= 3) [len2] = findMatch(pos + 1, maxLen2);
      if (len2 > len1) {
        sym.push(data[pos]);
        dist.push(0);
        lenArr.push(0);
        pos++;
        if (pos >= nextBlockEnd) {
          ends.push(sym.length);
          nextBlockEnd += BLOCK;
        }
        continue;
      }
    }
    if (len1 >= 3) {
      sym.push(LEN_SYM[len1]);
      dist.push(dist1);
      lenArr.push(len1);
      insertUpTo(pos + len1 - 1);
      pos += len1;
    } else {
      sym.push(data[pos]);
      dist.push(0);
      lenArr.push(0);
      pos++;
    }
    if (pos >= nextBlockEnd) {
      ends.push(sym.length);
      nextBlockEnd += BLOCK;
    }
  }
  while (ends.length < Math.ceil(n / BLOCK)) ends.push(sym.length);
  return { sym, dist, len: lenArr, ends };
}

// ---------- Block encoding ----------

const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

// RLE-encode a code-length sequence the way a dynamic header does, returning
// the (symbol, extraValue) pairs.
function rleCodeLengths(lens) {
  const out = [];
  let i = 0;
  while (i < lens.length) {
    const v = lens[i];
    let run = 1;
    while (i + run < lens.length && lens[i + run] === v) run++;
    if (v === 0) {
      let r = run;
      while (r >= 11) {
        const take = Math.min(r, 138);
        out.push([18, take - 11]);
        r -= take;
      }
      while (r >= 3) {
        const take = Math.min(r, 10);
        out.push([17, take - 3]);
        r -= take;
      }
      while (r > 0) {
        out.push([0, 0]);
        r--;
      }
    } else {
      out.push([v, 0]);
      let r = run - 1;
      while (r >= 3) {
        const take = Math.min(r, 6);
        out.push([16, take - 3]);
        r -= take;
      }
      while (r > 0) {
        out.push([v, 0]);
        r--;
      }
    }
    i += run;
  }
  return out;
}

// Cost in bits of encoding tokens [from, to) with the given literal and
// distance code lengths (excluding the block header).
function tokenBits(tokens, from, to, litLen, litCode, distLen, distCode) {
  let bits = 0;
  for (let i = from; i < to; i++) {
    const s = tokens.sym[i];
    bits += litLen[s];
    if (tokens.dist[i] > 0) {
      const l = tokens.len[i];
      bits += LEN_EBITS[l] + distLen[DIST_SYM[tokens.dist[i]]] + DIST_EBITS[tokens.dist[i]];
    }
  }
  return bits;
}

// Encode one block of tokens. `final` marks the last block of the stream.
function encodeBlock(bw, tokens, from, to, final) {
  // Frequencies.
  const litFreq = new Int32Array(288);
  const distFreq = new Int32Array(30);
  for (let i = from; i < to; i++) {
    litFreq[tokens.sym[i]]++;
    if (tokens.dist[i] > 0) distFreq[DIST_SYM[tokens.dist[i]]]++;
  }
  litFreq[256]++;
  // Fixed-block cost.
  let fixedBits = 3;
  for (let i = from; i < to; i++) {
    const s = tokens.sym[i];
    fixedBits += FIXED_LIT_LEN[s];
    if (tokens.dist[i] > 0) fixedBits += LEN_EBITS[tokens.len[i]] + 5 + DIST_EBITS[tokens.dist[i]];
  }
  fixedBits += FIXED_LIT_LEN[256];

  // Dynamic lengths.
  const litLen = buildLengths(litFreq, 15);
  let distLen = buildLengths(distFreq, 15);
  // A dynamic block needs at least one distance code; with no matches at
  // all, give two codes of length 1 (a complete code).
  let anyDist = false;
  for (let d = 0; d < 30; d++) if (distFreq[d] > 0) anyDist = true;
  if (!anyDist) {
    distLen = new Int32Array(30);
    distLen[0] = 1;
    distLen[1] = 1;
  }
  // Trim the alphabets: HLIT covers up to the highest used literal symbol,
  // HDIST up to the highest used distance symbol (at least 1 code each).
  let maxLit = 256;
  for (let s = 285; s > 256; s--) if (litFreq[s] > 0) { maxLit = s; break; }
  let maxDist = 0;
  for (let d = 29; d > 0; d--) if (distFreq[d] > 0) { maxDist = d; break; }
  const hlit = maxLit - 256; // HLIT+257 = maxLit+1 symbols
  const hdist = maxDist; // HDIST+1 = maxDist+1 symbols
  const seq = [];
  for (let s = 0; s <= maxLit; s++) seq.push(litLen[s]);
  for (let d = 0; d <= maxDist; d++) seq.push(distLen[d]);
  const rle = rleCodeLengths(seq);
  const clFreq = new Int32Array(19);
  for (const [s] of rle) clFreq[s]++;
  let clLen = buildLengths(clFreq, 7);
  // The code-length code must also be complete: with a single symbol, add a
  // second code of length 1.
  let clUsed = 0;
  for (let s = 0; s < 19; s++) if (clLen[s] > 0) clUsed++;
  if (clUsed === 1) {
    for (let s = 0; s < 19; s++) {
      if (clLen[s] === 0) {
        clLen[s] = 1;
        break;
      }
    }
  }
  // How many CL codes to transmit (at least 4, trim trailing zeros).
  let hclen = 19;
  while (hclen > 4 && clLen[CL_ORDER[hclen - 1]] === 0) hclen--;
  const clCode = canonicalCodes(clLen);
  let dynBits = 3 + 5 + 5 + 4 + 3 * hclen;
  for (const [s] of rle) dynBits += clLen[s];
  dynBits += tokenBits(tokens, from, to, litLen, null, distLen, null) + litLen[256];

  if (fixedBits <= dynBits) {
    // Fixed Huffman block.
    bw.write(final ? 1 : 0, 1);
    bw.write(1, 2);
    for (let i = from; i < to; i++) {
      const s = tokens.sym[i];
      const [code, len] = fixedLitCode(s);
      bw.writeCode(code, len);
      if (tokens.dist[i] > 0) {
        const l = tokens.len[i];
        bw.write(LEN_EVAL[l], LEN_EBITS[l]);
        const d = tokens.dist[i];
        bw.write(DIST_SYM[d], 5);
        bw.write(DIST_EVAL[d], DIST_EBITS[d]);
      }
    }
    const [code, len] = fixedLitCode(256);
    bw.writeCode(code, len);
    return;
  }
  // Dynamic Huffman block.
  const litCode = canonicalCodes(litLen);
  const distCode = canonicalCodes(distLen);
  bw.write(final ? 1 : 0, 1);
  bw.write(2, 2);
  bw.write(hlit, 5);
  bw.write(hdist, 5);
  bw.write(hclen - 4, 4);
  for (let k = 0; k < hclen; k++) bw.write(clLen[CL_ORDER[k]], 3);
  for (const [s, extra] of rle) {
    bw.writeCode(clCode[s], clLen[s]);
    if (s === 16) bw.write(extra, 2);
    else if (s === 17) bw.write(extra, 3);
    else if (s === 18) bw.write(extra, 7);
  }
  for (let i = from; i < to; i++) {
    const s = tokens.sym[i];
    bw.writeCode(litCode[s], litLen[s]);
    if (tokens.dist[i] > 0) {
      const l = tokens.len[i];
      bw.write(LEN_EVAL[l], LEN_EBITS[l]);
      const d = tokens.dist[i];
      bw.writeCode(distCode[DIST_SYM[d]], distLen[DIST_SYM[d]]);
      bw.write(DIST_EVAL[d], DIST_EBITS[d]);
    }
  }
  bw.writeCode(litCode[256], litLen[256]);
}

// DEFLATE `data` with the custom encoder, wrapped as a zlib stream.
function deflateCustom(data) {
  const tokens = parseTokens(data);
  const bw = new BitWriter();
  const nBlocks = tokens.ends.length;
  let from = 0;
  for (let b = 0; b < nBlocks; b++) {
    const to = tokens.ends[b];
    encodeBlock(bw, tokens, from, to, b === nBlocks - 1);
    from = to;
  }
  const body = bw.finish();
  const out = new Uint8Array(2 + body.length + 4);
  out[0] = 0x78;
  out[1] = 0x9c;
  out.set(body, 2);
  new DataView(out.buffer).setUint32(2 + body.length, adler32(data));
  return out;
}

// ---------- Candidate screening and per-image processing ----------

const SCREEN = { level: 6, memLevel: 8, strategy: constants.Z_DEFAULT_STRATEGY };

function chunkBytes(form) {
  return (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);
}

// Screen one form/filter choice with zlib level 6; returns {data, zlib, bytes}.
function screenChoice(form, choice) {
  const data = filterImage(form.samples, W, H, form.bpp, choice);
  const zlib = deflateSync(data, SCREEN);
  return { form, data, zlib, bytes: zlib.length + chunkBytes(form) };
}

function pngOfForm(form, idat) {
  const chunks = [['IHDR', ihdrOf(W, H, form.colourType)]];
  if (form.plte !== null) chunks.push(['PLTE', form.plte]);
  if (form.trns !== null) chunks.push(['tRNS', form.trns]);
  chunks.push(['IDAT', idat]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return pngOf(chunks);
}

function processImage(rgba) {
  const { opaque, grey, colours } = analyse(rgba);
  let best = null;
  const consider = (cand) => {
    if (best === null || cand.bytes < best.bytes) best = cand;
  };
  if (colours !== null) {
    for (const order of ['count', 'luminance']) {
      const form = paletteForm(rgba, colours, order);
      consider(screenChoice(form, 0));
      consider(screenChoice(form, 'minsum'));
      if (order === 'luminance') consider(screenChoice(form, 'brute'));
    }
    if (grey) {
      const form = channelForm(rgba, opaque, grey);
      for (const choice of [0, 1, 2, 3, 4, 'minsum', 'pairs', 'logcost', 'brute']) consider(screenChoice(form, choice));
    }
  } else {
    const form = channelForm(rgba, opaque, grey);
    for (const choice of [0, 1, 2, 3, 4, 'minsum', 'pairs', 'logcost', 'brute']) consider(screenChoice(form, choice));
  }
  // Custom DEFLATE on the winner; keep the smallest of it, the zlib
  // level-6 screening stream, and a zlib level-9 stream.
  const custom = deflateCustom(best.data);
  const z9 = deflateSync(best.data, { level: 9, memLevel: 9 });
  let idat = best.zlib;
  if (custom.length < idat.length) idat = custom;
  if (z9.length < idat.length) idat = z9;
  return pngOfForm(best.form, idat);
}

// ---------- Main ----------

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const { rgba, width, height } = decodePng(new Uint8Array(readFileSync(join(I, id, 'image.png'))));
  if (width !== W || height !== H) throw new Error(`${id}: unexpected size ${width}x${height}`);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'image.png'), processImage(rgba));
}
