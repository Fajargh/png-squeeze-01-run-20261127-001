# PNG Screenshot Squeezer

Lossless PNG re-encoder for 1280×720 RGBA screenshots (`node /bot/main.ts`,
one 60-second run over 8 instances).

How it squeezes:

1. **Colour-type reduction per instance** — palette (≤256 colours, count- or
   luminance-ordered), grey, grey+alpha, RGB, RGBA, or RGB/grey with a `tRNS`
   key for a single transparent colour.
2. **Per-row adaptive filtering** — each row picks the best of the five PNG
   filters by a min-sum heuristic or a log-cost (byte-entropy proxy)
   heuristic; the two are screened against each other with zlib level 6.
3. **Custom DEFLATE encoder** — lazy LZ77 matching over hash chains, optimal
   length-limited Huffman codes per 128 KiB block, dynamic-vs-fixed block
   choice, with a zlib level-6 stream as fallback when it is smaller.

Deterministic: all effort is budgeted by data size, never by the clock, so
two runs produce byte-identical output.
