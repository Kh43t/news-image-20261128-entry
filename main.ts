// Carrier for make.fun news-image-20261128.
//
// Validates the entry image shipped beside this file (PNG or JPEG,
// at most 1 MiB and 1024x1024), then copies it byte-for-byte to
// $MAKEFUN_OUTPUT_DIR/entry.png and proves the copy is identical.
// Node 22 standard library only; no network, no dependencies.

import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

const MAX_BYTES = 1048576;
const MAX_SIDE = 1024;

function fail(message: string): never {
  throw new Error(`entry check failed: ${message}`);
}

function sha256Hex(data: Buffer): string {
  return createHash("sha256").update(data).digest("hex");
}

// --- CRC-32 (IEEE 802.3), table built once at startup -------------------
const CRC_TABLE = new Uint32Array(256);
for (let n = 0; n < 256; n++) {
  let c = n;
  for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
  CRC_TABLE[n] = c >>> 0;
}

function crc32(data: Buffer): number {
  let c = 0xffffffff;
  for (const byte of data) c = CRC_TABLE[(c ^ byte) & 0xff] ^ (c >>> 8);
  return (c ^ 0xffffffff) >>> 0;
}

function u16be(buf: Buffer, off: number): number {
  return buf.readUInt16BE(off);
}

function u32be(buf: Buffer, off: number): number {
  return buf.readUInt32BE(off);
}

// --- PNG -----------------------------------------------------------------
// Walks every chunk, verifies each chunk CRC, reads dimensions from IHDR.
function inspectPng(buf: Buffer): { width: number; height: number } {
  const sig = Buffer.from([0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a]);
  if (!buf.subarray(0, 8).equals(sig)) fail("PNG signature mismatch");
  let pos = 8;
  let width = 0;
  let height = 0;
  let sawIhdr = false;
  while (pos + 8 <= buf.length) {
    const len = u32be(buf, pos);
    const type = buf.subarray(pos + 4, pos + 8).toString("ascii");
    const dataStart = pos + 8;
    const dataEnd = dataStart + len;
    if (dataEnd + 4 > buf.length) fail(`PNG chunk ${type} overruns the file`);
    const stored = u32be(buf, dataEnd);
    const actual = crc32(Buffer.concat([buf.subarray(pos + 4, pos + 8),
      buf.subarray(dataStart, dataEnd)]));
    if (stored !== actual) fail(`PNG chunk ${type} has a bad CRC`);
    if (type === "IHDR") {
      if (sawIhdr) fail("PNG has more than one IHDR");
      if (len !== 13) fail("PNG IHDR has the wrong length");
      sawIhdr = true;
      width = u32be(buf, dataStart);
      height = u32be(buf, dataStart + 4);
    }
    pos = dataEnd + 4;
    if (type === "IEND") break;
  }
  if (!sawIhdr) fail("PNG has no IHDR chunk");
  if (width === 0 || height === 0) fail("PNG has zero width or height");
  return { width, height };
}

// --- JPEG ----------------------------------------------------------------
// Walks every segment. Handles the entropy-coded scan after SOS, where
// 0xFF 0x00 is a stuffed byte and 0xFF 0xD0-0xD7 are restart markers that
// carry no length. Reads dimensions from the single SOF frame header.
function inspectJpeg(buf: Buffer): { width: number; height: number } {
  if (buf[0] !== 0xff || buf[1] !== 0xd8) fail("JPEG does not start with SOI");
  let pos = 2;
  let width = 0;
  let height = 0;
  let components = 0;
  let sofCount = 0;
  let sawEoi = false;
  while (pos + 1 < buf.length) {
    if (buf[pos] !== 0xff) fail(`JPEG marker expected at offset ${pos}`);
    let marker = buf[pos + 1];
    // Skip padding 0xFF bytes; a stuffed 0x00 is not a marker.
    while (marker === 0xff) {
      pos += 1;
      marker = buf[pos + 1];
    }
    if (marker === 0x00) fail("JPEG has a stuffed byte outside scan data");
    if (marker === 0xd9) {
      sawEoi = true;
      pos += 2;
      break;
    }
    if (marker === 0xd8) fail("JPEG has a second SOI");
    if (marker >= 0xd0 && marker <= 0xd7) {
      pos += 2; // restart marker: no length field
      continue;
    }
    if (marker === 0x01) {
      pos += 2; // TEM: no length field
      continue;
    }
    if (pos + 4 > buf.length) fail("JPEG segment header overruns the file");
    const segLen = u16be(buf, pos + 2);
    if (segLen < 2) fail(`JPEG segment 0x${marker.toString(16)} is too short`);
    const segStart = pos + 2;
    const segEnd = segStart + segLen;
    if (segEnd > buf.length) fail(`JPEG segment 0x${marker.toString(16)} overruns the file`);
    if (marker === 0xc0 || marker === 0xc1 || marker === 0xc2) {
      sofCount += 1;
      if (segLen < 8) fail("JPEG SOF segment is too short");
      const precision = buf[segStart + 2];
      if (precision !== 8) fail(`JPEG sample precision ${precision} is not 8`);
      height = u16be(buf, segStart + 3);
      width = u16be(buf, segStart + 5);
      // SOF layout: precision(1) height(2) width(2) components(1).
      components = buf[segStart + 7];
    }
    if (marker === 0xda) {
      // Start of scan: skip the entropy-coded data that follows.
      pos = segEnd;
      let p = pos;
      while (p + 1 < buf.length) {
        if (buf[p] !== 0xff) {
          p += 1;
          continue;
        }
        const next = buf[p + 1];
        if (next === 0x00) {
          p += 2; // stuffed byte: part of the image data
          continue;
        }
        if (next >= 0xd0 && next <= 0xd7) {
          p += 2; // restart marker inside the scan
          continue;
        }
        if (next === 0xff) {
          p += 1; // padding byte
          continue;
        }
        break; // a real marker begins here
      }
      pos = p;
      continue;
    }
    pos = segEnd;
  }
  if (!sawEoi) fail("JPEG has no EOI marker");
  if (pos !== buf.length) fail("JPEG has bytes after the EOI marker");
  if (sofCount !== 1) fail(`JPEG has ${sofCount} SOF markers, expected 1`);
  if (components !== 1 && components !== 3 && components !== 4) {
    fail(`JPEG has ${components} components, expected 1, 3 or 4`);
  }
  if (width === 0 || height === 0) fail("JPEG has zero width or height");
  return { width, height };
}

// --- main ----------------------------------------------------------------
function main(): void {
  const here = dirname(fileURLToPath(import.meta.url));
  const source = join(here, "entry.png");
  const buf = readFileSync(source);
  if (buf.length > MAX_BYTES) {
    fail(`file is ${buf.length} bytes, over the 1 MiB limit`);
  }
  let kind: string;
  let dims: { width: number; height: number };
  if (buf.length >= 8 && buf[0] === 0x89 && buf[1] === 0x50) {
    kind = "png";
    dims = inspectPng(buf);
  } else if (buf.length >= 2 && buf[0] === 0xff && buf[1] === 0xd8) {
    kind = "jpeg";
    dims = inspectJpeg(buf);
  } else {
    fail("file is neither a PNG nor a JPEG (magic bytes)");
  }
  if (dims.width > MAX_SIDE || dims.height > MAX_SIDE) {
    fail(`dimensions ${dims.width}x${dims.height} exceed 1024x1024`);
  }
  const outDir = process.env.MAKEFUN_OUTPUT_DIR ?? "out";
  mkdirSync(resolve(outDir), { recursive: true });
  const dest = join(resolve(outDir), "entry.png");
  writeFileSync(dest, buf);
  const back = readFileSync(dest);
  if (!back.equals(buf)) fail("output differs from the source image");
  console.log(
    `verified format=${kind} dimensions=${dims.width}x${dims.height} ` +
    `bytes=${buf.length} identical-to-source=yes sha256=${sha256Hex(buf)}`,
  );
}

main();
