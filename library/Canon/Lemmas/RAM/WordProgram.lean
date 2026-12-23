import Canon.Lemmas.RAM.Code

/-!
# The program for the word problem of the braid groups

The statements, in the language of `Canon.Lemmas.RAM.Code`, of Thurston's algorithm for the
word problem of the braid groups, in the form of `Canon.Lemmas.Braid.WordAlgorithm`. Only the
text of the program is here; that it computes the functions of that file, and how long it runs,
is proved in the files `Canon.Lemmas.RAM.WordProgram.*`.

## Variables

`0`: the number `n` of strands; `1`: the length of the word; `2`: the answer; `3`: the number
of letters still to be read; `4`: the number `m` of inverse letters read; `5`: the number of
factors; `6`: the index of the letter; `7`: the letter; `8`: the number of a factor; `9`: the
place of a factor in the array of factors; `10`, `22`: counters; `11`, `12`, `23`, `24`:
values in transit; `13`: the width of the blocks of a pass; `14`, `15`, `16`: the bounds of two
adjacent blocks; `17`, `18`, `19`: the places reached in the two blocks and in their merge;
`20`, `21`: the least first key and the greatest second key of the entries taken from the
high block; `25`: whether the next entry comes from the high block; `26`, `27`: the sign and
the shift of the table of a letter.

## Arrays

`0`: the letters of the word; `1`: the tables of the factors, one after the other; `2`, `3`:
the two columns of keys that are sorted, which hold the table of the simple braid that is
pushed through the factors and an inverse table; `4`, `5`: the merge of two blocks; `6`, `7`:
the greatest first keys and the least second keys of the ends of the low block.
-/

namespace RAM.WordProgram

open RAM

/-- From the letter in the variable `7` and the number `m` in the variable `4`: the index of
the letter, exchanged with `n - 2 - j` when `m` is odd, goes to the variable `6`; the sign and
the shift of its table go to the variables `26` and `27`; an inverse letter adds one to `m`. -/
def decode : Stmt :=
  Stmt.block [
    Stmt.ite Cmp.gt (Atom.var 7) (Atom.const 0)
      (Stmt.op 6 Op.sub (Atom.var 7) (Atom.const 1))
      (Stmt.block [Stmt.op 6 Op.sub (Atom.const 0) (Atom.var 7),
        Stmt.op 6 Op.sub (Atom.var 6) (Atom.const 1)]),
    Stmt.op 11 Op.div (Atom.var 4) (Atom.const 2),
    Stmt.op 11 Op.mul (Atom.var 11) (Atom.const 2),
    Stmt.ite Cmp.ne (Atom.var 11) (Atom.var 4)
      (Stmt.block [Stmt.op 12 Op.sub (Atom.var 0) (Atom.const 2),
        Stmt.op 6 Op.sub (Atom.var 12) (Atom.var 6)])
      Stmt.skip,
    Stmt.ite Cmp.gt (Atom.var 7) (Atom.const 0)
      (Stmt.block [Stmt.set 26 (Atom.const 1), Stmt.set 27 (Atom.const 0)])
      (Stmt.block [Stmt.set 26 (Atom.const (-1)),
        Stmt.op 27 Op.sub (Atom.var 0) (Atom.const 1),
        Stmt.op 4 Op.add (Atom.var 4) (Atom.const 1)])]

/-- The table of the letter with the index in the variable `6`, the sign in `26` and the shift
in `27` is written to the array `2`: the entry `p` is `sign * p + shift`, except that the
entries `j` and `j + 1` are exchanged. -/
def fillLetter : Stmt :=
  Stmt.block [
    Stmt.set 10 (Atom.const 0),
    Stmt.loop Cmp.lt (Atom.var 10) (Atom.var 0) (Stmt.block [
      Stmt.op 11 Op.mul (Atom.var 10) (Atom.var 26),
      Stmt.op 11 Op.add (Atom.var 11) (Atom.var 27),
      Stmt.store 2 (Atom.var 10) (Atom.var 11),
      Stmt.op 10 Op.add (Atom.var 10) (Atom.const 1)]),
    Stmt.op 11 Op.add (Atom.var 6) (Atom.const 1),
    Stmt.op 12 Op.mul (Atom.var 11) (Atom.var 26),
    Stmt.op 12 Op.add (Atom.var 12) (Atom.var 27),
    Stmt.store 2 (Atom.var 6) (Atom.var 12),
    Stmt.op 12 Op.mul (Atom.var 6) (Atom.var 26),
    Stmt.op 12 Op.add (Atom.var 12) (Atom.var 27),
    Stmt.store 2 (Atom.var 11) (Atom.var 12)]

/-- The inverse of the table of the factor at the place in the variable `9` is written to the
array `3`. -/
def invFactor : Stmt :=
  Stmt.block [
    Stmt.set 10 (Atom.const 0),
    Stmt.loop Cmp.lt (Atom.var 10) (Atom.var 0) (Stmt.block [
      Stmt.op 11 Op.add (Atom.var 9) (Atom.var 10),
      Stmt.load 12 1 (Atom.var 11),
      Stmt.store 3 (Atom.var 12) (Atom.var 10),
      Stmt.op 10 Op.add (Atom.var 10) (Atom.const 1)])]

/-- The array `2` is copied to the factor at the place in the variable `9`. -/
def storeFactor : Stmt :=
  Stmt.block [
    Stmt.set 10 (Atom.const 0),
    Stmt.loop Cmp.lt (Atom.var 10) (Atom.var 0) (Stmt.block [
      Stmt.op 11 Op.add (Atom.var 9) (Atom.var 10),
      Stmt.load 12 2 (Atom.var 10),
      Stmt.store 1 (Atom.var 11) (Atom.var 12),
      Stmt.op 10 Op.add (Atom.var 10) (Atom.const 1)])]

/-- The inverse of the table in the array `3` is written to the array `2`. -/
def invCarry : Stmt :=
  Stmt.block [
    Stmt.set 10 (Atom.const 0),
    Stmt.loop Cmp.lt (Atom.var 10) (Atom.var 0) (Stmt.block [
      Stmt.load 12 3 (Atom.var 10),
      Stmt.store 2 (Atom.var 12) (Atom.var 10),
      Stmt.op 10 Op.add (Atom.var 10) (Atom.const 1)])]

/-- For the low block between the places in the variables `14` and `15`: the greatest first
key and the least second key from each place of the block to its end are written to the arrays
`6` and `7`. -/
def suffixKeys : Stmt :=
  Stmt.block [
    Stmt.op 22 Op.sub (Atom.var 15) (Atom.const 1),
    Stmt.load 11 2 (Atom.var 22),
    Stmt.store 6 (Atom.var 22) (Atom.var 11),
    Stmt.load 12 3 (Atom.var 22),
    Stmt.store 7 (Atom.var 22) (Atom.var 12),
    Stmt.loop Cmp.gt (Atom.var 22) (Atom.var 14) (Stmt.block [
      Stmt.op 22 Op.sub (Atom.var 22) (Atom.const 1),
      Stmt.load 23 2 (Atom.var 22),
      Stmt.ite Cmp.gt (Atom.var 23) (Atom.var 11) (Stmt.set 11 (Atom.var 23)) Stmt.skip,
      Stmt.store 6 (Atom.var 22) (Atom.var 11),
      Stmt.load 24 3 (Atom.var 22),
      Stmt.ite Cmp.lt (Atom.var 24) (Atom.var 12) (Stmt.set 12 (Atom.var 24)) Stmt.skip,
      Stmt.store 7 (Atom.var 22) (Atom.var 12)])]

/-- The test of a round of the merge: the variable `25`, which holds `0`, becomes `1` when the
high block is not used up and either the low block is used up or the test of the merge holds
for the keys of the ends of the low block. -/
def mergeTest : Stmt :=
  Stmt.ite Cmp.lt (Atom.var 18) (Atom.var 16)
    (Stmt.ite Cmp.lt (Atom.var 17) (Atom.var 15)
      (Stmt.block [
        Stmt.load 11 6 (Atom.var 17),
        Stmt.ite Cmp.le (Atom.var 11) (Atom.var 20)
          (Stmt.block [
            Stmt.load 12 7 (Atom.var 17),
            Stmt.ite Cmp.le (Atom.var 21) (Atom.var 12) (Stmt.set 25 (Atom.const 1))
              Stmt.skip])
          Stmt.skip])
      (Stmt.set 25 (Atom.const 1)))
    Stmt.skip

/-- The move of a round of the merge: the next entry of the high block, when the variable `25`
holds `1`, or of the low block otherwise, is copied to the arrays `4` and `5`; after an entry of
the high block, the least first key and the greatest second key take the next entry of the high
block into account. -/
def mergeTake : Stmt :=
  Stmt.ite Cmp.eq (Atom.var 25) (Atom.const 1)
    (Stmt.block [
      Stmt.load 11 2 (Atom.var 18),
      Stmt.store 4 (Atom.var 19) (Atom.var 11),
      Stmt.load 12 3 (Atom.var 18),
      Stmt.store 5 (Atom.var 19) (Atom.var 12),
      Stmt.op 18 Op.add (Atom.var 18) (Atom.const 1),
      Stmt.ite Cmp.lt (Atom.var 18) (Atom.var 16)
        (Stmt.block [
          Stmt.load 11 2 (Atom.var 18),
          Stmt.ite Cmp.lt (Atom.var 11) (Atom.var 20) (Stmt.set 20 (Atom.var 11)) Stmt.skip,
          Stmt.load 12 3 (Atom.var 18),
          Stmt.ite Cmp.gt (Atom.var 12) (Atom.var 21) (Stmt.set 21 (Atom.var 12)) Stmt.skip])
        Stmt.skip])
    (Stmt.block [
      Stmt.load 11 2 (Atom.var 17),
      Stmt.store 4 (Atom.var 19) (Atom.var 11),
      Stmt.load 12 3 (Atom.var 17),
      Stmt.store 5 (Atom.var 19) (Atom.var 12),
      Stmt.op 17 Op.add (Atom.var 17) (Atom.const 1)])

/-- One round of the merge: the next entry, from the high block when the test of the merge
holds or the low block is used up, from the low block otherwise, is copied to the arrays `4`
and `5`. -/
def mergeRound : Stmt :=
  Stmt.block [
    Stmt.set 25 (Atom.const 0),
    mergeTest,
    mergeTake,
    Stmt.op 19 Op.add (Atom.var 19) (Atom.const 1)]

/-- The start of the merge: the places in the two blocks and in the merge, and the keys of the
first entry of the high block. -/
def mergeInit : Stmt :=
  Stmt.block [
    Stmt.set 17 (Atom.var 14),
    Stmt.set 18 (Atom.var 15),
    Stmt.set 19 (Atom.var 14),
    Stmt.load 20 2 (Atom.var 15),
    Stmt.load 21 3 (Atom.var 15)]

/-- The merge of the low block from `14` to `15` and the high block from `15` to `16`, into the
arrays `4` and `5`. -/
def mergeBlocks : Stmt :=
  Stmt.block [mergeInit, Stmt.loop Cmp.lt (Atom.var 19) (Atom.var 16) mergeRound]

/-- The merged entries between the places in the variables `14` and `16` are copied back from
the arrays `4` and `5` to the arrays `2` and `3`. -/
def copyBack : Stmt :=
  Stmt.block [
    Stmt.set 22 (Atom.var 14),
    Stmt.loop Cmp.lt (Atom.var 22) (Atom.var 16) (Stmt.block [
      Stmt.load 11 4 (Atom.var 22),
      Stmt.store 2 (Atom.var 22) (Atom.var 11),
      Stmt.load 12 5 (Atom.var 22),
      Stmt.store 3 (Atom.var 22) (Atom.var 12),
      Stmt.op 22 Op.add (Atom.var 22) (Atom.const 1)])]

/-- One pass of the sort, with blocks of the width in the variable `13`. -/
def sortPass : Stmt :=
  Stmt.block [
    Stmt.set 14 (Atom.const 0),
    Stmt.set 15 (Atom.var 13),
    Stmt.loop Cmp.lt (Atom.var 15) (Atom.var 0) (Stmt.block [
      Stmt.op 16 Op.add (Atom.var 15) (Atom.var 13),
      Stmt.ite Cmp.gt (Atom.var 16) (Atom.var 0) (Stmt.set 16 (Atom.var 0)) Stmt.skip,
      suffixKeys,
      mergeBlocks,
      copyBack,
      Stmt.set 14 (Atom.var 16),
      Stmt.op 15 Op.add (Atom.var 14) (Atom.var 13)])]

/-- The sort of the pairs of keys in the arrays `2` and `3`. -/
def sortKeys : Stmt :=
  Stmt.block [
    Stmt.set 13 (Atom.const 1),
    Stmt.loop Cmp.lt (Atom.var 13) (Atom.var 0) (Stmt.block [
      sortPass,
      Stmt.op 13 Op.mul (Atom.var 13) (Atom.const 2)])]

/-- The simple braid with its table in the array `2` is pushed through the factors, and what
is left of it becomes a new last factor. -/
def cascade : Stmt :=
  Stmt.block [
    Stmt.set 8 (Atom.const 0),
    Stmt.loop Cmp.lt (Atom.var 8) (Atom.var 5) (Stmt.block [
      Stmt.op 9 Op.mul (Atom.var 8) (Atom.var 0),
      invFactor,
      sortKeys,
      storeFactor,
      invCarry,
      Stmt.op 8 Op.add (Atom.var 8) (Atom.const 1)]),
    Stmt.op 9 Op.mul (Atom.var 5) (Atom.var 0),
    storeFactor,
    Stmt.op 5 Op.add (Atom.var 5) (Atom.const 1)]

/-- The letters are read from the right, and each is pushed through the factors. -/
def readWord : Stmt :=
  Stmt.block [
    Stmt.set 4 (Atom.const 0),
    Stmt.set 5 (Atom.const 0),
    Stmt.set 3 (Atom.var 1),
    Stmt.loop Cmp.gt (Atom.var 3) (Atom.const 0) (Stmt.block [
      Stmt.op 3 Op.sub (Atom.var 3) (Atom.const 1),
      Stmt.load 7 0 (Atom.var 3),
      decode,
      fillLetter,
      cascade])]

/-- The answer: `1` when the first `m` factors have the table of the reversal and the others
the table of the identity, `0` otherwise. -/
def checkFactors : Stmt :=
  Stmt.block [
    Stmt.set 2 (Atom.const 1),
    Stmt.set 8 (Atom.const 0),
    Stmt.loop Cmp.lt (Atom.var 8) (Atom.var 5) (Stmt.block [
      Stmt.op 9 Op.mul (Atom.var 8) (Atom.var 0),
      Stmt.set 10 (Atom.const 0),
      Stmt.loop Cmp.lt (Atom.var 10) (Atom.var 0) (Stmt.block [
        Stmt.op 11 Op.add (Atom.var 9) (Atom.var 10),
        Stmt.load 12 1 (Atom.var 11),
        Stmt.ite Cmp.lt (Atom.var 8) (Atom.var 4)
          (Stmt.block [Stmt.op 23 Op.sub (Atom.var 0) (Atom.const 1),
            Stmt.op 23 Op.sub (Atom.var 23) (Atom.var 10)])
          (Stmt.set 23 (Atom.var 10)),
        Stmt.ite Cmp.ne (Atom.var 12) (Atom.var 23) (Stmt.set 2 (Atom.const 0)) Stmt.skip,
        Stmt.op 10 Op.add (Atom.var 10) (Atom.const 1)]),
      Stmt.op 8 Op.add (Atom.var 8) (Atom.const 1)])]

/-- The whole program: from `n` in the variable `0`, the length of the word in the variable
`1` and its letters in the array `0`, to the answer in the variable `2`. -/
def main : Stmt :=
  Stmt.seq readWord checkFactors

end RAM.WordProgram
