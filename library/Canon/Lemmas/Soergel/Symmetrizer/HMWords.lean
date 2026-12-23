/-
The braids of the computation of Hogancamp and Mellit, as braids of words.
-/
import Canon.Lemmas.Braid.HMWords
import Canon.Lemmas.Soergel.Symmetrizer.Words

/-!
# The braids of the pairs of Hogancamp and Mellit

The identities between the words `Garside.hmWord v w` of the pairs of sequences of Hogancamp and
Mellit, as equalities of braids on `N` strands, in the form in which the moves on the complexes
of words with a symmetrizer on the first strands apply: a conjugation is written
`g ++ u ++ Symmetrizer.inv g`, a strand that crosses the strands of the symmetrizer is a rising or
falling word at the end or at the head of the word, and a generator of the last two strands
stands alone between two words on one strand less.

With `l` ones in both sequences, `m` zeros in `v` and `n` zeros in `w`:

* `Soergel.Symmetrizer.mk_word_hmWord_append_false_true`: the word of `(v0, w1)` is the word of
  `(v, 1w)` moved by one strand, followed by `σ_0 ⋯ σ_{l-1}`.
* `Soergel.Symmetrizer.mk_word_hmWord_append_true_false`,
  `Soergel.Symmetrizer.mk_word_hmWord_true_cons_conj`: the word of `(v1, w0)` is conjugate to
  `σ_{l-1} ⋯ σ_0` followed by a word moved by one strand, which is conjugate to the word of
  `(1v, w)`.
* `Soergel.Symmetrizer.mk_word_hmWord_append_false_false`: the word of `(v0, w0)` is a word `U`
  followed by `σ_{l-1} ⋯ σ_0 σ_0 ⋯ σ_{l-1}`;
  `Soergel.Symmetrizer.mk_word_append_fallingNat_conj`,
  `Soergel.Symmetrizer.mk_word_hmWord_true_cons_true_cons`: `U` is conjugate to a word with one
  generator of the last two strands, which without that generator is a word of `(1v, 1w)`;
  `Soergel.Symmetrizer.mk_word_hmWord_false_cons_false_cons`,
  `Soergel.Symmetrizer.mk_word_hmWord_true_cons_true_cons_conj`: so is the word of `(0v, 0w)`, up
  to a conjugation.
* `Soergel.Symmetrizer.mk_word_hmWord_replicate_false`: the word of the pair `(0ⁿ, 0ᵐ)` is a
  word of the crossing `Braid.blockCrossing m n` of two cables.
-/

namespace Soergel

namespace Symmetrizer

open Garside Braid

/-- The word of the crossing of two cables is a word of `Braid.blockCrossing m n`. -/
theorem mk_word_blockCrossingWord (m n : ℕ) :
    BraidGroup.mk (m + n) (FreeGroup.mk (word (m + n) (blockCrossingWord 0 m n))) =
      Braid.blockCrossing m n := by
  rw [mk_word, evalWord_blockCrossingWord_zero, Braid.blockCrossing_eq_blockProd]

/-- **The word of a pair of sequences of zeros**, `(0ⁿ, 0ᵐ)`, is a word of the crossing of a
cable of `m` strands and a cable of `n` strands. -/
theorem mk_word_hmWord_replicate_false (m n : ℕ) :
    BraidGroup.mk (m + n) (FreeGroup.mk (word (m + n)
        (hmWord (List.replicate n false) (List.replicate m false)))) =
      Braid.blockCrossing m n := by
  rw [hmWord_replicate_false, mk_word_blockCrossingWord]

variable {N : ℕ} {v w : List Bool}

/-- **The braid of `(v0, w1)`** is the braid of `(v, 1w)` moved by one strand, followed by a
strand that crosses the strands of the ones (Hogancamp–Mellit, Lemma 3.7). -/
theorem mk_word_hmWord_append_false_true (hvw : v.count true = w.count true + 1)
    (hN : v.length + w.count false + 1 ≤ N) :
    BraidGroup.mk N (FreeGroup.mk (word N (hmWord (v ++ [false]) (w ++ [true])))) =
      BraidGroup.mk N (FreeGroup.mk (word N
        (shiftWord 1 (hmWord v (true :: w)) ++ risingNat 0 (v.count true) true))) := by
  refine mk_word_eq_of_evalWord_eq ?_
  rw [evalWord_append, evalWord_risingNat_true]
  exact (artinFamily_σNat N).evalWord_hmWord_append_false_true hvw (by omega)

/-- **The braid of `(v1, w0)`** is conjugate, by the crossing of the two cables of zeros, to a
strand that crosses the strands of the ones followed by a word moved by one strand
(Hogancamp–Mellit, Lemma 3.8). -/
theorem mk_word_hmWord_append_true_false (N : ℕ) (hvw : w.count true = v.count true + 1) :
    BraidGroup.mk N (FreeGroup.mk (word N (hmWord (v ++ [true]) (w ++ [false])))) =
      BraidGroup.mk N (FreeGroup.mk (word N
        (blockCrossingWord (v.count true + 1) (w.count false + 1) (v.count false) ++
          (fallingNat 0 (v.count true + 1) true ++
            shiftWord 1 (hmUnsortWord w ++ hmSortWord v ++
              blockCrossingWord (v.count true) (w.count false + 1) (v.count false))) ++
          Symmetrizer.inv
            (blockCrossingWord (v.count true + 1) (w.count false + 1) (v.count false))))) := by
  refine mk_word_eq_of_evalWord_eq ?_
  rw [hmWord_append_true_false, hvw]
  simp only [evalWord_append, shiftWord_append, shiftWord_blockCrossingWord, evalWord_invWord,
    evalWord_fallingNat_true, evalWord_descWord, mul_assoc, mul_inv_cancel, mul_one]

/-- **The braid of `(1v, w)`** is conjugate, by the crossing of the two cables of zeros, to the
word in which the strand of the new one crosses the cable of the zeros of `v` above the crossing
of the cables (Hogancamp–Mellit, Lemma 3.8). -/
theorem mk_word_hmWord_true_cons_conj (w : List Bool) (hN : v.length + 1 ≤ N) :
    BraidGroup.mk N (FreeGroup.mk (word N (hmUnsortWord w ++ hmSortWord v ++
        blockCrossingWord (v.count true) (w.count false + 1) (v.count false)))) =
      BraidGroup.mk N (FreeGroup.mk (word N
        (Symmetrizer.inv (blockCrossingWord (v.count true + 1) (w.count false) (v.count false)) ++
          hmWord (true :: v) w ++
          Symmetrizer.inv (Symmetrizer.inv
            (blockCrossingWord (v.count true + 1) (w.count false) (v.count false)))))) := by
  refine mk_word_eq_of_evalWord_eq ?_
  have key := (artinFamily_σNat N).evalWord_hmWord_true_cons_mul (v := v) w (by omega)
  rw [evalWord_append (w' := Symmetrizer.inv _), evalWord_append (w := Symmetrizer.inv _)]
  simp only [evalWord_invWord, inv_inv]
  rw [mul_assoc, key, inv_mul_cancel_left]

/-- **The braid of `(v0, w0)`** is a word followed by the braid of the strand that goes around
the strands of the ones (Hogancamp–Mellit, Lemma 3.9). -/
theorem mk_word_hmWord_append_false_false (hvw : v.count true = w.count true)
    (hN : v.length + w.count false + 2 ≤ N) :
    BraidGroup.mk N (FreeGroup.mk (word N (hmWord (v ++ [false]) (w ++ [false])))) =
      BraidGroup.mk N (FreeGroup.mk (word N
        ((Symmetrizer.inv (fallingNat (v.count true + v.count false + 1) (w.count false) true) ++
            (blockCrossingWord (v.count true) (w.count false) (v.count false + 1) ++
              hmUnsortWord w ++ hmSortWord v) ++
            fallingNat (v.count true) (v.count false + w.count false + 1) true) ++
          fallingNat 0 (v.count true) true ++ risingNat 0 (v.count true) true))) := by
  refine mk_word_eq_of_evalWord_eq ?_
  have key := (artinFamily_σNat N).evalWord_hmWord_append_false_false hvw (by omega)
  rw [← eq_inv_mul_iff_mul_eq] at key
  rw [key]
  simp only [evalWord_append, evalWord_invWord, evalWord_fallingNat_true,
    evalWord_risingNat_true, mul_assoc]

/-- A word followed by a descending run, conjugated by the inverse of the upper part of the run,
has one generator of the last two strands: for every word `r`,
`e⁻¹ r (σ_{a+j+k} ⋯ σ_a) = e⁻¹ (r g σ_{a+j+k} g⁻¹ (σ_{a+j-1} ⋯ σ_a)) e` with
`e = σ_{a+j+k} ⋯ σ_{a+j+1}` and `g⁻¹ = σ_{a+j+k-1} ⋯ σ_{a+j}`. -/
theorem mk_word_append_fallingNat_conj (r : List (ℕ × Bool)) {a j k : ℕ}
    (hN : a + j + k + 2 ≤ N) :
    BraidGroup.mk N (FreeGroup.mk (word N
        (Symmetrizer.inv (fallingNat (a + j + 1) k true) ++ r ++
          fallingNat a (j + k + 1) true))) =
      BraidGroup.mk N (FreeGroup.mk (word N
        (Symmetrizer.inv (fallingNat (a + j + 1) k true) ++
          ((r ++ risingNat (a + j) k false) ++ [(a + j + k, true)] ++
            (fallingNat (a + j) k true ++ fallingNat a j true)) ++
          Symmetrizer.inv (Symmetrizer.inv (fallingNat (a + j + 1) k true))))) := by
  refine mk_word_eq_of_evalWord_eq ?_
  have key := (artinFamily_σNat N).descRun_mul_inv_descRun (a := a) (j := j) (k := k) (by omega)
  rw [mul_inv_eq_iff_eq_mul] at key
  simp only [evalWord_append, evalWord_invWord, evalWord_fallingNat_true,
    evalWord_risingNat_false, evalWord_singleton, evalLetter_true, inv_inv, key, mul_assoc]

/-- **The braid of `(1v, 1w)`** as the word of Lemma 3.9 without its generator of the last two
strands. -/
theorem mk_word_hmWord_true_cons_true_cons (hvw : v.count true = w.count true)
    (hN : v.length + w.count false + 1 ≤ N) :
    BraidGroup.mk N (FreeGroup.mk (word N
        ((blockCrossingWord (v.count true) (w.count false) (v.count false + 1) ++
            hmUnsortWord w ++ hmSortWord v ++
            risingNat (v.count true + v.count false) (w.count false) false) ++
          (fallingNat (v.count true + v.count false) (w.count false) true ++
            fallingNat (v.count true) (v.count false) true)))) =
      BraidGroup.mk N (FreeGroup.mk (word N (hmWord (true :: v) (true :: w)))) := by
  refine mk_word_eq_of_evalWord_eq ?_
  rw [(artinFamily_σNat N).evalWord_hmWord_true_cons_true_cons hvw (by omega)]
  simp only [evalWord_append, evalWord_fallingNat_true, evalWord_risingNat_false, mul_assoc,
    inv_mul_cancel_left]

/-- **The braid of `(0v, 0w)`** has one generator of the last two strands. -/
theorem mk_word_hmWord_false_cons_false_cons (hvw : v.count true = w.count true)
    (hN : v.length + w.count false + 2 ≤ N) :
    BraidGroup.mk N (FreeGroup.mk (word N (hmWord (false :: v) (false :: w)))) =
      BraidGroup.mk N (FreeGroup.mk (word N
        (risingNat (v.count true + v.count false) (w.count false) true ++
          [(v.count true + v.count false + w.count false, true)] ++
          (blockCrossingWord (v.count true) (w.count false + 1) (v.count false) ++
            hmUnsortWord w ++ hmSortWord v)))) := by
  refine mk_word_eq_of_evalWord_eq ?_
  rw [(artinFamily_σNat N).evalWord_hmWord_false_cons_false_cons hvw (by omega)]
  simp only [evalWord_append, evalWord_risingNat_true, evalWord_singleton, evalLetter_true,
    mul_assoc]

/-- The word of `(0v, 0w)` without its generator of the last two strands is conjugate to the
word of `(1v, 1w)`. -/
theorem mk_word_hmWord_true_cons_true_cons_conj (hvw : v.count true = w.count true)
    (hN : v.length + w.count false + 1 ≤ N) :
    BraidGroup.mk N (FreeGroup.mk (word N
        (risingNat (v.count true + v.count false) (w.count false) true ++
          (blockCrossingWord (v.count true) (w.count false + 1) (v.count false) ++
            hmUnsortWord w ++ hmSortWord v)))) =
      BraidGroup.mk N (FreeGroup.mk (word N
        (fallingNat (v.count true) (v.count false) true ++ hmWord (true :: v) (true :: w) ++
          Symmetrizer.inv (fallingNat (v.count true) (v.count false) true)))) := by
  refine mk_word_eq_of_evalWord_eq ?_
  have key := (artinFamily_σNat N).descRun_mul_evalWord_hmWord_true_cons_true_cons hvw
    (by omega)
  rw [evalWord_append (w' := Symmetrizer.inv _), evalWord_append (w := fallingNat _ _ _),
    evalWord_invWord, evalWord_fallingNat_true, key]
  simp only [evalWord_append, evalWord_risingNat_true, mul_assoc, mul_inv_cancel, mul_one]

end Symmetrizer

end Soergel
