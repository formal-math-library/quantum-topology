import Canon.Lemmas.Braid.BlockWord
import Canon.Lemmas.Soergel.Symmetrizer.Interface

/-!
# The braid words of the computation of Elias and Hogancamp

In the arrangement of the computation of Elias and Hogancamp in which the symmetrizer sits on
the first strands, the complex attached to a sequence `v` of zeros (`false`) and ones (`true`)
is the complex of Rouquier of the block twist `W_v` of `Canon.Lemmas.Braid.BlockTwist`, tensored
with a symmetrizer on the strands of the ones.

This file states the identities between the braids `W_v` that the recursion for the homology
uses, for the word `Garside.blockTwistWord v` of `W_v` with letters indexed by natural numbers,
read on `n` strands through `Soergel.Symmetrizer.word n`. Each identity is an equality of the
braids of two words, the form in which the invariance of the complexes of Rouquier under the
braid relations takes it.

## Main results

* `Soergel.Symmetrizer.mk_word`: the braid of `word n u` is the value of `u` in the family of
  Artin generators of the braid group on `n` strands.
* `Soergel.Symmetrizer.mk_word_blockTwistWord_true_cons`,
  `Soergel.Symmetrizer.mk_word_blockTwistWord_append_false_conj`,
  `Soergel.Symmetrizer.mk_word_blockTwistWord_replicate_false`,
  `Soergel.Symmetrizer.mk_word_blockTwistWord_true_cons_replicate_false`: the identities between
  the block twists, as equalities of braids of words.
-/

namespace Soergel

namespace Symmetrizer

open Garside Braid

variable {n : ℕ}

/-! ### Words and braids -/

/-- The braid of a one-letter word. -/
theorem mk_letter (i : Fin (n - 1)) (e : Bool) :
    BraidGroup.mk n (FreeGroup.mk [(i, e)]) =
      if e then BraidGroup.σ i else (BraidGroup.σ i)⁻¹ := by
  cases e
  · have : (FreeGroup.mk [(i, false)] : FreeGroup (Fin (n - 1))) = (FreeGroup.of i)⁻¹ := rfl
    rw [this, map_inv, BraidGroup.mk_of]
    rfl
  · exact BraidGroup.mk_of i

/-- The braid of the word `word n u` is the value of `u` in the family of Artin generators of
the braid group on `n` strands. -/
theorem mk_word (n : ℕ) (u : List (ℕ × Bool)) :
    BraidGroup.mk n (FreeGroup.mk (word n u)) = evalWord (BraidGroup.σNat n) u := by
  induction u with
  | nil =>
    rw [word_nil, evalWord_nil, ← FreeGroup.one_eq_mk, map_one]
  | cons x u ih =>
    obtain ⟨i, e⟩ := x
    rw [evalWord_cons, ← ih]
    by_cases h : i < n - 1
    · rw [word_cons_of_lt n i e u h, ← List.singleton_append, ← FreeGroup.mul_mk, map_mul,
        mk_letter]
      congr 1
      cases e <;> simp [evalLetter, BraidGroup.σNat_of_lt h]
    · rw [word_cons_of_le n i e u (Nat.not_lt.1 h)]
      cases e <;> simp [evalLetter, BraidGroup.σNat_of_le (Nat.not_lt.1 h)]

/-- Two words with the same value in the family of Artin generators give words of the same
braid. -/
theorem mk_word_eq_of_evalWord_eq {u u' : List (ℕ × Bool)}
    (h : evalWord (BraidGroup.σNat n) u = evalWord (BraidGroup.σNat n) u') :
    BraidGroup.mk n (FreeGroup.mk (word n u)) = BraidGroup.mk n (FreeGroup.mk (word n u')) := by
  rw [mk_word, mk_word, h]

/-- The ascending word is the rising word of positive letters. -/
theorem risingNat_true (a l : ℕ) : risingNat a l true = ascWord a l := by
  simp [risingNat, ascWord, List.range'_eq_map_range]

/-- The descending word is the falling word of positive letters. -/
theorem fallingNat_true (a l : ℕ) : fallingNat a l true = descWord a l := by
  rw [fallingNat, risingNat_true, reverse_ascWord]

/-- The inverse of the ascending word is the falling word of negative letters. -/
theorem fallingNat_false (a l : ℕ) : fallingNat a l false = invWord (ascWord a l) := by
  simp [fallingNat, risingNat, invWord, ascWord, List.range'_eq_map_range]

/-- The value of the rising word of positive letters is the ascending run. -/
theorem evalWord_risingNat_true {G : Type*} [Group G] (s : ℕ → G) (a l : ℕ) :
    evalWord s (risingNat a l true) = ascRun s a l := by
  rw [risingNat_true, evalWord_ascWord]

/-- The value of the falling word of positive letters is the descending run. -/
theorem evalWord_fallingNat_true {G : Type*} [Group G] (s : ℕ → G) (a l : ℕ) :
    evalWord s (fallingNat a l true) = descRun s a l := by
  rw [fallingNat_true, evalWord_descWord]

/-- The value of the falling word of negative letters is the inverse of the ascending run. -/
theorem evalWord_fallingNat_false {G : Type*} [Group G] (s : ℕ → G) (a l : ℕ) :
    evalWord s (fallingNat a l false) = (ascRun s a l)⁻¹ := by
  rw [fallingNat_false, evalWord_invWord, evalWord_ascWord]

/-- The inverse of the descending word is the rising word of negative letters. -/
theorem risingNat_false (a l : ℕ) : risingNat a l false = invWord (descWord a l) := by
  simp [risingNat, invWord, descWord, List.range'_eq_map_range]

/-- The value of the rising word of negative letters is the inverse of the descending run. -/
theorem evalWord_risingNat_false {G : Type*} [Group G] (s : ℕ → G) (a l : ℕ) :
    evalWord s (risingNat a l false) = (descRun s a l)⁻¹ := by
  rw [risingNat_false, evalWord_invWord, evalWord_descWord]

/-! ### The block twists `W_v`

For a sequence `v` of length `n` with `ℓ` ones and `k` zeros, `W_v` is a braid on `n` strands;
`W_{v·1} = (σ_ℓ ⋯ σ_{n-1}) * W_v * (σ_ℓ ⋯ σ_{n-1})⁻¹` and
`W_{v·0} = (σ_{n-1} ⋯ σ_0) * (σ_0 ⋯ σ_{n-1}) * W_v` hold for the words themselves,
`Garside.blockTwistWord_append_true` and `Garside.blockTwistWord_append_false`. -/

/-- The braid of the word of `W_v` on `n` strands is the block twist. -/
theorem mk_word_blockTwistWord (n : ℕ) (v : List Bool) :
    BraidGroup.mk n (FreeGroup.mk (word n (blockTwistWord v))) = Braid.blockTwist n v := by
  rw [mk_word, evalWord_blockTwistWord, Braid.blockTwist]

/-- **A one in front of the sequence.** For `v` with `ℓ` ones, on `n > |v|` strands:
`W_{1·v} = g⁻¹ * W_{0·v} * g` with `g = σ_{ℓ-1} ⋯ σ_0`, a braid on the first `ℓ + 1` strands. -/
theorem mk_word_blockTwistWord_true_cons (v : List Bool) (hn : v.length + 1 ≤ n) :
    BraidGroup.mk n (FreeGroup.mk (word n (blockTwistWord (true :: v)))) =
      BraidGroup.mk n (FreeGroup.mk (word n (risingNat 0 (v.count true) false ++
        blockTwistWord (false :: v) ++ fallingNat 0 (v.count true) true))) := by
  refine mk_word_eq_of_evalWord_eq ?_
  simp only [evalWord_append, evalWord_blockTwistWord, evalWord_risingNat_false,
    evalWord_fallingNat_true]
  exact (artinFamily_σNat n).blockTwist_true_cons (by omega)

/-- **A zero at the end of the sequence, conjugated.** For `v` with `ℓ` ones and `k` zeros, on
`n > |v|` strands, and `c = σ_ℓ ⋯ σ_{ℓ+k-1}`: `c * W_{v·0} * c⁻¹ = W_{0·v} * y`, where
`y = (σ_{ℓ-1} ⋯ σ_0) * (σ_0 ⋯ σ_{ℓ-1})` turns the strand `ℓ` once around the `ℓ` strands on its
left. -/
theorem mk_word_blockTwistWord_append_false_conj (v : List Bool) (hn : v.length + 1 ≤ n) :
    BraidGroup.mk n (FreeGroup.mk (word n (risingNat (v.count true) (v.count false) true ++
        blockTwistWord (v ++ [false]) ++ fallingNat (v.count true) (v.count false) false))) =
      BraidGroup.mk n (FreeGroup.mk (word n (blockTwistWord (false :: v) ++
        (fallingNat 0 (v.count true) true ++ risingNat 0 (v.count true) true)))) := by
  refine mk_word_eq_of_evalWord_eq ?_
  simp only [evalWord_append, evalWord_blockTwistWord, evalWord_risingNat_true,
    evalWord_fallingNat_true, evalWord_fallingNat_false]
  exact (artinFamily_σNat n).ascRun_mul_blockTwist_append_false (by omega)

/-- **The block twist of `0ⁿ`** on `n` strands is the full twist, the square of the Garside
element. -/
theorem mk_word_blockTwistWord_replicate_false (n : ℕ) :
    BraidGroup.mk n (FreeGroup.mk (word n (blockTwistWord (List.replicate n false)))) =
      garside n ^ 2 := by
  rw [mk_word_blockTwistWord, Braid.blockTwist_replicate_false]

/-- **The block twist of `1·0ʲ`** on `j + 1` strands is the full twist, the square of the
Garside element. -/
theorem mk_word_blockTwistWord_true_cons_replicate_false (j : ℕ) :
    BraidGroup.mk (j + 1)
        (FreeGroup.mk (word (j + 1) (blockTwistWord (true :: List.replicate j false)))) =
      garside (j + 1) ^ 2 := by
  rw [mk_word_blockTwistWord, Braid.blockTwist_true_cons_replicate]

end Symmetrizer

end Soergel
