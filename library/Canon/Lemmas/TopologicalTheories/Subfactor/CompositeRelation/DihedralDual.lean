/-
Duality and right products on the labels of the dihedral fusion rules.
-/
import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeRelation.DihedralRep

/-!
# Reversal of words

Reversing a word exchanges the two words of an even length and fixes the others; on the matrices
of the two-dimensional representation it is the transpose.

## Main definitions

* `FarTopology.Subfactor.CompositeWord.reverse`: the label of the reversed word.

## Main results

* `FarTopology.Subfactor.CompositeWord.rep_reverse`: reversal is transposition.
* `FarTopology.Subfactor.CompositeWord.rep_mul_repG`: the product with `g` on the right.
-/

namespace FarTopology.Subfactor.CompositeWord

open Matrix

noncomputable section

/-- The label of the reversed word. -/
def reverse (k x : ℕ) : ℕ :=
  if x = 0 ∨ x + 1 = 4 * k then x
  else if x % 4 = 0 then x - 1
  else if x % 4 = 3 then x + 1
  else x

/-- Reversal keeps labels below `4 k`. -/
theorem reverse_lt {k x : ℕ} (hx : x < 4 * k) : reverse k x < 4 * k := by
  unfold reverse
  split_ifs <;> omega

/-- **Reversal is transposition.** -/
theorem rep_reverse {k x : ℕ} (hk : 2 ≤ k) (hx : x < 4 * k) :
    rep k (reverse k x) = (rep k x)ᵀ := by
  obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < 4 ∧ x = 4 * j + r := ⟨x / 4, x % 4, by omega, by omega⟩
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
  · rcases j with _ | i
    · simp [reverse, rep]
    · rw [reverse, if_neg (by omega), if_pos (by omega),
        show 4 * (i + 1) + 0 - 1 = 4 * i + 3 by omega, rep_four_mul_add_three]
      simp only [Nat.add_zero]
      rw [rep_four_mul, transpose_pow, transpose_mul, repG_transpose, repT_transpose]
  · rw [reverse, if_neg (by omega), if_neg (by omega), if_neg (by omega), rep_four_mul_add_one,
      transpose_mul, transpose_pow, transpose_mul, repG_transpose, repT_transpose]
    exact SemiconjBy.pow_right
      (show SemiconjBy (repT k) (repG * repT k) (repT k * repG) from
        (mul_assoc (repT k) repG (repT k)).symm) j
  · rw [reverse, if_neg (by omega), if_neg (by omega), if_neg (by omega), rep_four_mul_add_two,
      transpose_mul, transpose_pow, transpose_mul, repG_transpose, repT_transpose]
    exact SemiconjBy.pow_right
      (show SemiconjBy repG (repT k * repG) (repG * repT k) from
        (mul_assoc repG (repT k) repG).symm) j
  · rw [rep_four_mul_add_three, transpose_pow, transpose_mul, repG_transpose, repT_transpose]
    by_cases h : j + 1 = k
    · rw [reverse, if_pos (by omega), rep_four_mul_add_three, h,
        (repG_mul_repT_pow_self hk).1, (repG_mul_repT_pow_self hk).2]
    · rw [reverse, if_neg (by omega), if_neg (by omega), if_pos (by omega),
        show 4 * j + 3 + 1 = 4 * (j + 1) by omega, rep_four_mul]

/-- Right multiplication by `g` is the product on labels. -/
theorem rep_mul_repG {k x : ℕ} (hk : 2 ≤ k) (hx : x < 4 * k) :
    rep k x * repG = ((gRight k x).map (rep k)).sum := by
  set y := reverse k x with hy
  have h1 : gRight k x = (gLeft y).map (reverse k) := by
    have : (x = 0 ∧ y = 0) ∨ (x + 1 = 4 * k ∧ y = x) ∨
        (x % 4 = 0 ∧ 0 < x ∧ y + 1 = x) ∨ (x % 4 = 3 ∧ x + 1 < 4 * k ∧ y = x + 1) ∨
        (x % 4 = 1 ∧ y = x) ∨ (x % 4 = 2 ∧ y = x) := by
      simp only [hy, reverse]
      split_ifs <;> omega
    simp only [gLeft, List.map_cons, List.map_nil]
    rcases this with h | h | h | h | h | h <;>
    · simp only [gRight, reverse]
      split_ifs <;> first
        | omega
        | (congr 1; omega)
        | (simp only [false_or] at *; omega)
  have h2 : ∀ z ∈ gLeft y, z < 4 * k := fun z hz => by
    have := reverse_lt (k := k) hx
    simp only [gLeft, List.mem_singleton] at hz
    split_ifs at hz <;> omega
  rw [h1, gLeft, List.map_singleton, List.map_singleton, List.sum_singleton,
    rep_reverse hk (h2 _ (List.mem_singleton_self _))]
  have h3 := repG_mul_rep k y
  rw [gLeft, List.map_singleton, List.sum_singleton] at h3
  rw [← h3, transpose_mul, repG_transpose, hy, rep_reverse hk hx, transpose_transpose]

end

end FarTopology.Subfactor.CompositeWord
