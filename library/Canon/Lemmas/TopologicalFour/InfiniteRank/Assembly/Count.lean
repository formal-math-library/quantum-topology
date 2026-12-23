/-
The signatures of the copies cannot cancel.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Fintype.Sets

/-!
# The count of the copies

In the closed manifold of the argument every copy of a base knot contributes its number, with a
sign and only when its meridian survives.  As the numbers of the base knots are independent, copies
of one knot that all enter with one sign cannot cancel as soon as one of them survives.

## Main results

* `TopologicalFour.InfiniteRank.sum_copies_ne_zero`: the sum of the contributions is not zero.
-/

noncomputable section

namespace TopologicalFour.InfiniteRank

/-- **The copies do not cancel.** Copies `k` of base knots with numbers `f (j k)` enter with the
factor `e k`, those of the knot `i` with factors all of one sign or zero, and one of them non-zero;
if the numbers are independent, the weighted sum is not zero. -/
theorem sum_copies_ne_zero {α : Type*} [Fintype α] {ι : Type*} [DecidableEq ι] {f : ι → ℝ}
    (hf : ∀ (t : Finset ι) (n : t → ℤ), ∑ p, (n p : ℝ) * f p = 0 → n = 0) (j : α → ι) (e : α → ℤ)
    (i : ι) {s : ℤ} (hs : ∀ k, j k = i → 0 ≤ s * e k) {k₀ : α} (hk₀ : j k₀ = i)
    (he : 0 < s * e k₀) : ∑ k, (e k : ℝ) * f (j k) ≠ 0 := by
  classical
  intro h
  let t : Finset ι := Finset.univ.image j
  let n : t → ℤ := fun p => ∑ k with j k = p.1, e k
  have hn : n = 0 := by
    refine hf t n ?_
    rw [Finset.univ_eq_attach, Finset.sum_attach t fun p => ((∑ k with j k = p, e k : ℤ) : ℝ) * f p]
    simp only [Int.cast_sum, Finset.sum_mul]
    refine Eq.trans ?_ h
    rw [← Finset.sum_fiberwise_of_maps_to (t := t)
      (fun k _ => Finset.mem_image_of_mem j (Finset.mem_univ k))]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k hk => by
      rw [(Finset.mem_filter.1 hk).2]
  have hi : i ∈ t := Finset.mem_image.2 ⟨k₀, Finset.mem_univ k₀, hk₀⟩
  have h0 : s * ∑ k with j k = i, e k = 0 := by
    rw [show ∑ k with j k = i, e k = n ⟨i, hi⟩ from rfl, hn, Pi.zero_apply, mul_zero]
  rw [Finset.mul_sum] at h0
  have := (Finset.sum_eq_zero_iff_of_nonneg fun k hk => hs k (Finset.mem_filter.1 hk).2).1 h0 k₀
    (Finset.mem_filter.2 ⟨Finset.mem_univ k₀, hk₀⟩)
  omega

end TopologicalFour.InfiniteRank

end
