/-
The sum of the labels along the Verma-type state sum.

Lemma-level file: no notion of the library is defined here.
-/
import Canon.Lemmas.MelvinMorton.Truncation
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The sum of the labels at a crossing

* `MelvinMorton.Crossing.sum_move`: a crossing preserves the sum of the labels.
* `MelvinMorton.Crossing.add_le_sum`: two labels at a crossing add up to at most the sum.
-/

namespace MelvinMorton

universe u

variable {ι : Type u} [DecidableEq ι] [Fintype ι]

/-- A crossing that moves no more units than it has keeps the sum of the labels. -/
theorem Crossing.sum_move (c : Crossing ι) (s : ι → ℕ) {n : ℕ} (hn : n ≤ c.bound s) :
    ∑ x, c.move s n x = ∑ x, s x := by
  have h : ∀ f : ι → ℕ,
      ∑ x, f x = f c.left + f c.right + ∑ x ∈ {c.left, c.right}ᶜ, f x := by
    intro f
    rw [← Finset.sum_add_sum_compl {c.left, c.right} f, Finset.sum_pair c.ne]
  have hrest : ∑ x ∈ ({c.left, c.right} : Finset ι)ᶜ, c.move s n x =
      ∑ x ∈ ({c.left, c.right} : Finset ι)ᶜ, s x := by
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact c.move_of_ne s n hx.1 hx.2
  rw [h, h s, hrest]
  unfold Crossing.bound at hn
  cases hc : c.pos
  · rw [c.move_left_of_neg hc, c.move_right_of_neg hc]
    simp only [hc, Bool.false_eq_true, if_false] at hn
    omega
  · rw [c.move_left_of_pos hc, c.move_right_of_pos hc]
    simp only [hc, if_true] at hn
    omega

/-- The labels at the two positions of a crossing add up to at most the sum of all labels. -/
theorem Crossing.add_le_sum (c : Crossing ι) (s : ι → ℕ) :
    s c.left + s c.right ≤ ∑ i, s i := by
  rw [← Finset.sum_pair (f := s) c.ne]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end MelvinMorton
