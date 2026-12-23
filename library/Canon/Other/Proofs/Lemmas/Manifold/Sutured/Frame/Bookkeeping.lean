import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Bookkeeping of indices under a cut

Items of a piece (discs) break into items of its children, with a weight that is kept exactly.
The weight of the items in one child that lie over a set of items of the piece is at most that of
the set; if it is all of it, every positive item of the set has a positive part in the child, so
the number of positive items does not fall.

## Main results

* `Canon.Sutured.sum_le_of_conserved`
* `Canon.Sutured.eq_zero_of_sum_eq`
* `Canon.Sutured.card_pos_le_of_sum_eq`
-/

open Finset

namespace Canon.Sutured

variable {α β : Type*} [Fintype β] [DecidableEq α] {p : β → α} {f : α → ℕ}
  {g : β → ℕ} {A : Finset α} {B : Finset β}

/-- Some of the parts over a set of items weigh at most as much as the set. -/
theorem sum_le_of_conserved (hsum : ∀ a ∈ A, ∑ b with p b = a, g b = f a)
    (hB : ∀ b ∈ B, p b ∈ A) : ∑ b ∈ B, g b ≤ ∑ a ∈ A, f a := by
  rw [← sum_fiberwise_of_maps_to hB, ← sum_congr rfl hsum]
  exact sum_le_sum fun a _ => sum_le_sum_of_subset (filter_subset_filter _ (subset_univ B))

/-- If they weigh as much, the other parts over the set weigh nothing. -/
theorem eq_zero_of_sum_eq (hsum : ∀ a ∈ A, ∑ b with p b = a, g b = f a)
    (hB : ∀ b ∈ B, p b ∈ A) (heq : ∑ b ∈ B, g b = ∑ a ∈ A, f a) {b : β} (hb : p b ∈ A)
    (hnot : b ∉ B) : g b = 0 := by
  classical
  by_contra h
  have h₁ : ∑ x ∈ insert b B, g x ≤ ∑ a ∈ A, f a :=
    sum_le_of_conserved hsum (forall_mem_insert _ _ _ |>.2 ⟨hb, hB⟩)
  rw [sum_insert hnot] at h₁
  omega

/-- If they weigh as much, the positive items of the set are no more than the positive parts. -/
theorem card_pos_le_of_sum_eq (hsum : ∀ a ∈ A, ∑ b with p b = a, g b = f a)
    (hB : ∀ b ∈ B, p b ∈ A) (heq : ∑ b ∈ B, g b = ∑ a ∈ A, f a) :
    #{a ∈ A | 0 < f a} ≤ #{b ∈ B | 0 < g b} := by
  refine card_le_card_of_surjOn p fun a ha => ?_
  simp only [coe_filter, Set.mem_ofPred_eq] at ha
  obtain ⟨b, hb, hne⟩ := exists_ne_zero_of_sum_ne_zero
    (show ∑ b with p b = a, g b ≠ 0 by rw [hsum a ha.1]; omega)
  simp only [mem_filter, mem_univ, true_and] at hb
  refine ⟨b, ?_, hb⟩
  by_cases hbB : b ∈ B
  · simp only [coe_filter, Set.mem_ofPred_eq]
    exact ⟨hbB, Nat.pos_of_ne_zero hne⟩
  · exact absurd (eq_zero_of_sum_eq hsum hB heq (hb ▸ ha.1) hbB) hne

end Canon.Sutured
