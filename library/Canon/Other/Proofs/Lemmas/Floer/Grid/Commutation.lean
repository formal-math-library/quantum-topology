import Canon.Other.Proofs.Floer.Grid.Moves
import Canon.Other.Proofs.Lemmas.Floer.Grid.CyclicOrder

/-!
# Commutations and cyclic shifts of grid diagrams

The arcs of the circle of rows or columns told by their order, and the symmetry of
non-interleaving and hence of commutations; cyclic shifts are cyclic permutations and may be
undone.
-/

namespace Canon.GridDiagram

open Equiv

variable {n : ℕ}

/-- An open arc of the circle of columns or rows, told by the order. -/
theorem inOpenArc_iff_order (a b c : Fin n) : InOpenArc a b c ↔
    (a.val < c.val ∧ c.val < b.val) ∨ (b.val < a.val ∧ (a.val < c.val ∨ c.val < b.val)) := by
  have := a.isLt
  have := b.isLt
  have := c.isLt
  simp only [InOpenArc, val_sub_eq, Fin.le_def]
  split_ifs <;> omega

theorem nonInterleaved_comm {a b c d : Fin n} (hcd : c ≠ d)
    (h : NonInterleaved a b c d) : NonInterleaved c d a b := by
  simp only [ne_eq, Fin.ext_iff] at hcd
  simp only [NonInterleaved, inOpenArc_iff_order] at *
  omega

/-- Exchanging the same two columns again undoes a commutation of columns. -/
theorem IsColumnCommutation.symm {A B : GridDiagram n} (h : A.IsColumnCommutation B) :
    B.IsColumnCommutation A := by
  obtain ⟨i, j, hij, hN, hO, hX⟩ := h
  refine ⟨i, j, hij, ?_, by rw [hO, Equiv.mul_swap_mul_self], by
    rw [hX, Equiv.mul_swap_mul_self]⟩
  have e : ∀ f g : Perm (Fin n), g = f * swap i j → g i = f j ∧ g j = f i := by
    rintro f g rfl
    simp
  rw [(e _ _ hO).1, (e _ _ hO).2, (e _ _ hX).1, (e _ _ hX).2]
  exact nonInterleaved_comm (A.O_ne_X j) hN

/-- Shifting back undoes a cyclic shift. -/
theorem IsCyclicShift.symm {A B : GridDiagram n} (h : A.IsCyclicShift B) : B.IsCyclicShift A := by
  rcases h with ⟨hO, hX⟩ | ⟨hO, hX⟩ | ⟨hO, hX⟩ | ⟨hO, hX⟩
  · exact .inr (.inl ⟨by rw [hO, inv_mul_cancel_left], by rw [hX, inv_mul_cancel_left]⟩)
  · exact .inl ⟨by rw [hO, mul_inv_cancel_left], by rw [hX, mul_inv_cancel_left]⟩
  · exact .inr (.inr (.inr ⟨by rw [hO, mul_inv_cancel_right], by rw [hX, mul_inv_cancel_right]⟩))
  · exact .inr (.inr (.inl ⟨by rw [hO, inv_mul_cancel_right], by rw [hX, inv_mul_cancel_right]⟩))

/-- A cyclic shift is a cyclic permutation. -/
theorem IsCyclicShift.isCyclicPermutation {A B : GridDiagram n} (h : A.IsCyclicShift B) :
    A.IsCyclicPermutation B := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := A.pos; omega⟩
  rcases h with ⟨hO, hX⟩ | ⟨hO, hX⟩ | ⟨hO, hX⟩ | ⟨hO, hX⟩
  · exact ⟨0, 1, fun i ↦ by simp [hO, hX]⟩
  · exact ⟨0, -1, fun i ↦ by simp [hO, hX, sub_eq_add_neg]⟩
  · exact ⟨1, 0, fun i ↦ by simp [hO, hX]⟩
  · exact ⟨-1, 0, fun i ↦ by simp [hO, hX, sub_eq_add_neg]⟩

end Canon.GridDiagram
