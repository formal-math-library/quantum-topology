/-
Two diagrams with one destabilised diagram.
-/
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridMoves.Destabilise
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridMoves.Reorder
import Mathlib.GroupTheory.Perm.Fin

/-!
# Transferring the new column of a stabilisation

A column with decorations in two adjacent rows can be destabilised away and a stabilisation can
insert a column at any place, with the two new rows in the other order.  So the column moves to any
place while the two rows exchange their other decorations.

## Main definitions

* `LowDimensionalTopology.GridMoves.moveColumn`

## Main results

* `LowDimensionalTopology.GridMoves.exists_isStabilization_transfer`
-/

namespace LowDimensionalTopology.GridMoves

open Grid Grid.Diagram Equiv

variable {n : ℕ}

/-- The permutation that moves the place `p` to the place `q` and keeps the order of the others. -/
def moveColumn (p q : Fin (n + 1)) : Perm (Fin (n + 1)) := q.cycleRange.symm * p.cycleRange

@[simp]
theorem moveColumn_apply (p q : Fin (n + 1)) : moveColumn p q p = q := by
  simp [moveColumn, Fin.cycleRange_self, Fin.cycleRange_symm_zero]

@[simp]
theorem moveColumn_succAbove (p q : Fin (n + 1)) (i : Fin n) :
    moveColumn p q (p.succAbove i) = q.succAbove i := by
  simp [moveColumn, Fin.cycleRange_succAbove, Fin.cycleRange_symm_succ]

/-- The two new rows may be exchanged. -/
theorem swap_splitRow (j : Fin n) {a b : Fin n.succ}
    (hab : (a = j.castSucc ∧ b = j.succ) ∨ (a = j.succ ∧ b = j.castSucc)) (r : Fin n) :
    swap a b (splitRow j a r) = splitRow j b r := by
  unfold splitRow
  split_ifs with h₁ h₂
  · exact swap_apply_left a b
  all_goals
    refine swap_apply_of_ne_of_ne ?_ ?_ <;> rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.lt_def] at * <;> omega

/-- **A column with adjacent decorations moves to any place, the two rows exchanging their other
decorations**, by one destabilisation and one stabilisation. -/
theorem exists_isStabilization_transfer (G : Diagram (n + 1)) (p q : Fin (n + 1))
    (h : (G.X p : ℕ) = G.O p + 1 ∨ (G.O p : ℕ) = G.X p + 1)
    (hne : G.O.symm (G.X p) ≠ G.X.symm (G.O p)) :
    ∃ G₀ : Diagram n, G₀.IsStabilization G ∧ G₀.IsStabilization
      (relabelCols (relabelRows G (swap (G.O p) (G.X p))) (moveColumn p q)) := by
  obtain ⟨G₀, j, hj, hO, hX⟩ := exists_splitRow_of_adjacent G p h hne
  have hj' : (G.O p = j.castSucc ∧ G.X p = j.succ) ∨ (G.O p = j.succ ∧ G.X p = j.castSucc) :=
    hj.symm.imp And.symm And.symm
  have hsymm : ∀ i, (moveColumn p q)⁻¹ (q.succAbove i) = p.succAbove i := fun i => by
    rw [Perm.inv_def, symm_apply_eq, moveColumn_succAbove]
  have hp : (moveColumn p q)⁻¹ q = p := by
    rw [Perm.inv_def, symm_apply_eq, moveColumn_apply]
  refine ⟨G₀, ⟨j, p, G.X p, G.O p, hj, hO, hX, rfl, rfl⟩,
    ⟨j, q, G.O p, G.X p, hj', fun i => ?_, fun i => ?_, ?_, ?_⟩⟩
  · simp only [relabelCols, relabelRows, Perm.coe_mul, Function.comp_apply, hsymm, hO,
      swap_comm (G.O p) (G.X p), swap_splitRow j hj]
  · simp only [relabelCols, relabelRows, Perm.coe_mul, Function.comp_apply, hsymm, hX,
      swap_splitRow j hj']
  · simp only [relabelCols, relabelRows, Perm.coe_mul, Function.comp_apply, hp, swap_apply_left]
  · simp only [relabelCols, relabelRows, Perm.coe_mul, Function.comp_apply, hp, swap_apply_right]

end LowDimensionalTopology.GridMoves
