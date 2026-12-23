/-
The conformal weights of a label and of its dual.
-/
import Canon.TopologicalTheories.ConformalBlocks.Sewing

/-!
# Conformal weights of dual labels

The form on the weights of `sl(N)` does not change when the simple roots are taken in the opposite
order, so a label and its dual have the same conformal weight.

## Main results

* `FarTopology.ConformalBlocks.conformalWeight_dual`.
-/

open ModularFunctor (LabelSet)

noncomputable section

namespace FarTopology.ConformalBlocks

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ}

/-- The conformal weight does not change under duality. -/
theorem conformalWeight_dual (a : LevelLabel hN K) :
    conformalWeight (LabelSet.dual a).weight = conformalWeight a.weight := by
  rw [conformalWeight, conformalWeight]
  congr 1
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i => Fintype.sum_equiv Fin.revPerm _ _ fun j => ?_
  show _ * (a.weight.1 i.rev : ℝ) * ((a.weight.1 j.rev : ℝ) + 2) = _
  congr 2
  simp only [Fin.revPerm_apply, Fin.val_rev]
  have hi := i.2
  have hj := j.2
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hi' : ((N - 1 - (i.val + 1) : ℕ) : ℝ) = (N : ℝ) - i.val - 2 := by
    rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq]
    exact_mod_cast (by omega : N - 1 - (i.val + 1) + 2 + i.val = N)
  have hj' : ((N - 1 - (j.val + 1) : ℕ) : ℝ) = (N : ℝ) - j.val - 2 := by
    rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq]
    exact_mod_cast (by omega : N - 1 - (j.val + 1) + 2 + j.val = N)
  push_cast
  rw [hi', hj']
  field_simp
  rcases le_total (i.val : ℝ) j.val with h | h
  · rw [min_eq_left h, min_eq_right (by linarith)]
    ring
  · rw [min_eq_right h, min_eq_left (by linarith)]
    ring

end FarTopology.ConformalBlocks

end
