/-
The unit spheres of positive dimension are connected.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Connectedness of the unit spheres

The unit sphere `Sⁿ` of `ℝⁿ⁺¹` is connected for `n ≥ 1`.

## Main statements

* `Manifold.connectedSpace_sphere n`: for `n ≠ 0` the unit sphere of `ℝⁿ⁺¹`, as a space, is
  connected.
-/

namespace Manifold

/-- For `n ≠ 0` the unit sphere `Sⁿ` of `ℝⁿ⁺¹` is a connected space. -/
theorem connectedSpace_sphere (n : ℕ) [NeZero n] :
    ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  refine isConnected_iff_connectedSpace.1 (isConnected_sphere ?_ 0 zero_le_one)
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  have h : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  exact_mod_cast Nat.lt_succ_of_le h

end Manifold
