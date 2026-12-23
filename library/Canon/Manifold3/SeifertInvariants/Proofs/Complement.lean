/-
The plane less the first points of the axis is path connected.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertSphere.EndLoops
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The plane less the centres

## Main results

* `NormalSurfaces.SeifertClass.pathConnectedSpace_complement`.
-/

open Set
open Canon.AxisPunctures (complement)

namespace NormalSurfaces.SeifertClass

/-- The plane less the centres is path connected. -/
theorem pathConnectedSpace_complement (n : ℕ) : PathConnectedSpace (complement n) := by
  refine isPathConnected_iff_pathConnectedSpace.1 ?_
  have : complement n = (range fun k : Fin n => ((k : ℕ) : ℂ))ᶜ := by
    ext z
    simp [complement, eq_comm]
  rw [this]
  exact (finite_range _).countable.isPathConnected_compl_of_one_lt_rank (by simp)

end NormalSurfaces.SeifertClass
