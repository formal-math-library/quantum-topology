/-
The punctured plane is connected.
-/
import Canon.Lemmas.Surface.PuncturedPlaneCircle
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Connectedness of the punctured plane

The complement of the origin in `ℂ`, the surface `Surface.PuncturedPlane.opens`, is connected:
the complement of a point in a real vector space of dimension at least two is path connected.
-/

namespace Surface.PuncturedPlane

/-- The punctured plane `ℂ ∖ {0}` is connected. -/
instance connectedSpace_opens : ConnectedSpace opens := by
  have h : IsPathConnected ({0}ᶜ : Set ℂ) :=
    isPathConnected_compl_singleton_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num) 0
  exact isConnected_iff_connectedSpace.1 h.isConnected

end Surface.PuncturedPlane
