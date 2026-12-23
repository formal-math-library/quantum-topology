import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# The unit square

The square `[0, 1] × [0, 1]`, the connectedness of its factors and a criterion for a non-zero
derivative within a set, used for the model curves of the square and of the annulus.
-/

noncomputable section

open Set unitInterval
open scoped Manifold ContDiff

namespace MarkedSquare

local instance factZeroLtOne : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

/-- The unit square `[0, 1] × [0, 1]`. -/
abbrev Square : Type := Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1

local instance connectedSpaceIcc : ConnectedSpace (Icc (0 : ℝ) 1) :=
  isConnected_iff_connectedSpace.mp (isConnected_Icc zero_le_one)

/-- The point `1/2` of the unit interval. -/
def halfIcc : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩

/-- A function of the line with a non-zero derivative at a point has a non-zero derivative
there within any set of unique differentiability. -/
theorem fderivWithin_ne_zero_of_hasDerivAt {f : ℝ → ℝ} {f' : ℝ} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hs : UniqueDiffWithinAt ℝ s t) (h : f' ≠ 0) :
    fderivWithin ℝ f s t ≠ 0 := by
  rw [hf.hasFDerivAt.hasFDerivWithinAt.fderivWithin hs]
  intro h0
  exact h (by simpa using congrArg (fun L => L 1) h0)

end MarkedSquare

end
