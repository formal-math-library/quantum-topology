/-
The Jacobian determinant of the shear `(x, y) ↦ (x, y e^x)` of the plane and of its inverse.
-/
import Canon.Lemmas.RibbonGraph.Surface.Boundary
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The Jacobian determinant of a shear of the plane

The shear `(x, y) ↦ (x, y e^x)` of the plane is a diffeomorphism that is not linear. Its Jacobian
determinant at `(x, y)` is `e^x`: positive everywhere, not constant, and equal to `1` only on the
line `x = 0`. Tests about the orientation of atlases use it as a change of charts.

## Main results

* `RibbonGraphB.hasFDerivAt_shear`: the derivative of the shear.
* `RibbonGraphB.det_fderiv_shear`, `RibbonGraphB.det_fderiv_shear_symm`: the Jacobian
  determinants of the shear and of its inverse `(x, y) ↦ (x, y e^{-x})`.
-/

namespace RibbonGraphB

/-- The derivative of the shear `(x, y) ↦ (x, y e^x)` of the plane at `(a, b)`: the linear map
`(ξ, η) ↦ (ξ, b e^a ξ + e^a η)`. -/
theorem hasFDerivAt_shear (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => (q.1, q.2 * Real.exp q.1))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (p.2 • (Real.exp p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) +
          Real.exp p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
  hasFDerivAt_fst.prodMk (hasFDerivAt_snd.mul hasFDerivAt_fst.exp)

/-- The Jacobian determinant of the shear `(x, y) ↦ (x, y e^x)` of the plane at `(a, b)` is
`e^a`. -/
theorem det_fderiv_shear (p : ℝ × ℝ) :
    (fderiv ℝ (fun q : ℝ × ℝ => (q.1, q.2 * Real.exp q.1)) p).det = Real.exp p.1 := by
  rw [(hasFDerivAt_shear p).fderiv, det_plane]
  simp

/-- The Jacobian determinant of the inverse shear `(x, y) ↦ (x, y e^{-x})` of the plane at
`(a, b)` is `e^{-a}`. -/
theorem det_fderiv_shear_symm (p : ℝ × ℝ) :
    (fderiv ℝ (fun q : ℝ × ℝ => (q.1, q.2 * Real.exp (-q.1))) p).det = Real.exp (-p.1) := by
  have h : HasFDerivAt (fun q : ℝ × ℝ => (q.1, q.2 * Real.exp (-q.1)))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (p.2 • (Real.exp (-p.1) • -ContinuousLinearMap.fst ℝ ℝ ℝ) +
          Real.exp (-p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.mul hasFDerivAt_fst.neg.exp)
  rw [h.fderiv, det_plane]
  simp

end RibbonGraphB
