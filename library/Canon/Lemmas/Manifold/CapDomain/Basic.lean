/-
The oriented area of two vectors.
-/
import Canon.Lemmas.Manifold.SupportedFamily
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# The oriented area of two vectors

* `Manifold.complexCross`: the oriented area spanned by two vectors of the plane.
* `Manifold.det_eq_complexCross`: the determinant of a real linear map of the plane is the area of
  the images of `1` and `I`.
-/

open Set Function Filter Metric Complex
open scoped ContDiff Topology ComplexConjugate

noncomputable section

namespace Manifold

/-- The oriented area spanned by two vectors of the plane. -/
def complexCross (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

/-- The determinant of a real linear map of the plane is the area of the images of `1` and `I`. -/
theorem det_eq_complexCross (L : ℂ →L[ℝ] ℂ) : L.det = complexCross (L 1) (L Complex.I) := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr, complexCross]
  exact mul_comm _ _

end Manifold
