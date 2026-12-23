/-
The image of the volume of coefficient space under the map of a frame.
-/
import Canon.Lemmas.Riemannian.Weitzenbock.Adapted
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The volume of a frame

In coordinates, the linear map taking coefficients to the combination of the fields of a frame
takes Lebesgue measure to Lebesgue measure times the inverse absolute determinant of the matrix of
the fields.
-/

open MeasureTheory

noncomputable section

namespace Riemannian

namespace Weitzenbock

variable {ι W : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

omit [DecidableEq ι] in
/-- The map of a frame in coordinates is multiplication by the matrix of its fields. -/
theorem ofLp_frameMap (F : DiracFrame ι (EuclideanSpace ℝ ι) W) (y : EuclideanSpace ℝ ι)
    (c : ι → ℝ) :
    WithLp.ofLp (frameMap F y c) = (Matrix.of fun b a => F.vec a y b).mulVec c := by
  ext b
  simp [frameMap, Matrix.mulVec, dotProduct, mul_comm]

/-- The map of a frame takes the volume of coefficient space to the volume divided by the absolute
determinant of the frame. -/
theorem map_frameMap_volume (F : DiracFrame ι (EuclideanSpace ℝ ι) W) (y : EuclideanSpace ℝ ι)
    (h : (Matrix.of fun b a => F.vec a y b).det ≠ 0) :
    Measure.map (frameMap F y) volume =
      ENNReal.ofReal |(Matrix.of fun b a => F.vec a y b).det|⁻¹ • volume := by
  have e : (frameMap F y : (ι → ℝ) → EuclideanSpace ℝ ι) =
      WithLp.toLp 2 ∘ Matrix.toLin' (Matrix.of fun b a => F.vec a y b) := by
    funext c
    simp [Matrix.toLin'_apply, ← ofLp_frameMap]
  rw [e, ← Measure.map_map (PiLp.volume_preserving_toLp ι).measurable
    (LinearMap.continuous_of_finiteDimensional _).measurable,
    Real.map_matrix_volume_pi_eq_smul_volume_pi h, Measure.map_smul,
    (PiLp.volume_preserving_toLp ι).map_eq, abs_inv]

end Weitzenbock

end Riemannian
