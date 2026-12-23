/-
Integrals of the images of real forms under linear maps.
-/
import Canon.Manifold.Integral

/-!
# Linear images of real forms

## Main results

* `Manifold.integral_compReal`: the integral commutes with linear maps out of the reals.
-/

open Module MeasureTheory
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] {k : ℕ}

/-- The integral of the image of a real form under a linear map is the image of its integral. -/
theorem integral_compReal {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (o : Orientation I M) (β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) (L : ℝ →L[ℝ] F) :
    integral I o (fun x => L.compContinuousAlternatingMap (β x)) = L (integral I o β) := by
  have hL (y : ℝ) : L y = y • L 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  by_cases h : k = finrank ℝ E
  · unfold integral
    rw [dif_pos h, dif_pos h, hL, finsum_smul]
    refine finsum_congr fun c => ?_
    rw [← integral_smul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    exact (congrArg _ (hL _)).trans (smul_assoc _ _ _).symm
  · simp [integral, h]

end Manifold

end
