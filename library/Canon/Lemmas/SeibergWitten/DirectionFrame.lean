/-
The direction of a field of a frame.
-/
import Canon.Lemmas.Manifold.ExpFrame
import Canon.SeibergWitten.Dirac
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Directions of the fields of a frame

The direction of a vector field in a frame is the vector of its coefficients, so that of the `j`-th
field of the frame is the `j`-th vector of the standard basis.

## Main results

* `SeibergWitten.direction_frame_eq`: the direction of a field of the frame.
-/

open scoped Manifold ContDiff
open Set Quaternion MeasureTheory Manifold

namespace SeibergWitten

section Reducible

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The direction of a field of the frame is a vector of the standard basis. -/
theorem direction_frame_eq (he : IsLocalFrameOn I E ∞ e univ) (j : Fin 3) :
    direction he (e j) = fun _ => Pi.single j 1 := by
  funext x i
  have hc : ∀ i, he.coeff i x (e j x) = if j = i then 1 else 0 :=
    fun i => he.coeff_self (mem_univ x) i j
  simp only [direction, hc, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases h : j = i <;> simp [h, eq_comm]

end Reducible

end SeibergWitten
