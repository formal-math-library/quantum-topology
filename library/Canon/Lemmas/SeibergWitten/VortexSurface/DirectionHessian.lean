/-
The linearised equations see only the direction of the field of the spin-c structure.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.SameDirection

/-!
# Linearised equations for fields with the same direction

The vector field of the spin-c structure enters the linearised equations along a path of pairs by
its direction only.

## Main results

* `SeibergWitten.VortexSurface.pathHessian_eq_of_direction`.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u u' : (y : Y) → TangentSpace (𝓡 3) y}

/-- The **linearised equations** along a path of pairs, for fields with the same direction. -/
theorem pathHessian_eq_of_direction (h : direction he u = direction he u') :
    pathHessian he u = pathHessian he u' := by
  have h0 : dirac he u = dirac he u' := by
    unfold dirac SeibergWitten.spinorDeriv
    rw [h]
  have h1 : linearizationSymbol he u = linearizationSymbol he u' := by
    unfold linearizationSymbol linearizationSpinor linearizationForm linearizationFunction
    rw [h, h0]
  have h2 : sliceTerm u 0 he = sliceTerm u' 0 he := funext fun y =>
    ContinuousLinearMap.ext fun v => congrArg (fun f => tripleValue
      (f y ((2 : ℝ) • (0 : MonopoleFloer.Field Y).2 y) ((0 : MonopoleFloer.Field Y).1 y)
        (valueTriple v, 0))) h1
  unfold pathHessian
  rw [h2, h]

end SeibergWitten.VortexSurface
