/-
Estimates for the linearised Seiberg-Witten equations on parts of the product with the line.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowField

/-!
# Local estimates for slow and fast parts

The estimates of `VortexSurface.Estimates` can be proved on the sets of an open cover. Where the
perturbation is small, vortices are wide, and the fast parts are not as small as elsewhere.

## Main definition

* `SeibergWitten.VortexSurface.HasLocalEstimates`: the estimates on a set.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The estimates for slow and fast parts of variations with support in `Ω`, at a pair `(A, φ)`
whose vortices have a width between `ρ⁻¹` and `θ⁻¹`. For `θ = ρ` this is `HasSlowEstimates`. -/
structure HasLocalEstimates (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v m : ℝ → Y → Fin 3 → ℝ) (Ω : Set (ℝ × Y)) (K ρ θ : ℝ)
    (A φ : ℝ → Y → ℍ[ℝ]) : Prop where
  pathFour_sq_le (V : ℝ → Y → SpinorPair) (hV : IsTestField Ω V) :
    pathFour e V ^ 2 ≤ K * (ρ * pathMean e V *
      (pathMean e V + pathMean e (pathHessian he u 1 A φ V)) +
        pathMean e (pathHessian he u 1 A φ V) ^ 2)
  pathFour_fast_le (V : ℝ → Y → SpinorPair) (hV : IsTestField Ω V) :
    pathFour e (fun t y => V t y - slowPart (v t y) (m t y) (direction he u y) (V t y)) ≤
      K * (pathMean e V + pathMean e (pathHessian he u 1 A φ V))
  pathMean_fast_le (U : ℝ → Y → SpinorPair) (hU : IsTestField Ω U) :
    θ * pathMean e (fun t y => U t y - slowValue (v t y) (m t y) (direction he u y) (U t y)) ≤
      K * (pathMean e U + pathMean e (pathHessian he u (-1) A φ U))

end SeibergWitten.VortexSurface
