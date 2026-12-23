/-
The flux of the curvature of a path of pairs through a moving one-form.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.MovingLine

/-!
# The flux of the curvature

A path of pairs on a three-manifold has a mean of its curvature against a smooth path of one-forms.
If the perturbation of the Seiberg-Witten equations moves, such a flux is a part of the energy.

## Main definition

* `SeibergWitten.VortexSurface.curvatureFlux he u α z`: the flux.

## Main result

* `SeibergWitten.VortexSurface.curvatureFlux_smul`: a fixed one-form with a weight.
-/

open Manifold MeasureTheory MonopoleFloer Set
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x)

/-- The mean of the curvature of the path `z` against the path `α` of one-forms. -/
def curvatureFlux (α : ℝ → Y → Fin 3 → ℝ) (z : ℝ → MonopoleFloer.Field Y) : ℝ :=
  ∫ t, ∫ y, α t y ⬝ᵥ starCurvature he u (z t).1 y ∂frameVolume e

/-- **A fixed one-form** with a weight. -/
theorem curvatureFlux_smul (b : ℝ → ℝ) (η : Y → Fin 3 → ℝ) (z : ℝ → MonopoleFloer.Field Y) :
    curvatureFlux he u (fun t => b t • η) z = curvatureMean he u b η z := by
  simp only [curvatureFlux, curvatureMean, Pi.smul_apply, smul_dotProduct, smul_eq_mul,
    integral_const_mul]

end SeibergWitten.VortexSurface
