/-
The modes that border the equations along a curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Mode

/-!
# The modes that border the equations along a curve

A normal field along a holomorphic curve moves the thin vortices along it. The variation, scaled by
a constant, has nearly the norm of the normal field. These variations border the linearised
equations where the linearised equation of the curve has a kernel.

## Main definition

* `SeibergWitten.VortexSurface.unitMode`: the variation for a normal field.
-/

open Manifold MeasureTheory FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The variation of thin vortices along the zeros of `σ` under the translation by the normal field
`q`, scaled such that its norm is nearly that of `q` along the curve. -/
def unitMode (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ) (κ : ℝ) (g : ℂ → ℝ)
    (σ : ℝ → Y → ℍ[ℝ]) (d : ℝ) (foot : ℝ × Y → ℝ × Y) (q : ℝ → Y → ℍ[ℝ]) (ρ t : ℝ) (y : Y) :
    SpinorPair :=
  (√(∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2))⁻¹ •
    mode v e κ g ρ σ (normalField he u v σ d foot q) t y

end SeibergWitten.VortexSurface
