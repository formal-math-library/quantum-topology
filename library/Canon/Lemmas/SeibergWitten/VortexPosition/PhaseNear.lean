/-
Solutions of the Seiberg-Witten equations that are near each other near a point, up to a phase.
-/
import Canon.Lemmas.SeibergWitten.VortexPosition.PhaseAt
import Canon.Lemmas.SeibergWitten.VortexSurface.Basic

/-!
# Phases near a point

Two paths of forms and spinors may be near each other near a point, up to a phase. Lengths are
measured in units that depend on the point.

## Main definitions

* `SeibergWitten.VortexPosition.IsWithin`: distances on the product of the line with a
  three-manifold.
* `SeibergWitten.VortexPosition.HasPhaseNear`: paths that are near each other near a point.
-/

open Manifold FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold Quaternion

namespace SeibergWitten.VortexPosition

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- The distance of the points `p` and `q` of `ℝ × Y` is at most `ρ`, if the frame `e` is
orthonormal: functions whose derivatives have at most the length one change by at most `ρ`. -/
def IsWithin (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (ρ : ℝ) (p q : ℝ × Y) : Prop :=
  ∀ f : ℝ → Y → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => f p.1 p.2) →
    (∀ t y h, |VortexSurface.pathDeriv e f t y h| ≤ ‖h‖) → |f q.1 q.2 - f p.1 p.2| ≤ ρ

/-- Near the point `p`, in a ball of the radius `X / s`, there is a phase that takes the path `z` to
`z'`, up to `δ s`. The spinor of `z` is at most `K s` at `p`, and it is not small at all points of a
ball of the radius `K / s`. -/
structure HasPhaseNear [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (K X δ s : ℝ) (z z' : ℝ → MonopoleFloer.Field Y)
    (p : ℝ × Y) : Prop where
  exists_phase : ∃ g : ℝ × Y → ℂ, ∀ q, IsWithin e (X / s) p q →
    IsPhaseAt he u (fun t => (z t).2) (fun t => (z' t).2) (δ * s) 1 z z' g q
  exists_le_norm : ∃ q, IsWithin e (K / s) p q ∧ s ≤ K * ‖(z q.1).2 q.2‖
  norm_le : ‖(z p.1).2 p.2‖ ≤ K * s

end SeibergWitten.VortexPosition
