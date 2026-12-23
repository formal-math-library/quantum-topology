/-
Spinors with zeros near closed orbits.
-/
import Canon.Lemmas.EulerStructure.Turns
import Canon.Lemmas.SeibergWitten.VortexSurface.Basic

/-!
# Zeros near closed orbits

## Main definition

* `SeibergWitten.LargeField.IsNearOrbits T m δ a`: the zeros of `a` lie near the orbits of the tubes
  `T`, with the multiplicities `m`.
-/

open Manifold SeibergWitten.VortexLine
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The part `a` of a spinor is small only at points whose distance from the orbits of the tubes
`T i` is less than `δ`, and on circles of this radius about the orbits it turns `m i` times. -/
structure IsNearOrbits {ι : Type*} (T : ι → LinearTube e) (m : ι → ℕ) (δ : ℝ) (a : Y → ℍ[ℝ]) :
    Prop where
  le_norm_sq (y : Y) : (∀ i, y ∉ (T i).image δ) → 3 / 4 ≤ ‖a y‖ ^ 2
  exists_hasTurns (i : ι) : ∃ w : ℝ → ℂ, SmoothEulerStructure.HasTurns w (m i) ∧ ∀ t : ℝ,
    a (T i (0, δ * Complex.exp (2 * Real.pi * t * Complex.I))) = VortexSurface.orbitSpinor (w t)

end SeibergWitten.LargeField
