/-
Small motions of a closed three-manifold.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Steady

/-!
# Small motions

A surface in the product of the line with a three-manifold that comes to rest at an end is moved to
its limit by maps near the identity, which come to rest, too.

## Main definitions

* `SeibergWitten.VortexSurface.IsSmallMotion`: these maps.
-/

open Manifold
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- The maps `φ t` come to rest at both ends, and with their derivatives along the frame they are
within `δ` of the identity. -/
structure IsSmallMotion (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (δ : ℝ) (φ : ℝ → Y → Y) :
    Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × Y => φ p.1 p.2
  isSteady (f : Y → ℍ[ℝ]) (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f) : IsSteady e fun t y => f (φ t y)
  exists_mfderiv_apply (t : ℝ) (y : Y) (h : ℍ[ℝ]) : ∃ h' : ℍ[ℝ], ‖h' - h‖ ≤ δ * ‖h‖ ∧
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun p : ℝ × Y => (p.1, φ p.1 p.2)) (t, y)
      (tangentVector e (t, y) h) = tangentVector e (t, φ t y) h'

end SeibergWitten.VortexSurface
