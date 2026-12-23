/-
Solutions of the Seiberg-Witten equations along a flat ray.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.Basic

/-!
# Solutions along a flat ray

Where the field near a flat ray points forward, the part of the spinor along the field is a section
whose zeros are a curve near the ray.

## Main definitions

* `SeibergWitten.FlatRay.IsAlongRay`: solutions that are near a ray at many of its points.
* `SeibergWitten.FlatRay.rayPart`: the part of the spinor along the field.
* `SeibergWitten.FlatRay.IsAxisSolution`: solutions along a ray on which the field does not vanish.
-/

open Complex Metric SeibergWitten.MovingField
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.FlatRay

/-- A solution that is near the ray at each point of `B`. -/
def IsAlongRay (D L κ : ℝ) (B : Set ℂ) (k : ℝ → ℝ) (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ)
    (α β : ℂ × ℂ → ℂ) : Prop :=
  ∀ b ∈ B, IsRaySolution D L κ (zoomProfile b.im 1 k) (zoomForm b 1 A) (zoomSection b 1 α)
    (zoomSection b 1 β)

/-- The first part of the vacuum near a ray on which the field points forward. -/
def rayVacuumFst (k : ℝ → ℝ) (p : ℂ × ℂ) : ℂ := (√((rayLength k p + rayFst k p) / 2) : ℝ)

/-- The second part of the vacuum near a ray on which the field points forward. -/
def rayVacuumSnd (k : ℝ → ℝ) (p : ℂ × ℂ) : ℂ := raySnd k p / rayVacuumFst k p

/-- The part of the spinor along the field, where the field points forward on the ray. -/
def rayPart (k : ℝ → ℝ) (α β : ℂ × ℂ → ℂ) : ℂ × ℂ → ℂ :=
  firstPart (rayVacuumFst k) (rayVacuumSnd k) α β

/-- The length of the field far from the start of a flat ray. -/
def slowCube (a θ t : ℝ) : ℝ := a * (1 + θ * t) ^ 3

/-- Complex conjugation of both factors. -/
def mirror : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ := conjCLE.prodCongr conjCLE

/-- A solution over a disc of radius `M`, for the field near a ray on which it points forward. The
zeros of the part along the field are at most at the distance one from the ray, and wind `m` times
round it. -/
structure IsAxisSolution (m : ℕ) (D M κ : ℝ) (k : ℝ → ℝ) (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ)
    (α β : ℂ × ℂ → ℂ) : Prop where
  isThickSolution : IsThickSolution (rayVacuumFst k) (rayVacuumSnd k) α β A D κ
    (ball 0 M ×ˢ ball 0 2)
  le_norm_sq (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ) M ×ˢ ball (0 : ℂ) 2) (h1 : 1 ≤ ‖p.2‖) :
    3 / 4 ≤ ‖rayPart k α β p‖ ^ 2
  exists_phase : ∃ ξ : ℂ × ℂ → ℝ, ContDiffOn ℝ ∞ ξ {p ∈ ball 0 1 ×ˢ ball 0 2 | 1 < ‖p.2‖} ∧
    ∀ p ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 2, 1 < ‖p.2‖ →
      rayPart k α β p * ‖p.2‖ ^ m = ‖rayPart k α β p‖ * p.2 ^ m * exp (I * ξ p)

end SeibergWitten.FlatRay
