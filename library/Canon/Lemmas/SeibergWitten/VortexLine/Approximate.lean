/-
Pairs of a connection and a spinor near vortices along closed orbits and near a vacuum elsewhere.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.Tube

/-!
# Approximate solutions with vortices along closed orbits

For a large perturbation the solutions of the Seiberg-Witten equations that belong to a set of
closed orbits with multiplicities look in tubes about the orbits like a vortex with a correction of
the next order. Outside the spinor is large and the connection and the derivatives of the spinor are
small in comparison.

## Main definitions

* `SeibergWitten.VortexLine.IsCorrection`: the equation of the correction.
* `SeibergWitten.VortexLine.IsApproximate`: these properties.
* `SeibergWitten.VortexLine.IsNear`: vortices along the orbits, without corrections.
-/

open Complex Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.PlaneVortex
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The part `y` of the first correction of the vortex along the orbit of a linear tube. -/
structure IsCorrection (T : LinearTube e) (κ : ℝ) (q α : ℂ → ℂ)
    (η : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)) : Prop where
  isDecaying : IsDecaying η
  periodic (t : ℝ) : η (t + T.period) = η t
  re_eq_zero (t : ℝ) (z : ℂ) : (η t z 0).re = 0
  equation (t : ℝ) (z : ℂ) : adjointLinearised κ q α (η t) z +
    I • flow (T.rotation t) (T.shear t) z • translationMode κ q α z = 0

/-- A smooth pair near the vortices with their corrections `η` in tubes about closed orbits, in
lengths `ρ⁻¹`, and near the vacuum `x` off the tubes. Outside the tubes of radius `R / ρ` the spinor
is large if `R` and `ρ` are. -/
structure IsApproximate {ι : Type*} (T : ι → LinearTube e) (κ : ℝ) (q α : ι → ℂ → ℂ)
    (x : MonopoleFloer.Field Y) (η : ι → ℝ → ℂ → EuclideanSpace ℂ (Fin 2)) (C ρ : ℝ)
    (w : MonopoleFloer.Field Y) : Prop where
  smooth : IsSmoothField w
  norm_sub_le (i : ι) (p : ℝ × ℂ) (hp : ‖p.2‖ < (T i).radius / 3) :
    ‖extendedSection (0, w) (T i p) -
        vortexSection κ (q i) (α i) ρ ((T i).rotation p.1) ((T i).shear p.1) p.2 -
      √(2 * κ) • pairValue 0 (η i p.1 (ρ * p.2))‖ * ρ ≤ C
  norm_vacuum_le (y : Y) (hy : ∀ i, y ∉ (T i).image ((T i).radius / 4)) :
    ‖w.1 y - x.1 y‖ ≤ C ∧ ‖w.2 y - (ρ * √(2 * κ)) • x.2 y‖ ≤ C
  le_norm (R : ℝ) (hR : 0 < R) (y : Y) (hy : ∀ i, y ∉ (T i).image (R / ρ)) :
    ρ * √(2 * κ) * (1 - C / R - C / ρ) ≤ ‖w.2 y‖ ∧ ‖w.1 y‖ ≤ C * (1 + ρ / R) ∧
      ∀ k, ‖frameDeriv e k w.2 y‖ ≤ C * ρ * (1 + ρ / R)

/-- A smooth pair that differs by at most `δ ρ` from vortices along the closed orbits and from the
vacuum `x` off the tubes. -/
structure IsNear {ι : Type*} (T : ι → LinearTube e) (κ : ℝ) (q α : ι → ℂ → ℂ)
    (x : MonopoleFloer.Field Y) (δ ρ : ℝ) (w : MonopoleFloer.Field Y) : Prop where
  smooth : IsSmoothField w
  norm_sub_le (i : ι) (p : ℝ × ℂ) (hp : ‖p.2‖ < (T i).radius / 3) :
    ‖extendedSection (0, w) (T i p) -
      pairValue !₂[ρ * q i (ρ * p.2), ρ * √(2 * κ) * α i (ρ * p.2)] 0‖ ≤ δ * ρ
  norm_vacuum_le (y : Y) (hy : ∀ i, y ∉ (T i).image ((T i).radius / 4)) :
    ‖w.1 y - x.1 y‖ ≤ δ * ρ ∧ ‖w.2 y - (ρ * √(2 * κ)) • x.2 y‖ ≤ δ * ρ

end SeibergWitten.VortexLine
