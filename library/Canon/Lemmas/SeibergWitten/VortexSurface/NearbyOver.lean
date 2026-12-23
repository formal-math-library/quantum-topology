import Canon.Lemmas.SeibergWitten.VortexSurface.Estimates

/-!
# Pairs near a start over a part

A static pair on a three-manifold can be near an approximate solution with thin vortices over a part
of the manifold only, for example up to gauge, or if the metrics agree over this part. Here the
difference moves the vortices by less than their width.

## Main definitions

* `SeibergWitten.VortexSurface.IsNearbyOver`: pairs near a start over a set.
-/

open Manifold
open FurtherProofs.MonopoleKnot (SpinorPair)
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- Over the set `B` the static pair `z` is the sum of the static pair `(A, φ)` and the variation
`V`, which is slowly small for vortices of width `ρ⁻¹`. -/
structure IsNearbyOver (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v m : Y → Fin 3 → ℝ) (τ ρ : ℝ) (A φ : Y → ℍ[ℝ])
    (B : Set Y) (V : Y → SpinorPair) (z : MonopoleFloer.Field Y) : Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ V
  isSlowlySmall : IsSlowlySmall he u (fun _ => v) (fun _ => m) τ ρ (fun _ _ => 1) fun _ => V
  form_eq (y : Y) (hy : y ∈ B) : A y - 2 * star (V y).fst = imQ (z.1 y)
  spinor_eq (y : Y) (hy : y ∈ B) : φ y + (V y).snd = z.2 y

/-- Smaller sets and weaker bounds. -/
theorem IsNearbyOver.mono {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {v m : Y → Fin 3 → ℝ} {τ τ' ρ : ℝ} {A φ : Y → ℍ[ℝ]}
    {B B' : Set Y} {V : Y → SpinorPair} {z : MonopoleFloer.Field Y}
    (h : IsNearbyOver he u v m τ ρ A φ B V z) (hρ : 1 ≤ ρ) (hτ : τ ≤ τ') (hB : B' ⊆ B) :
    IsNearbyOver he u v m τ' ρ A φ B' V z where
  contMDiff := h.contMDiff
  isSlowlySmall s := (h.isSlowlySmall s).imp
    (·.trans (Real.rpow_le_rpow_of_exponent_le hρ (by linarith)))
    (·.trans (Real.rpow_le_rpow_of_exponent_le hρ (by linarith)))
  form_eq y hy := h.form_eq y (hB hy)
  spinor_eq y hy := h.spinor_eq y (hB hy)

end SeibergWitten.VortexSurface
