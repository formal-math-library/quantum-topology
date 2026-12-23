/-
Static pairs that are near an approximate solution in the mean.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyLine

/-!
# Static pairs near an approximate solution in the mean

Along a path of monopoles the gauge is fixed by continuity. At its end the monopole is near an
approximate solution with thin vortices, but the difference of the one-forms is small in the mean
only. The spinors are near each other at all points.

## Main definition

* `SeibergWitten.VortexSurface.IsNearbyMean`: such pairs.

## Main result

* `SeibergWitten.VortexSurface.eventually_isNearbyMean`: pairs that are near the solution at all
  points.
-/

open Filter Manifold MeasureTheory FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y)

/-- The static pair `x` is the variation `V` of the static pair `(A, φ)`, and `V` is small in the
norm with exponent four. The spinors are near each other at all points. -/
structure IsNearbyMean (τ δ ρ : ℝ) (A φ : Y → ℍ[ℝ]) (V : Y → SpinorPair)
    (x : MonopoleFloer.Field Y) : Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ V
  form_eq (y : Y) : A y - 2 * star (V y).fst = imQ (x.1 y)
  spinor_eq (y : Y) : φ y + (V y).snd = x.2 y
  windowFour_le (s : ℝ) : windowFour e (fun _ => V) s ≤ ρ ^ (τ - 1 / 2)
  norm_snd_le (y : Y) : ‖(V y).snd‖ ≤ δ * ρ

/-- **Pairs near a start at all points** are near it in the mean. -/
theorem eventually_isNearbyMean {τ δ : ℝ} (hτ : τ < 1 / 2) (hδ : 0 < δ) : ∀ᶠ ρ in atTop,
    ∀ {A φ : Y → ℍ[ℝ]} {V : Y → SpinorPair} {x : MonopoleFloer.Field Y},
      IsNearbyEnd e τ ρ A φ V x → (∀ s, windowFour e (fun _ => V) s ≤ ρ ^ (τ - 1 / 2)) →
        IsNearbyMean e τ δ ρ A φ V x := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.2 hτ)).eventually_ge_atTop δ⁻¹,
    eventually_gt_atTop 0] with ρ h1 h2 A φ V x h hV
  refine ⟨h.contMDiff, h.form_eq, h.spinor_eq, hV, fun y =>
    (WithLp.norm_snd_le _ _).trans ((h.norm_le y).trans ?_)⟩
  have h3 : ρ = ρ ^ (1 / 2 - τ) * ρ ^ (1 / 2 + τ) := by
    rw [← Real.rpow_add h2]
    norm_num
  nth_rw 2 [h3]
  rw [← mul_assoc]
  refine le_mul_of_one_le_left (by positivity) ?_
  rwa [inv_le_iff_one_le_mul₀' hδ] at h1

end SeibergWitten.VortexSurface
