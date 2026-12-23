/-
The mass of functions for a spinor near a given one.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Norms
import Canon.Lemmas.SeibergWitten.VortexSurface.PathMean
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowField

/-!
# The mass of nearby spinors

If functions are not concentrated where a spinor of size `ρ` is small, then this is so for spinors
that are almost as large.

## Main result

* `SeibergWitten.VortexSurface.exists_pathMean_mul_sq_le_of_hasMass`
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- **The mass of a nearby spinor**: if functions are not concentrated where the spinor `φ'` is
small, then they are not where `φ` is, for a spinor `φ` that is almost as large. -/
theorem exists_pathMean_mul_sq_le_of_hasMass
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) (K : ℝ) {L : ℝ}
    (hL : 0 ≤ L) : ∃ C : ℝ, ∀ {Ω : Set (ℝ × Y)} {ρ : ℝ} {Λ : ℝ → Y → ℝ} {φ φ' : ℝ → Y → ℍ[ℝ]},
      C ≤ ρ → HasMass Ω K ρ φ' e → Continuous (fun p : ℝ × Y => φ p.1 p.2) →
      (∀ t y, (t, y) ∈ Ω → |Λ t y| ≤ L * ρ ∧ ‖φ' t y‖ ≤ L * (‖φ t y‖ + 1)) →
      ∀ f : ℝ → Y → ℝ, IsTestField Ω f → pathMean e (fun t y => Λ t y * f t y) ^ 2 ≤
        C * ((∑ i, pathMean e (fun t y => pathDeriv e f t y (unit i)) ^ 2) +
          pathMean e (fun t y => ‖φ t y‖ * f t y) ^ 2) := by
  refine ⟨1 + 4 * |K| * (1 + L ^ 2) ^ 2, fun {Ω ρ Λ φ φ'} hρ h hφ h' f hf => ?_⟩
  have hfc := hf.isCompactPath
  have h1 := (h f hf).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity))
  have hf0 {t : ℝ} {y : Y} (hp : (t, y) ∉ Ω) : f t y = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => f p.1 p.2) fun h => hp (hf.2.2 h)
  have hρ1 : 1 ≤ ρ := le_trans (le_add_of_nonneg_right (by positivity)) hρ
  have h2 : pathMean e (fun t y => ‖φ' t y‖ * f t y) ≤
      L * pathMean e (fun t y => ‖φ t y‖ * f t y) + L * pathMean e f := by
    refine (IsCompactPath.norm_le_add he (hfc.of_eq_zero (hφ.norm.mul hfc.1)
      fun t y h => by rw [h, mul_zero]) hfc hL hL fun t y => ?_).1
    by_cases hp : (t, y) ∈ Ω
    · rw [norm_mul, norm_norm, norm_mul, norm_norm, ← mul_assoc, ← add_mul, ← mul_add_one]
      exact mul_le_mul_of_nonneg_right (h' t y hp).2 (norm_nonneg _)
    · simp [hf0 hp]
  have h3 : pathMean e (fun t y => Λ t y * f t y) ≤ L * ρ * pathMean e f := by
    refine hfc.pathMean_le_mul he (by positivity) fun t y => ?_
    by_cases hp : (t, y) ∈ Ω
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (h' t y hp).1 (norm_nonneg _)
    · simp [hf0 hp]
  set F := pathMean e f
  set P := pathMean e fun t y => ‖φ t y‖ * f t y
  set D := ∑ i, pathMean e (fun t y => pathDeriv e f t y (unit i)) ^ 2 with hD
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hK := abs_nonneg K
  have h4 : pathMean e (fun t y => ‖φ' t y‖ * f t y) ^ 2 ≤ 2 * L ^ 2 * (P ^ 2 + F ^ 2) := by
    refine (pow_le_pow_left₀ (pathMean_nonneg _) h2 2).trans ?_
    linarith [mul_nonneg (sq_nonneg L) (sq_nonneg (P - F))]
  have h5 := mul_le_mul_of_nonneg_left (add_le_add_right h4 D) hK
  have h6 : 4 * (|K| * L ^ 2) * F ^ 2 ≤ ρ ^ 2 * F ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg F)
    have h7 : 0 ≤ |K| * (1 + L ^ 2 + L ^ 4) := by positivity
    linarith [le_self_pow₀ hρ1 two_ne_zero]
  have h7 : ρ ^ 2 * F ^ 2 ≤ 4 * |K| * (1 + L ^ 2) * (D + P ^ 2) := by
    have h8 : 0 ≤ |K| * D := by positivity
    have h9 : 0 ≤ |K| * P ^ 2 := by positivity
    have h10 : 0 ≤ |K| * L ^ 2 * D := by positivity
    linarith
  have h8 := mul_le_mul_of_nonneg_left h7 (sq_nonneg L)
  have h9 : 0 ≤ |K| * (1 + L ^ 2) * (D + P ^ 2) := by positivity
  refine (pow_le_pow_left₀ (pathMean_nonneg _) h3 2).trans ?_
  linarith [sq_nonneg P]

end SeibergWitten.VortexSurface
