/-
Variations near a holomorphic curve are concentrated on it.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.SurfaceComodes
import Canon.Lemmas.SeibergWitten.VortexSurface.WideCurve

/-!
# Variations near a curve are concentrated on it

Near a holomorphic curve a variation that nearly solves the formal adjoint of the linearised
Seiberg-Witten equations is concentrated on the curve: with a factor that vanishes on the curve it
is small.

## Main result

* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_isConcentratedField`
-/

open Filter Manifold FurtherProofs.MonopoleKnot SeibergWitten.VortexLine Set
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ} {X : WideCurve Y g}

/-- **Variations near the curve are concentrated** on it, in terms of the formal adjoint. -/
theorem WideCurve.IsWide.exists_isConcentratedField {K κ A r ℓ α β h : ℝ}
    {p q q' : Fin g → Bool → ℝ} (hX : X.IsWide he u K κ A r ℓ α β h p q q') {κ₀ : ℝ} {f : ℂ → ℝ}
    (hf : IsProfile κ₀ f) (hκ₀ : 0 < κ₀) {θ : ℝ → Y → ℝ} (hθ : HasBoundedDerivs e θ)
    (hθw : ∀ t y, θ t y ≠ 0 → 2 ≤ X.w t y) : ∃ (C : ℝ) (D : (ℝ → Y → ℝ) → ℝ), ∀ᶠ ρ in atTop,
      ∀ (A φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair), X.IsNear he u κ₀ f 1 ρ A φ →
        IsTestField univ V → IsConcentratedField e X.σ univ D ρ
          (C * (pathMean e V + pathMean e (pathHessian he u (-1) A φ V)))
          fun t y => θ t y • V t y := by
  obtain ⟨m₀, hm₀, hm⟩ := hX.exists_le_strength
  have hle {χ : ℝ → Y → ℝ} (hχ : HasBoundedDerivs e χ) : ∃ C, 0 ≤ C ∧ ∀ V : ℝ → Y → SpinorPair,
      IsTestField univ V → pathMean e (fun t y => χ t y • V t y) ≤ C * pathMean e V := by
    obtain ⟨C, hC⟩ := hχ.exists_norm_le []
    refine ⟨|C|, abs_nonneg C, fun V hV => pathMean_le_mul he (abs_nonneg C) hV fun t y => ?_⟩
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right ((hC t y).trans (le_abs_self C)) (norm_nonneg _)
  have hlarge (χ : ℝ → Y → ℝ) (hχ : HasBoundedDerivs e χ) (h0 : ∀ t y, X.σ t y = 0 → χ t y = 0) :
      ∃ D, 0 ≤ D ∧ ∀ ρ (A φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair),
        X.IsNear he u κ₀ f 1 ρ A φ → IsTestField univ V →
          ρ * pathMean e (fun t y => χ t y • θ t y • V t y) ≤
            D * (pathMean e V + pathMean e (pathHessian he u (-1) A φ V)) := by
    have hq : HasBoundedDerivs e fun t y => χ t y * θ t y :=
      (hχ.prodMk he hθ).comp he (Φ := fun p => p.1 * p.2) contDiff_mul
    obtain ⟨C, ρ₀, hC, h1⟩ := hX.isCurveSetting.exists_mul_pathMean_smul_le hX.isTransverseSection
      hf hκ₀ hX.strength hm₀ hm hX.exists_strength_sub_le (w := fun t y => 3 / 2 * X.w t y)
      (hX.weight.comp he (contDiff_const.mul contDiff_id))
      (fun t y h => hX.mem_of_weight_pos t y (by linarith)) hq
      (fun t y h => by rw [h0 t y h, zero_mul])
      fun t y h => by linarith [hθw t y (right_ne_zero_of_mul h)]
    obtain ⟨Q, hQ, h2⟩ := hle hq
    refine ⟨C + |ρ₀| * Q, by positivity, fun ρ A φ V hA hV => ?_⟩
    simp only [smul_smul]
    have hv := pathMean_nonneg (e := e) V
    have hl := pathMean_nonneg (e := e) (pathHessian he u (-1) A φ V)
    obtain h3 | h3 := le_total ρ₀ ρ
    · refine (h1 ρ A φ V h3 hA.contMDiff_form hA.contMDiff_spinor hA.norm_sub_le hV).trans ?_
      gcongr
      exact le_add_of_nonneg_right (by positivity)
    · calc _ ≤ |ρ₀| * (Q * pathMean e V) := mul_le_mul (h3.trans (le_abs_self ρ₀)) (h2 V hV)
            (pathMean_nonneg _) (abs_nonneg _)
        _ ≤ _ := by
          rw [← mul_assoc]
          exact mul_le_mul (le_add_of_nonneg_left hC) (le_add_of_nonneg_right hl) hv (by positivity)
  choose! D hD0 hD using hlarge
  obtain ⟨C, hC, h1⟩ := hle hθ
  refine ⟨C + 1, D, .of_forall fun ρ A φ V hA hV => ?_⟩
  have hv := pathMean_nonneg (e := e) V
  have hl := pathMean_nonneg (e := e) (pathHessian he u (-1) A φ V)
  refine ⟨hV.smul_of_tsupport hθ.contMDiff (subset_univ _), (h1 V hV).trans ?_, fun χ hχ h0 => ?_⟩
  · nlinarith
  · replace h0 (t : ℝ) (y : Y) := h0 t y trivial
    exact (hD χ hχ h0 ρ A φ V hA hV).trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (add_nonneg hv hl) (le_add_of_nonneg_left hC)) (hD0 χ hχ h0))

end SeibergWitten.VortexSurface
