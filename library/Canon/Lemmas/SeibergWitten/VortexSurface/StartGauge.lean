/-
Gauge fixing near an approximate solution of the Seiberg-Witten equations.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.GaugeVariation
import Canon.Lemmas.SeibergWitten.VortexSurface.LocalScale
import Canon.Lemmas.SeibergWitten.VortexSurface.MovingLine
import Canon.Lemmas.SeibergWitten.VortexSurface.SupGauge

/-!
# Gauge fixing near an approximate solution

A pair that nearly solves the Seiberg-Witten equations on the product, and that is near an
approximate solution in comparison with the size of the perturbation, has gauge transforms that are
small variations of the approximate solution, almost orthogonal to the gauge orbit.

## Main result

* `SeibergWitten.VortexSurface.exists_isGaugeVariation_of_isMovingStart`
-/

open Filter FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The scale is at most the size of the perturbation. -/
theorem localScale_le_mul {Y : Type*} {w : ℝ → Y → Fin 3 → ℝ} {K ρ t : ℝ} {y : Y} (hρ : 1 ≤ ρ)
    (h : ‖w t y‖ ≤ K * ρ ^ 2) : localScale w (ρ ^ 2) t y ≤ (3 * K ^ 2 + 1) * ρ := by
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have h1 : (ρ ^ 2) ^ (4 / 3 : ℝ) ≤ ρ ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]
    exact Real.rpow_le_rpow_of_exponent_le hρ (by norm_num)
  have h2 : w t y ⬝ᵥ w t y ≤ 3 * (K * ρ ^ 2) ^ 2 := by
    refine (Finset.sum_le_card_nsmul _ _ ((K * ρ ^ 2) ^ 2) fun i _ => ?_).trans_eq
      (nsmul_eq_mul _ _)
    rw [← sq]
    have h3 := abs_le.1 ((norm_le_pi_norm (w t y) i).trans h)
    exact sq_le_sq' h3.1 h3.2
  have h3 : 1 ≤ 3 * K ^ 2 + 1 := by nlinarith
  refine le_of_pow_le_pow_left₀ four_ne_zero (by positivity) ?_
  rw [localScale_pow_four (sq_nonneg ρ), mul_pow]
  have h4 : 3 * K ^ 2 + 1 ≤ (3 * K ^ 2 + 1) ^ 4 := le_self_pow₀ h3 four_ne_zero
  have h5 := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ ρ ^ 4)
  linarith

/-- The least value of the scale. -/
theorem rpow_le_localScale_sq {Y : Type*} {w : ℝ → Y → Fin 3 → ℝ} {ρ t : ℝ} {y : Y}
    (hρ : 0 ≤ ρ) : ρ ^ (2 / 3 : ℝ) ≤ localScale w (ρ ^ 2) t y := by
  refine le_of_eq_of_le ?_ (rpow_le_localScale (sq_nonneg ρ))
  rw [← Real.rpow_natCast, ← Real.rpow_mul hρ]
  norm_num

/-- The errors of a start are small in comparison with the scale. -/
theorem exists_rpow_le_localScale_sq {Y : Type*} {ε : ℝ} (hε : 0 < ε) : ∃ ρ₀ : ℝ,
    ∀ ρ τ : ℝ, ρ₀ ≤ ρ → 4 * τ ≤ 1 → ∀ (w : ℝ → Y → Fin 3 → ℝ) (t : ℝ) (y : Y),
      ρ ^ (1 + τ) ≤ ε * localScale w (ρ ^ 2) t y ^ 2 := by
  obtain ⟨ρ₀, H⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop (y := 1 / 12) (by norm_num)).eventually_ge_atTop ε⁻¹)
  refine ⟨max 1 ρ₀, fun ρ τ hρ hτ w t y => ?_⟩
  obtain ⟨hρ1, hρ₀⟩ := max_le_iff.1 hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have h1 : ρ ^ (1 + τ) ≤ ρ ^ (5 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith)
  have h2 : (ρ ^ (2 / 3 : ℝ)) ^ 2 = ρ ^ (1 / 12 : ℝ) * ρ ^ (5 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le, ← Real.rpow_add hρ0]
    norm_num
  have h3 := pow_le_pow_left₀ (by positivity)
    (rpow_le_localScale_sq (w := w) (t := t) (y := y) hρ0.le) 2
  have h4 := mul_le_mul_of_nonneg_left (H ρ hρ₀) hε.le
  rw [mul_inv_cancel₀ hε.ne'] at h4
  have h5 := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ ρ ^ (5 / 4 : ℝ))
  have h6 := mul_le_mul_of_nonneg_left h3 hε.le
  rw [h2] at h6
  linarith

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- **Pairs near a start** have small variations in a nearly orthogonal gauge, if they solve the
equations up to a small error. -/
theorem exists_isGaugeVariation_of_isMovingStart (K : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ ε : ℝ, 0 < ε ∧
    ∀ τ : ℝ, 0 < τ → 4 * τ ≤ 1 → ∃ ρ₀ : ℝ, ∀ (ρ : ℝ) (v m w : ℝ → Y → Fin 3 → ℝ) (χ : ℝ → Y → ℝ)
      {k : ℕ} (W : Fin k → ℝ → Y → SpinorPair) (A φ A' φ' : ℝ → Y → ℍ[ℝ]), ρ₀ ≤ ρ →
      IsMovingStart he u w v m K τ ρ χ W A φ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A' p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ' p.1 p.2) →
      (∀ t y, ‖pathError he u w A' φ' t y‖ ≤ ε * localScale w (ρ ^ 2) t y ^ 2 ∧
        ‖A' t y - A t y‖ ≤ ε * localScale w (ρ ^ 2) t y ∧
        ‖φ' t y - φ t y‖ ≤ ε * localScale w (ρ ^ 2) t y) → ∀ η : ℝ, 0 < η →
      ∃ (θ : ℝ → Y → ℝ) (V : ℝ → Y → SpinorPair), IsGaugeVariation he u A φ A' φ' θ V ∧
        ∀ t y, ‖V t y‖ ≤ δ * localScale w (ρ ^ 2) t y ∧
          |(pathHessian he u 1 A φ V t y).fst.re| ≤ η := by
  obtain ⟨ε, Λ₀, hε, H2⟩ := exists_gauge_of_scale (he := he) hu hu0 (2 * |K|) hδ
  refine ⟨ε, hε, fun τ hτ hτ1 => ?_⟩
  obtain ⟨ρ₁, H1⟩ := exists_rpow_le_localScale_sq (Y := Y) hε
  obtain ⟨ρ₂, H3⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop (y := 2 / 3) (by norm_num)).eventually_ge_atTop Λ₀)
  refine ⟨max 1 (max ρ₁ ρ₂), fun ρ v m w χ k W A φ A' φ' hρ h hA' hφ' hd η hη => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨hρ1, hρ₁, hρ₂⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hw := h.contMDiff_perturbation
  have hK : K ≤ 2 * |K| := by linarith [le_abs_self K, abs_nonneg K]
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = localScale w (ρ ^ 2) := ⟨_, rfl⟩
  have hΛ1 (t : ℝ) (y : Y) : ρ ^ (2 / 3 : ℝ) ≤ Λ t y := hΛ ▸ rpow_le_localScale_sq hρ0.le
  have hΛ0 (t : ℝ) (y : Y) : 0 < Λ t y := (by positivity : 0 < ρ ^ (2 / 3 : ℝ)).trans_le (hΛ1 t y)
  have hE (t : ℝ) (y : Y) : ‖pathError he u w A φ t y‖ ≤ ε * Λ t y ^ 2 :=
    (h.norm_le t y).2.2.trans (hΛ ▸ H1 ρ τ hρ₁ hτ1 w t y)
  rw [← hΛ] at hd ⊢
  obtain ⟨θ, V, hθ, hV, h1⟩ := H2 w Λ A φ A' φ' (hΛ ▸ contMDiff_localScale (by positivity) hw)
    h.contMDiff_form h.contMDiff_spinor hA' hφ' (fun t y => (H3 ρ hρ₂).trans (hΛ1 t y))
    ⟨ρ ^ 2, fun t y => ⟨hΛ ▸ le_localScale_pow_three (sq_nonneg ρ),
      fun i => (hΛ ▸ localScale_mul_abs_pathDeriv_le (by positivity) hw
        (h.norm_pathDeriv_le t y i)).trans (mul_le_mul_of_nonneg_right
          (by linarith [le_abs_self K]) (sq_nonneg ρ))⟩⟩
    ⟨_, fun t y => hΛ ▸ localScale_le_mul hρ1 (h.norm_perturbation_le t y)⟩
    (fun f hf => (hΛ ▸ h.pathMean_scale_le f hf).trans (mul_le_mul_of_nonneg_right hK
      (by positivity)))
    (fun t y => ⟨(hΛ ▸ h.norm_spinor_le t y).trans (mul_le_mul_of_nonneg_right hK (hΛ0 t y).le),
      (hd t y).2.1, (hd t y).2.2, hE t y, (hd t y).1⟩) _ hη
  exact ⟨θ, V, ⟨hθ, hV, fun t y => (h1 t y).1, fun t y => (h1 t y).2.1⟩, fun t y => (h1 t y).2.2⟩

end SeibergWitten.VortexSurface
