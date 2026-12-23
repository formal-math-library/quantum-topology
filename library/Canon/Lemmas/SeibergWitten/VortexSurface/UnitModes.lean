/-
Bounds for the modes along a holomorphic curve that are uniform in the modes.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.BorderedModes
import Canon.Lemmas.SeibergWitten.VortexSurface.ConcentratedField
import Canon.Lemmas.SeibergWitten.VortexSurface.ModeMap
import Canon.Lemmas.SeibergWitten.VortexSurface.ModeNorm
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowComode
import Canon.Lemmas.SeibergWitten.VortexSurface.SmallNormalDiscs

/-!
# Uniform bounds for modes

The modes of both types along a holomorphic curve, scaled such that their norms are nearly those of
the spinors on the curve, are concentrated near the curve. The constants do not depend on the
spinors.

## Main definition

* `SeibergWitten.VortexSurface.unitComode`: the modes of the second type.

## Main results

* `SeibergWitten.VortexSurface.IsCurveSetting.exists_pathMean_unitMode_le`: bounds for the modes.
* `SeibergWitten.VortexSurface.IsCurveSetting.exists_abs_integral_unitMode_inner_sub_le`,
  `SeibergWitten.VortexSurface.IsCurveSetting.exists_abs_integral_unitComode_sub_le`: products.
* `SeibergWitten.VortexSurface.IsCurveSetting.exists_isConcentratedField`: modes are concentrated.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

section Modes

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The mode of the second type with the spinor `w` along the zeros of `σ`, scaled such that its
norm is nearly that of `w` along the curve. -/
def unitComode (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (κ : ℝ) (g : ℂ → ℝ) (σ : ℝ → Y → ℍ[ℝ]) (d : ℝ)
    (foot : ℝ × Y → ℝ × Y) (w : ℝ → Y → ℍ[ℝ]) (ρ t : ℝ) (y : Y) : SpinorPair :=
  (√(∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2))⁻¹ • comode he u κ g ρ σ (spread σ d foot w) t y

end Modes

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {κ d : ℝ} {g : ℂ → ℝ}
  {Ω Z : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y}
  {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- Fields that decay away from the curve, in terms of a spinor on the curve. With a factor that
vanishes on the curve they are small. -/
private theorem exists_pathMean_le_of_decay (h : IsCurveSetting he u v Ω σ P B d foot R) {c C : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) : ∃ K, 0 ≤ K ∧ ∀ (ρ D : ℝ) (w : ℝ → Y → ℍ[ℝ])
      (m : ℝ → Y → SpinorPair) (q : ℝ → Y → ℝ), 1 ≤ ρ → 0 ≤ D → IsTestField univ w →
      IsTestField Ω (spread σ d foot w) →
      (∀ t y, ‖m t y‖ ^ 2 ≤ C * ρ ^ 2 * Real.exp (-(c * (ρ * ‖σ t y‖))) *
        ‖spread σ d foot w t y‖ ^ 2) →
      (∀ t y, spread σ d foot w t y ≠ 0 → |q t y| ≤ D * ‖σ t y‖) →
        pathMean e m ≤ K * √(curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2) ∧
        ρ * pathMean e (fun t y => q t y • m t y) ≤
          D * K * √(curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2) := by
  have hn := contMDiff_direction he u h.contMDiff_field h.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (h.field_ne_zero y)
  obtain ⟨C₁, hC₁, h1⟩ := exists_integral_mul_exp_le hn hn1 h.contMDiff h.exists_norm_pathDerivs_le
    h.dotProduct_self h.isNormalSection h.isRetraction h.exists_norm_le (half_pos hc)
  refine ⟨max 1 (4 / c) * √(C * C₁), by positivity, fun ρ D w m q hρ hD hw hwΩ hm hq => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have h2 := h1 ρ w hρ hw hwΩ
  have hS : 0 ≤ curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2 := curveIntegral_norm_sq_nonneg hn hn1
    h.contMDiff h.exists_norm_pathDerivs_le h.dotProduct_self h.isNormalSection h.isRetraction
      h.exists_norm_le hw hwΩ
  generalize curveIntegral e σ foot (fun t y => ‖w t y‖ ^ 2) = S at *
  have hi : Integrable (fun p : ℝ × Y => ‖spread σ d foot w p.1 p.2‖ ^ 2 *
      Real.exp (-(c / 2 * (ρ * ‖σ p.1 p.2‖)))) (volume.prod (frameVolume e)) :=
    (hwΩ.integrable_mul_norm_sq he (Real.continuous_exp.comp
      ((h.isNormalSection.contMDiff.continuous.norm.const_mul ρ).const_mul (c / 2)).neg)).congr
        (.of_forall fun p => mul_comm _ _)
  have key {f : ℝ → Y → SpinorPair} {K : ℝ} (hK : 0 ≤ K) (hf : ∀ t y, ‖f t y‖ ^ 2 ≤
      K ^ 2 * (C * ρ ^ 2 * (‖spread σ d foot w t y‖ ^ 2 *
        Real.exp (-(c / 2 * (ρ * ‖σ t y‖)))))) : pathMean e f ≤ K * √(C * C₁) * √S := by
    rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    refine (integral_mono_of_nonneg (.of_forall fun p => sq_nonneg _)
      ((hi.const_mul _).const_mul _) (.of_forall fun p => hf p.1 p.2)).trans ?_
    rw [integral_const_mul, integral_const_mul, mul_assoc C, mul_assoc C]
    gcongr
  constructor
  · refine (key zero_le_one fun t y => (hm t y).trans ?_).trans ?_
    · rw [one_pow, one_mul, mul_assoc (C * ρ ^ 2), mul_comm (Real.exp _)]
      gcongr
      linarith [mul_nonneg hρ0.le (norm_nonneg (σ t y)),
        mul_nonneg hc.le (mul_nonneg hρ0.le (norm_nonneg (σ t y)))]
    · gcongr
      exact le_max_left _ _
  · have h3 : pathMean e (fun t y => q t y • m t y) ≤ D * (4 / c) / ρ * √(C * C₁) * √S := by
      refine key (by positivity) fun t y => ?_
      by_cases h0 : spread σ d foot w t y = 0
      · have h4 := hm t y
        rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero] at h4
        rw [h0, norm_smul, mul_pow]
        have h5 : ‖m t y‖ ^ 2 = 0 := le_antisymm h4 (sq_nonneg _)
        rw [h5]
        simp
      · have h4 := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hq t y h0) 2) (hm t y) (sq_nonneg _)
          (sq_nonneg _)
        have h5 := pow_le_pow_left₀ (by positivity) (mul_exp_neg_le (half_pos hc) (ρ * ‖σ t y‖)) 2
        rw [mul_pow _ (Real.exp _), mul_pow _ (Real.exp _), ← Real.exp_nat_mul, ← Real.exp_nat_mul]
          at h5
        have h6 := mul_le_mul_of_nonneg_left h5
          (by positivity : 0 ≤ D ^ 2 * C * ‖spread σ d foot w t y‖ ^ 2)
        rw [norm_smul, mul_pow, Real.norm_eq_abs]
        refine h4.trans (le_of_eq_of_le ?_ (h6.trans_eq ?_))
        · ring_nf
        · field_simp
          ring_nf
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀' hρ0] at h3
    refine h3.trans ?_
    rw [← mul_assoc D]
    gcongr
    exact le_max_right _ _

/-- **The modes are concentrated on the curve**, with constants that do not depend on the spinor on
the curve. -/
theorem IsCurveSetting.exists_pathMean_unitMode_le (h : IsCurveSetting he u v Ω σ P B d foot R)
    (hg : IsProfile κ g) (hκ : 0 < κ) : ∃ C, 0 ≤ C ∧ ∀ (ρ D : ℝ) (w : ℝ → Y → ℍ[ℝ])
      (q : ℝ → Y → ℝ), 1 ≤ ρ → 0 ≤ D → IsTestField univ w → IsTestField Ω (spread σ d foot w) →
      (∀ t y, spread σ d foot w t y ≠ 0 → |q t y| ≤ D * ‖σ t y‖) →
        ∀ m ∈ ({unitMode he u v κ g σ d foot w ρ, unitComode he u κ g σ d foot w ρ} :
          Set (ℝ → Y → SpinorPair)),
        pathMean e m ≤ C * √(curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2) ∧
          ρ * pathMean e (fun t y => q t y • m t y) ≤
            D * C * √(curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2) := by
  have hn1 (y : Y) := dotProduct_direction_self he u (h.field_ne_zero y)
  obtain ⟨c₁, C₁, hc₁, hC₁, h1⟩ := exists_norm_modeValue_sq_le hg hκ
  obtain ⟨c₂, C₂, hc₂, hC₂, h2⟩ := exists_norm_comode_sq_le hg hκ hn1 h.isNormalSection
  obtain ⟨M, hM⟩ := h.isNormalSection.exists_fieldBounds
    (contMDiff_direction he u h.contMDiff_field h.field_ne_zero) hn1 h.contMDiff
    h.exists_norm_pathDerivs_le
  obtain ⟨s, hs⟩ : ∃ s, s = (√(∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2))⁻¹ := ⟨_, rfl⟩
  obtain ⟨K₁, hK₁, h3⟩ := exists_pathMean_le_of_decay h hc₁
    (by positivity : 0 ≤ s ^ 2 * (C₁ * max 1 (4 * M) ^ 2))
  obtain ⟨K₂, hK₂, h4⟩ := exists_pathMean_le_of_decay h hc₂ (by positivity : 0 ≤ s ^ 2 * C₂)
  have hle {K x : ℝ} (hK : K ≤ max K₁ K₂) {a b : ℝ} (hx : 0 ≤ x) {D : ℝ} (hD : 0 ≤ D)
      (h : a ≤ K * x ∧ b ≤ D * K * x) : a ≤ max K₁ K₂ * x ∧ b ≤ D * max K₁ K₂ * x :=
    ⟨h.1.trans (by gcongr), h.2.trans (by gcongr)⟩
  refine ⟨max K₁ K₂, hK₁.trans (le_max_left _ _), fun ρ D w q hρ hD hw hwΩ hq m hm => ?_⟩
  have hρ0 : 0 ≤ ρ := zero_le_one.trans hρ
  rcases hm with rfl | rfl
  · refine hle (le_max_left _ _) (Real.sqrt_nonneg _) hD
      (h3 ρ D w _ q hρ hD hw hwΩ (fun t y => ?_) hq)
    have h5 : ‖normalField he u v σ d foot w t y‖ ≤ ‖spread σ d foot w t y‖ :=
      le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq
        (norm_sq_eq (h.dotProduct_self t y) (hn1 y)).symm) (norm_nonneg _)
    have h6 := h1 (ρ := ρ) (r := ‖σ t y‖) (x := max 1 (4 * M) * ‖spread σ d foot w t y‖)
      (q := star (normalVector e σ t y (normalField he u v σ d foot w t y)) * imQ (v t y))
      (w := normalField he u v σ d foot w t y) hρ0 (norm_nonneg _) ?_ ?_
    · rw [unitMode, ← hs, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      refine (mul_le_mul_of_nonneg_left h6 (sq_nonneg s)).trans_eq ?_
      ring
    · rw [norm_mul, norm_star, norm_imQ (h.dotProduct_self t y), mul_one]
      refine (hM.norm_normalVector_le t y _).trans ?_
      have h7 : 0 ≤ M := (norm_nonneg _).trans (hM.norm_le t y)
      exact mul_le_mul (le_max_right _ _) h5 (norm_nonneg _) (by positivity)
    · exact h5.trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
  · refine hle (le_max_right _ _) (Real.sqrt_nonneg _) hD
      (h4 ρ D w _ q hρ hD hw hwΩ (fun t y => ?_) hq)
    rw [unitComode, ← hs, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    refine (mul_le_mul_of_nonneg_left (h2 ρ _ t y hρ0) (sq_nonneg s)).trans_eq ?_
    ring

/-- **The norms of the modes** are nearly those of the spinors on the curve. -/
theorem IsCurveSetting.exists_abs_pathMean_unitMode_sub_le
    (h : IsCurveSetting he u v Ω σ P B d foot R) (hg : IsProfile κ g) (hκ : 0 < κ) :
    ∃ C, 0 ≤ C ∧ ∀ (ρ : ℝ) (w : ℝ → Y → ℍ[ℝ]), 1 ≤ ρ → IsTestField univ w →
      IsTestField Ω (spread σ d foot w) →
      ((∀ t y, imQ (v t y) * w t y = w t y * imQ (direction he u y)) →
        |pathMean e (unitMode he u v κ g σ d foot w ρ) ^ 2 -
            curveIntegral e σ foot (fun t y => ‖w t y‖ ^ 2)| ≤
          C / ρ * curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2) ∧
      (IsConormal he u v σ w → |pathMean e (unitComode he u κ g σ d foot w ρ) ^ 2 -
            curveIntegral e σ foot (fun t y => ‖w t y‖ ^ 2)| ≤
          C / ρ * curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2) := by
  have hn := contMDiff_direction he u h.contMDiff_field h.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (h.field_ne_zero y)
  obtain ⟨C, h1⟩ := exists_abs_pathMean_mode_sub_le hn hn1 h.contMDiff h.exists_norm_pathDerivs_le
    h.dotProduct_self h.isNormalSection h.isRetraction h.exists_norm_le hg hκ
  have hc := integral_norm_modeValue_sq_pos hg hκ (a := 1) (b := 1) (.inl one_ne_zero)
  refine ⟨|C| / ∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2, by positivity,
    fun ρ w hρ hw hwΩ => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have h2 := h1 ρ w hρ hw hwΩ
  have hS := curveIntegral_norm_sq_nonneg hn hn1 h.contMDiff h.exists_norm_pathDerivs_le
    h.dotProduct_self h.isNormalSection h.isRetraction h.exists_norm_le hw hwΩ
  have key {m : ℝ → Y → SpinorPair} {c S : ℝ} (hc : 0 < c) (hS : 0 ≤ S)
      (h : |pathMean e m ^ 2 - c * S| ≤ C / ρ * S) :
      |pathMean e (fun t y => (√c)⁻¹ • m t y) ^ 2 - S| ≤ |C| / c / ρ * S := by
    have h3 : pathMean e (fun t y => (√c)⁻¹ • m t y) ^ 2 = c⁻¹ * pathMean e m ^ 2 := by
      rw [pathMean_sq, pathMean_sq, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun p => ?_)
      simp only [norm_smul, mul_pow, norm_inv, inv_pow, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt hc.le]
    have h4 : c⁻¹ * pathMean e m ^ 2 - S = c⁻¹ * (pathMean e m ^ 2 - c * S) := by
      field_simp
    rw [h3, h4, abs_mul, abs_of_pos (inv_pos.2 hc)]
    refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_abs_self C) hρ0.le) hS)) (inv_pos.2 hc).le).trans_eq ?_
    ring
  exact ⟨fun h3 => key hc hS (h2.1 h3), fun h3 => key hc hS (h2.2 h3)⟩

/-- Products of fields that are scaled. -/
private theorem abs_inv_sqrt_mul_sub_le {c I S K : ℝ} (hc : 0 < c) (h : |I - c * S| ≤ K) :
    |(√c)⁻¹ * ((√c)⁻¹ * I) - S| ≤ K / c := by
  rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hc.le, le_div_iff₀' hc]
  refine le_of_eq_of_le ?_ h
  rw [← abs_of_pos hc, ← abs_mul, abs_of_pos hc, mul_sub, mul_inv_cancel_left₀ hc.ne']

/-- **The products of the modes** of the first type are nearly those of the normal fields on the
curve. -/
theorem IsCurveSetting.exists_abs_integral_unitMode_inner_sub_le
    (h : IsCurveSetting he u v Ω σ P B d foot R) (hg : IsProfile κ g) (hκ : 0 < κ) :
    ∃ C, 0 ≤ C ∧ ∀ (ρ : ℝ) (η η' : ℝ → Y → ℍ[ℝ]), 1 ≤ ρ → IsTestField univ η →
      IsTestField Ω (spread σ d foot η) →
      (∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y)) → IsTestField univ η' →
      IsTestField Ω (spread σ d foot η') →
      (∀ t y, imQ (v t y) * η' t y = η' t y * imQ (direction he u y)) →
      |∫ p : ℝ × Y, ⟪unitMode he u v κ g σ d foot η ρ p.1 p.2,
            unitMode he u v κ g σ d foot η' ρ p.1 p.2⟫ ∂(volume.prod (frameVolume e)) -
          curveIntegral e σ foot fun t y => ⟪η t y, η' t y⟫| ≤
        C / ρ * (√(curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2) *
          √(curveIntegral e σ foot fun t y => ‖η' t y‖ ^ 2)) := by
  obtain ⟨C, hC, h1⟩ := exists_abs_integral_mode_mode_sub_le
    (contMDiff_direction he u h.contMDiff_field h.field_ne_zero)
    (fun y => dotProduct_direction_self he u (h.field_ne_zero y)) h.contMDiff
    h.exists_norm_pathDerivs_le h.dotProduct_self h.isNormalSection h.isRetraction h.exists_norm_le
    hg hκ
  have hc := integral_norm_modeValue_sq_pos hg hκ (a := 1) (b := 1) (.inl one_ne_zero)
  refine ⟨C / ∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2, by positivity,
    fun ρ η η' hρ hη hηΩ hηv hη' hηΩ' hηv' => ?_⟩
  simp only [unitMode, real_inner_smul_left, real_inner_smul_right, integral_const_mul]
  refine (abs_inv_sqrt_mul_sub_le hc (h1 ρ η η' hρ hη hηΩ hηv hη' hηΩ' hηv')).trans_eq ?_
  ring

/-- **The products of the modes** of the second type are nearly those of the spinors on the
curve. -/
theorem IsCurveSetting.exists_abs_integral_unitComode_sub_le
    (h : IsCurveSetting he u v Ω σ P B d foot R) (hg : IsProfile κ g) (hκ : 0 < κ) :
    ∃ C, 0 ≤ C ∧ ∀ (ρ : ℝ) (x w : ℝ → Y → ℍ[ℝ]), 1 ≤ ρ → IsTestField univ x →
      IsTestField Ω (spread σ d foot x) → IsConormal he u v σ x → IsTestField univ w →
      IsTestField Ω (spread σ d foot w) → IsConormal he u v σ w →
      |∫ p : ℝ × Y, ⟪unitComode he u κ g σ d foot x ρ p.1 p.2,
            unitComode he u κ g σ d foot w ρ p.1 p.2⟫ ∂(volume.prod (frameVolume e)) -
          curveIntegral e σ foot fun t y => ⟪x t y, w t y⟫| ≤
        C / ρ * (√(curveIntegral e σ foot fun t y => ‖x t y‖ ^ 2) *
          √(curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2)) := by
  obtain ⟨C, hC, h1⟩ := exists_abs_integral_comode_sub_le
    (contMDiff_direction he u h.contMDiff_field h.field_ne_zero)
    (fun y => dotProduct_direction_self he u (h.field_ne_zero y)) h.contMDiff
    h.exists_norm_pathDerivs_le h.dotProduct_self h.isNormalSection h.isRetraction h.exists_norm_le
    hg hκ
  have hc := integral_norm_modeValue_sq_pos hg hκ (a := 1) (b := 1) (.inl one_ne_zero)
  refine ⟨C / ∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2, by positivity,
    fun ρ x w hρ hx hxΩ hxc hw hwΩ hwc => ?_⟩
  simp only [unitComode, real_inner_smul_left, real_inner_smul_right, integral_const_mul]
  refine (abs_inv_sqrt_mul_sub_le hc (h1 ρ x w hρ hx hxΩ hxc hw hwΩ hwc)).trans_eq ?_
  ring

/-- **The modes are concentrated fields**, with constants that do not depend on the spinor on the
curve. -/
theorem IsCurveSetting.exists_isConcentratedField (h : IsCurveSetting he u v Ω σ P B d foot R)
    (hσ : IsTransverseSection he u v σ) (hg : IsProfile κ g) (hκ : 0 < κ) :
    ∃ (C : ℝ) (D : (ℝ → Y → ℝ) → ℝ), 0 ≤ C ∧ ∀ (ρ : ℝ) (w : ℝ → Y → ℍ[ℝ]), 1 ≤ ρ →
      IsTestField univ w → IsTestField Ω (spread σ d foot w) →
      (∀ t y, σ t y = 0 → w t y ≠ 0 → (t, y) ∈ Z) →
        ∀ m ∈ ({unitMode he u v κ g σ d foot w ρ, unitComode he u κ g σ d foot w ρ} :
          Set (ℝ → Y → SpinorPair)),
        IsConcentratedField e σ Z D ρ (C * √(curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2)) m := by
  classical
  have hn := contMDiff_direction he u h.contMDiff_field h.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (h.field_ne_zero y)
  obtain ⟨C, hC, h1⟩ := h.exists_pathMean_unitMode_le hg hκ
  choose K hK using fun (χ : ℝ → Y → ℝ) (hχ : HasBoundedDerivs e χ) =>
    h.exists_abs_sub_foot_le hσ hχ
  refine ⟨C, fun χ => if hχ : HasBoundedDerivs e χ then |K χ hχ| else 0, hC,
    fun ρ w hρ hw hwΩ hwZ m hm => ⟨?_, (h1 ρ 0 w 0 hρ le_rfl hw hwΩ (by simp) m hm).1,
      fun χ hχ h0 => ?_⟩⟩
  · have hρ0 := zero_lt_one.trans_le hρ
    have h2 := isTestField_mode (κ := κ) hg hρ0 hn hn1 h.contMDiff h.dotProduct_self hσ.contMDiff
      hσ.imQ_mul (isTestField_normalField (he := he) (u := u) hn h.contMDiff hwΩ)
    have h3 := isTestField_comode (κ := κ) (ρ := ρ) (he := he) hg hρ0 hn hn1 h.contMDiff
      h.dotProduct_self hσ.contMDiff hσ.imQ_mul hwΩ
    rcases hm with rfl | rfl
    · exact (IsTestField.smul ⟨h2.1, h2.2.1, subset_univ _⟩ _)
    · exact (IsTestField.smul ⟨h3.1, h3.2.1, subset_univ _⟩ _)
  · rw [dif_pos hχ, ← mul_assoc]
    refine (h1 ρ _ w χ hρ (abs_nonneg _) hw hwΩ (fun t y h2 => ?_) m hm).2
    obtain ⟨-, h3, h4, -⟩ := hwΩ.foot_mem h.isRetraction (p := (t, y)) h2
    have h5 := hK χ hχ t y h3
    rw [h0 _ _ (hwZ _ _ h4 fun h6 => h2 (by rw [spread, h6, smul_zero])) h4, sub_zero] at h5
    exact h5.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))

end SeibergWitten.VortexSurface
