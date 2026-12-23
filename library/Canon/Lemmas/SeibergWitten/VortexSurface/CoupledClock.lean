/-
The sign of the clocks of coupled equations near a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ClockRow
import Canon.Lemmas.SeibergWitten.VortexSurface.CoupledModes

/-!
# Clocks of coupled equations

Near a holomorphic curve with thin vortices the linearised equations of the curve can be coupled to
the formal adjoint of the linearised Seiberg-Witten equations by the modes. The kernel of the first
ones and the cokernel of the second ones are then fixed by the same clock. If the value of the
formal adjoint and a multiple of the field of the clock add up to the mode of a solution on which
the clock is positive, then the multiple is negative.

## Main result

* `SeibergWitten.VortexSurface.IsCurveSetting.exists_clock_neg`
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The sum of the errors in the products with a mode. -/
private theorem le_and_mul_le_neg {s N ρ X₂ X₃ X₄ Z T T' I : ℝ} (hs : 0 < s) (hN : 0 < N)
    (hρ : 0 < ρ) (hX₂ : 0 ≤ X₂) (hX₃ : 0 ≤ X₃)
    (hρX : 2 * (s⁻¹ * X₂ + N * (X₃ + s⁻¹ * X₄)) / (N * s) ≤ ρ) (h2 : |ρ * Z + N * T'| ≤ X₂ / ρ)
    (h3 : |s⁻¹ * T - s⁻¹ * T'| ≤ X₃ / ρ) (h4 : |T - s ^ 2 * I| ≤ X₄ / ρ) (hI : 1 ≤ I) :
    s / 2 ≤ s⁻¹ * T ∧ ρ * (s⁻¹ * Z) ≤ -(N * s / 2) := by
  have hs' := inv_pos.2 hs
  have k1 : s⁻¹ * (X₂ / ρ) + N * (X₃ / ρ + s⁻¹ * (X₄ / ρ)) ≤ N * s / 2 := by
    rw [div_le_iff₀ (by positivity)] at hρX
    have k2 : s⁻¹ * (X₂ / ρ) + N * (X₃ / ρ + s⁻¹ * (X₄ / ρ)) =
        (s⁻¹ * X₂ + N * (X₃ + s⁻¹ * X₄)) / ρ := by ring
    rw [k2, div_le_iff₀ hρ]
    linarith
  have k2 : s - s⁻¹ * (X₄ / ρ) ≤ s⁻¹ * T := by
    have k3 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le h4) hs'.le
    have k4 : s⁻¹ * (T - s ^ 2 * I) = s⁻¹ * T - s * I := by field_simp
    rw [k4] at k3
    linarith [mul_le_mul_of_nonneg_left hI hs.le]
  have k3 : 0 ≤ s⁻¹ * (X₂ / ρ) := by positivity
  have k4 : 0 ≤ N * (X₃ / ρ) := by positivity
  constructor
  · refine le_of_mul_le_mul_left ?_ hN
    linarith [mul_le_mul_of_nonneg_left k2 hN.le]
  · have k5 := mul_le_mul_of_nonneg_left (le_of_abs_le h2) hs'.le
    have k6 := mul_le_mul_of_nonneg_left (le_of_abs_le h3) hN.le
    linarith [mul_le_mul_of_nonneg_left k2 hN.le]

/-- The sum of the errors, if the multiple of the field is not negative. -/
private theorem not_le_of_errors {s r ρ c C δ θ m l I J Z : ℝ} (hs : 0 < s) (hρ : 0 < ρ)
    (hr : 0 ≤ r) (hc : 0 < c) (hθ : 0 ≤ θ) (hθc : θ ≤ c / 4) (hθC : θ * C ≤ c) (hδ : δ ≤ c / 4)
    (hm : c ≤ m) (h1 : I ≤ θ * l) (h2 : l ≤ δ * s + (s * m + r * (C / ρ))) (h3 : |J| ≤ δ * s * m)
    (h4 : I = J + (s * m ^ 2 - r * Z)) (h5 : ρ * Z ≤ -c) : False := by
  have k1 : r * Z ≤ -(r * (c / ρ)) := by
    rw [← mul_neg, ← neg_div]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀' hρ).2 h5) hr
  have k2 : θ * (r * (C / ρ)) ≤ r * (c / ρ) := by
    have k3 : θ * (r * (C / ρ)) = r * (θ * C / ρ) := by ring
    rw [k3]
    gcongr
  have k3 : s * m ^ 2 ≤ s * (θ * (δ + m) + δ * m) := by
    linarith [mul_le_mul_of_nonneg_left h2 hθ, neg_le_of_abs_le h3]
  have k4 := le_of_mul_le_mul_left k3 hs
  have hm0 : 0 < m := hc.trans_le hm
  have k5 : θ * (δ + m) ≤ m / 4 * (m / 4 + m) := by
    refine (mul_le_mul_of_nonneg_left (by linarith : δ + m ≤ m / 4 + m) hθ).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have k6 : δ * m ≤ m / 4 * m := mul_le_mul_of_nonneg_right (by linarith) hm0.le
  linarith [pow_pos hm0 2]

/-- A product with a mode in terms of the errors. -/
private theorem le_mul_of_errors {M δ C C' ρ K E θ v l x I X S : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hρ : 0 < ρ) (hθ : 0 < θ) (hv0 : 0 ≤ v) (hl : 0 ≤ l) (hx : x ≤ C' * δ)
    (hC' : 0 ≤ C') (hG : (M * ((|K| + 1) * E) + |K| * C') * δ ≤ θ / 2)
    (hρC : 2 * |C| * ((|K| + 1) * E) / θ ≤ ρ) (h1 : |I - X| ≤ (M * δ + C / ρ) * (v + l) * S)
    (hS0 : 0 ≤ S) (hS : S ≤ E) (hv : v ≤ K * l) (hX : |X| ≤ v * x) : I ≤ θ * l := by
  have hv' : v ≤ |K| * l := hv.trans (mul_le_mul_of_nonneg_right (le_abs_self K) hl)
  have k1 : (M * δ + C / ρ) * (v + l) * S ≤ (M * δ + |C| / ρ) * ((|K| + 1) * l) * E := by
    refine mul_le_mul (mul_le_mul (by gcongr; exact le_abs_self C) (by linarith)
      (add_nonneg hv0 hl) (by positivity)) hS hS0 (by positivity)
  have k2 : v * x ≤ |K| * l * (C' * δ) := by
    refine (mul_le_mul_of_nonneg_left hx hv0).trans ?_
    gcongr
  have k3 : |C| / ρ * ((|K| + 1) * E) ≤ θ / 2 := by
    rw [div_le_iff₀ hθ] at hρC
    rw [div_mul_eq_mul_div, div_le_iff₀ hρ]
    linarith
  have k4 := mul_le_mul_of_nonneg_right (add_le_add hG k3) hl
  linarith [le_of_abs_le h1, le_of_abs_le hX]

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d κ m₀ : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  {g : ℂ → ℝ} {μ w : ℝ → Y → ℝ} {b : ℝ → ℝ} {η : Y → Fin 3 → ℝ}

/-- Products of the modes with fields that are nearly orthogonal to them. -/
private theorem exists_abs_integral_mode_le (h : IsCurveSetting he u v Ω σ P B d foot R)
    {S : Set (ℝ × Y)} (hS : IsCompact S) {Ω' : Set (ℝ × Y)} (hσ' : IsNormalSection he u v Ω' σ P B)
    (hSΩ : ∀ p ∈ S, σ p.1 p.2 = 0 → p ∈ Ω') {c D : ℝ} (hc : 0 < c) (hD : 0 ≤ D) :
    ∃ C, 0 ≤ C ∧ ∀ (ρ : ℝ) (F : ℝ → Y → SpinorPair) (q : ℝ → Y → ℍ[ℝ]), 1 ≤ ρ →
      IsTestField S F → (∀ t y (w : ℍ[ℝ]), imQ (v t y) * w = w * imQ (direction he u y) →
        |⟪F t y, modeValue κ g ρ ‖σ t y‖ (star (normalVector e σ t y w) * imQ (v t y)) w⟫| ≤
          D * (ρ * Real.exp (-(c * ρ * ‖σ t y‖))) * ‖w‖) →
      IsTestField univ q → IsTestField Ω (spread σ d foot q) →
      |∫ p : ℝ × Y, ⟪F p.1 p.2, mode v e κ g ρ σ (normalField he u v σ d foot q) p.1 p.2⟫
          ∂(volume.prod (frameVolume e))| ≤
        C / ρ * (1 + curveIntegral e σ foot fun t y => ‖q t y‖ ^ 2) := by
  have hn := contMDiff_direction he u h.contMDiff_field h.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (h.field_ne_zero y)
  have := isFiniteMeasure_frameVolume he
  obtain ⟨C₁, hC₁, h1⟩ := hσ'.exists_integral_exp_le_of_isCompact hn hn1 h.contMDiff
    h.dotProduct_self hS hSΩ hc
  obtain ⟨C₂, hC₂, h2⟩ := exists_integral_mul_exp_le hn hn1 h.contMDiff h.exists_norm_pathDerivs_le
    h.dotProduct_self h.isNormalSection h.isRetraction h.exists_norm_le hc
  refine ⟨D * (C₁ + C₂), by positivity, fun ρ F q hρ hF hFw hq hqΩ => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hI := curveIntegral_norm_sq_nonneg hn hn1 h.contMDiff h.exists_norm_pathDerivs_le
    h.dotProduct_self h.isNormalSection h.isRetraction h.exists_norm_le hq hqΩ
  have h3 := h2 ρ q hρ hq hqΩ
  generalize curveIntegral e σ foot (fun t y => ‖q t y‖ ^ 2) = I at *
  have hE : Continuous fun p : ℝ × Y => Real.exp (-(c * ρ * ‖σ p.1 p.2‖)) :=
    (continuous_const.mul h.isNormalSection.contMDiff.continuous.norm).neg.rexp
  have i1 : Integrable (S.indicator fun p : ℝ × Y => Real.exp (-(c * ρ * ‖σ p.1 p.2‖)))
      (volume.prod (frameVolume e)) :=
    (hE.continuousOn.integrableOn_compact hS).integrable_indicator hS.measurableSet
  have i2 : Integrable (fun p : ℝ × Y => ‖spread σ d foot q p.1 p.2‖ ^ 2 *
      Real.exp (-(c * (ρ * ‖σ p.1 p.2‖)))) (volume.prod (frameVolume e)) :=
    (hqΩ.integrable_mul_norm_sq he (Real.continuous_exp.comp
      ((h.isNormalSection.contMDiff.continuous.norm.const_mul ρ).const_mul c).neg)).congr
        (.of_forall fun p => mul_comm _ _)
  have h4 (p : ℝ × Y) :
      |⟪F p.1 p.2, mode v e κ g ρ σ (normalField he u v σ d foot q) p.1 p.2⟫| ≤ D * ρ *
        (S.indicator (fun p : ℝ × Y => Real.exp (-(c * ρ * ‖σ p.1 p.2‖))) p +
          ‖spread σ d foot q p.1 p.2‖ ^ 2 * Real.exp (-(c * (ρ * ‖σ p.1 p.2‖)))) := by
    by_cases hp : p ∈ S
    · rw [indicator_of_mem hp, ← mul_assoc c]
      have h5 := hFw p.1 p.2 _ (imQ_mul_alphaPart (φ := spread σ d foot q p.1 p.2)
        (h.dotProduct_self p.1 p.2) (hn1 p.2))
      have h6 : ‖alphaPart (v p.1 p.2) (direction he u p.2) (spread σ d foot q p.1 p.2)‖ ≤
          ‖spread σ d foot q p.1 p.2‖ :=
        le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq
          (norm_sq_eq (h.dotProduct_self p.1 p.2) (hn1 p.2)).symm) (norm_nonneg _)
      refine h5.trans ?_
      have h7 : ‖alphaPart (v p.1 p.2) (direction he u p.2) (spread σ d foot q p.1 p.2)‖ ≤
          1 + ‖spread σ d foot q p.1 p.2‖ ^ 2 := by
        nlinarith [sq_nonneg (‖spread σ d foot q p.1 p.2‖ - 1)]
      refine (mul_le_mul_of_nonneg_left h7 (by positivity)).trans_eq ?_
      ring
    · rw [hF.apply_eq_zero hp, inner_zero_left, abs_zero, indicator_of_notMem hp]
      positivity
  refine (abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (.of_forall fun _ => abs_nonneg _) ((i1.add i2).const_mul (D * ρ)) (.of_forall h4))).trans ?_
  have h5 := h1 ρ hρ0
  rw [← integral_indicator hS.measurableSet, le_div_iff₀' (by positivity)] at h5
  rw [integral_const_mul, integral_add' i1 i2]
  generalize ∫ p, S.indicator (fun p : ℝ × Y => Real.exp (-(c * ρ * ‖σ p.1 p.2‖))) p
    ∂(volume.prod (frameVolume e)) = I₁ at *
  generalize ∫ p : ℝ × Y, ‖spread σ d foot q p.1 p.2‖ ^ 2 * Real.exp (-(c * (ρ * ‖σ p.1 p.2‖)))
    ∂(volume.prod (frameVolume e)) = I₂ at *
  rw [div_mul_eq_mul_div, le_div_iff₀ hρ0]
  have h6 : D * ρ * (I₁ + I₂) * ρ = D * (ρ ^ 2 * I₁ + ρ ^ 2 * I₂) := by ring
  rw [h6, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hD
  have h7 : 0 ≤ C₁ * I + C₂ := by positivity
  linarith

variable (h : IsCurveSetting he u v Ω σ P B d foot R) (hg : IsProfile κ g) (hκ : 0 < κ)
  (hμ : HasBoundedDerivs e μ) (hm : 0 < m₀) (hμm : ∀ t y, m₀ ≤ μ t y)
  (hμσ : ∃ M, ∀ p ∈ Ω, |μ p.1 p.2 - 1| ≤ M * ‖σ p.1 p.2‖ ^ 2) (hb : ContDiff ℝ ∞ b)
  (hbc : HasCompactSupport b) (hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η)
  (hbη : tsupport (fun p : ℝ × Y => clockField he b η p.1 p.2) ⊆ interior Ω)
  (hσ : IsTransverseSection he u v σ) (hw : HasBoundedDerivs e w)
  (hwΩ : ∀ t y, 0 < w t y → (t, y) ∈ Ω)
  (hwb : ∀ t y, σ t y = 0 → clockNormal he u v σ b η t y ≠ 0 → 5 ≤ w t y)

include h hg hκ hμ hm hμm hμσ hb hbc hη hbη hσ hw hwΩ hwb

/-- The field of a clock has a negative product with the mode of a normal field of the curve on
which the clock is positive, up to a value of the adjoint equation. -/
private theorem exists_correction (D : ℝ) : ∃ c C ρ₀ : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ ρ, ρ₀ ≤ ρ →
    ∃ U : ℝ → Y → SpinorPair, IsTestField univ U ∧ ∀ A φ : ℝ → Y → ℍ[ℝ],
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      (∀ p ∈ Ω, ‖A p.1 p.2 - (vortexForm he u v g ρ P σ p.1 p.2 + strengthForm e v μ p.1 p.2)‖ ≤ 1 ∧
        ‖φ p.1 p.2 - √(μ p.1 p.2) • vortexSpinor κ g ρ σ B p.1 p.2‖ ≤ 1) →
      let W t y := clockField he b η t y - pathHessian he u (-1) A φ U t y
      IsTestField univ W ∧ pathMean e W ≤ C / ρ ∧ ∀ q : ℝ → Y → ℍ[ℝ], IsTestField univ q →
        (∀ t y, imQ (v t y) * q t y = q t y * imQ (direction he u y)) →
        (∀ t y, σ t y = 0 → q t y ≠ 0 → 5 ≤ w t y) →
        1 ≤ curveIntegral e σ foot (fun t y => ⟪clockNormal he u v σ b η t y, q t y⟫) →
        curveIntegral e σ foot (fun t y => ‖q t y‖ ^ 2) ≤ D →
          c ≤ pathMean e (unitMode he u v κ g σ d foot q ρ) ∧
          pathMean e (unitMode he u v κ g σ d foot q ρ) ≤ C ∧
          ρ * ∫ p : ℝ × Y, ⟪W p.1 p.2, unitMode he u v κ g σ d foot q ρ p.1 p.2⟫
            ∂(volume.prod (frameVolume e)) ≤ -c := by
  have hn := contMDiff_direction he u h.contMDiff_field h.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (h.field_ne_zero y)
  have hS := isTestField_clockField (he := he) hb hbc hη
  have hq : IsTestField univ (clockNormal he u v σ b η) :=
    isTestField_clockNormal hσ.contMDiff hn h.contMDiff hb hbc hη
  have hqΩ : IsTestField Ω (clockNormal he u v σ b η) :=
    IsTestField.of_eq_zero ⟨hS.1, hS.2.1, hbη.trans interior_subset⟩ hq.1 clockNormal_eq_zero
  have hqv : ∀ t y, imQ (v t y) * clockNormal he u v σ b η t y =
      clockNormal he u v σ b η t y * imQ (direction he u y) :=
    imQ_mul_clockNormal hn1 h.dotProduct_self
  have h' : IsCurveSetting he u v (curveRegion σ d foot {p | 1 ≤ w p.1 p.2}) σ P B d foot R :=
    { h with isNormalSection := h.isNormalSection_curveRegion hσ hw hwΩ }
  have hsp {q : ℝ → Y → ℍ[ℝ]} (hq : IsTestField univ q)
      (hqw : ∀ t y, σ t y = 0 → q t y ≠ 0 → 5 ≤ w t y) :
      IsTestField (curveRegion σ d foot {p | 1 ≤ w p.1 p.2}) (spread σ d foot q) :=
    isTestField_spread_of_mem hn hn1 h.contMDiff h.dotProduct_self h.isNormalSection h.isRetraction
      h.exists_norm_le (isClosed_le continuous_const hw.contMDiff.continuous)
      (fun p hp => hwΩ _ _ (zero_lt_one.trans_le hp)) hq
      fun t y h0 h1 => (by norm_num : (1 : ℝ) ≤ 5).trans (hqw t y h0 h1)
  have hqw := hsp hq hwb
  obtain ⟨C₁, c₁, hC₁, hc₁, h1⟩ := h.exists_clockField_add hg hκ hμ hm hμm hμσ hb hbc hη hbη hσ
  obtain ⟨C₂, hC₂, h2⟩ := exists_abs_integral_mode_le (g := g) (κ := κ) h' hS.2.1
    h.isNormalSection (fun p hp _ => interior_subset (hbη hp)) hc₁ hC₁
  obtain ⟨C₃, h3⟩ := h.exists_abs_integral_mode_sub_le hσ hg hκ hqΩ hqv
  obtain ⟨C₄, hC₄, h4⟩ := exists_abs_integral_mode_mode_sub_le hn hn1 h.contMDiff
    h.exists_norm_pathDerivs_le h.dotProduct_self h'.isNormalSection h.isRetraction h.exists_norm_le
    hg hκ
  obtain ⟨C₅, hC₅, h5⟩ := h'.exists_pathMean_unitMode_le hg hκ
  generalize clockNormal he u v σ b η = q₀ at *
  have hc₀ := integral_norm_modeValue_sq_pos hg hκ (a := 1) (b := 1) (.inl one_ne_zero)
  obtain ⟨s, hs, hs1, hs2⟩ : ∃ s : ℝ, 0 < s ∧ √(∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2) = s ∧
      ∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2 = s ^ 2 :=
    ⟨_, Real.sqrt_pos.2 hc₀, rfl, (Real.sq_sqrt hc₀.le).symm⟩
  obtain ⟨N, hN, hN1⟩ : ∃ N, 0 < N ∧ 2 * √(2 / κ) = N := ⟨_, by positivity, rfl⟩
  rw [hN1] at h1
  rw [hs2] at h4
  obtain ⟨Q₀, hQ₀, hQ₀1⟩ : ∃ Q₀, 0 ≤ Q₀ ∧ √(curveIntegral e σ foot fun t y => ‖q₀ t y‖ ^ 2) = Q₀ :=
    ⟨_, Real.sqrt_nonneg _, rfl⟩
  obtain ⟨M, hM, hM1⟩ : ∃ M, 0 ≤ M ∧ C₅ * √|D| = M := ⟨_, by positivity, rfl⟩
  refine ⟨min (N * s / 2) (1 / (2 * (C₅ * Q₀ + 1))), max C₁ M, max 1 (2 * (s⁻¹ * (C₂ * (1 + |D|)) +
    N * (|C₃| * M + s⁻¹ * (C₄ * (Q₀ * √|D|)))) / (N * s)),
    by positivity, hM.trans (le_max_right _ _), fun ρ hρ => ?_⟩
  obtain ⟨hρ1, hρG⟩ := max_le_iff.1 hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  obtain ⟨U, hU, -, hW⟩ := h1 ρ hρ1
  refine ⟨U, hU, fun A φ hA hφ hAφ => ?_⟩
  obtain ⟨hWt, hWm, hFt, hF⟩ := hW A φ hA hφ hAφ
  intro W
  change IsTestField _ W at hWt
  refine ⟨⟨hWt.1, hWt.2.1, subset_univ _⟩, hWm.trans (div_le_div_of_nonneg_right (le_max_left _ _)
    hρ0.le), fun q hq' hqv' hqw' hq1 hqD => ?_⟩
  have hqs := hsp hq' hqw'
  have hn' (q : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) : unitMode he u v κ g σ d foot q ρ t y =
      s⁻¹ • mode v e κ g ρ σ (normalField he u v σ d foot q) t y := by rw [unitMode, hs1]
  have hmt {q : ℝ → Y → ℍ[ℝ]}
      (hq : IsTestField (curveRegion σ d foot {p | 1 ≤ w p.1 p.2}) (spread σ d foot q)) :=
    isTestField_mode (κ := κ) hg hρ0 hn hn1 h.contMDiff h.dotProduct_self hσ.contMDiff hσ.imQ_mul
      (isTestField_normalField (he := he) (u := u) hn h.contMDiff hq)
  have hI := curveIntegral_norm_sq_nonneg hn hn1 h.contMDiff h.exists_norm_pathDerivs_le
    h.dotProduct_self h'.isNormalSection h.isRetraction h.exists_norm_le hq' hqs
  have hnt : IsTestField univ (unitMode he u v κ g σ d foot q ρ) := by
    have e1 := (hmt hqs).smul s⁻¹
    simp only [← hn'] at e1
    exact ⟨e1.1, e1.2.1, subset_univ _⟩
  have e2 := h2 ρ _ q hρ1 hFt (fun t y => (hF t y).2) hq' hqs
  have e3 := h3 ρ _ hρ1 hnt
  have e4 := h4 ρ q₀ q hρ1 hq hqw hqv hq' hqs hqv'
  have e5 := (h5 ρ 0 q 0 hρ1 le_rfl hq' hqs (by simp) _ (.inl rfl)).1
  have e6 := (h5 ρ 0 q₀ 0 hρ1 le_rfl hq hqw (by simp) _ (.inl rfl)).1
  have e7 := le_of_abs_le ((hmt hqw).isCompactPath.abs_integral_inner_le he hnt.isCompactPath)
  have e8 : pathMean e (mode v e κ g ρ σ (normalField he u v σ d foot q₀)) =
      s * pathMean e (unitMode he u v κ g σ d foot q₀ ρ) := by
    rw [show unitMode he u v κ g σ d foot q₀ ρ = _ from funext₂ (hn' q₀), pathMean_const_smul,
      abs_of_pos (inv_pos.2 hs), mul_inv_cancel_left₀ hs.ne']
  rw [e8] at e7
  have i1 := (hWt.smul ρ).isCompactPath.integrable_inner he (hmt hqs).isCompactPath
  have i2 := ((isTestField_mode (κ := κ) hg hρ0 hn hn1 h.contMDiff h.dotProduct_self hσ.contMDiff
    hσ.imQ_mul hq).smul N).isCompactPath.integrable_inner he (hmt hqs).isCompactPath
  simp only [inner_add_left] at e2
  rw [integral_add i1 i2] at e2
  have hm0 := pathMean_nonneg (e := e) (unitMode he u v κ g σ d foot q ρ)
  generalize pathMean e (unitMode he u v κ g σ d foot q ρ) = m at *
  generalize pathMean e (unitMode he u v κ g σ d foot q₀ ρ) = m' at *
  simp only [hn', real_inner_smul_left, real_inner_smul_right, integral_const_mul] at e2 e3 e7 ⊢
  generalize ∫ p : ℝ × Y, ⟪W p.1 p.2, mode v e κ g ρ σ (normalField he u v σ d foot q) p.1 p.2⟫
    ∂(volume.prod (frameVolume e)) = Z at *
  generalize ∫ p : ℝ × Y, ⟪mode v e κ g ρ σ q₀ p.1 p.2,
    mode v e κ g ρ σ (normalField he u v σ d foot q) p.1 p.2⟫
      ∂(volume.prod (frameVolume e)) = T' at *
  generalize ∫ p : ℝ × Y, ⟪mode v e κ g ρ σ (normalField he u v σ d foot q₀) p.1 p.2,
    mode v e κ g ρ σ (normalField he u v σ d foot q) p.1 p.2⟫
      ∂(volume.prod (frameVolume e)) = T at *
  generalize curveIntegral e σ foot (fun t y => ⟪q₀ t y, q t y⟫) = I₀ at *
  rw [hQ₀1] at e4 e6
  generalize curveIntegral e σ foot (fun t y => ‖q t y‖ ^ 2) = I at *
  have hID := Real.sqrt_le_sqrt (hqD.trans (le_abs_self D))
  have hmM : m ≤ M := e5.trans (hM1 ▸ mul_le_mul_of_nonneg_left hID hC₅)
  have k2 : |ρ * Z + N * T'| ≤ C₂ * (1 + |D|) / ρ := by
    rw [mul_div_right_comm]
    exact e2.trans (by gcongr; exact hqD.trans (le_abs_self D))
  have k3 : |s⁻¹ * T - s⁻¹ * T'| ≤ |C₃| * M / ρ := by
    rw [mul_div_right_comm]
    exact e3.trans (by gcongr; exact le_abs_self C₃)
  have k4 : |T - s ^ 2 * I₀| ≤ C₄ * (Q₀ * √|D|) / ρ := by
    rw [mul_div_right_comm]
    exact e4.trans (by gcongr)
  obtain ⟨k5, k6⟩ := le_and_mul_le_neg hs hN hρ0 (by positivity) (by positivity) hρG k2 k3 k4 hq1
  refine ⟨(min_le_right _ _).trans ?_, hmM.trans (le_max_right _ _),
    k6.trans (neg_le_neg (min_le_left _ _))⟩
  rw [div_le_iff₀ (by positivity)]
  have k7 := mul_le_mul_of_nonneg_right e6 hm0
  have k8 : s * (1 / 2) ≤ s * (C₅ * Q₀ * m) := by
    linarith [mul_le_mul_of_nonneg_left k7 hs.le]
  linarith [le_of_mul_le_mul_left k8 hs]

/-- **The sign of the clock of coupled equations**: if the value of the formal adjoint of the
linearised equations and a multiple of the field of a clock add up to a positive multiple of the
mode of a solution of the linearised equation of the curve, on which the clock is positive, then the
multiple of the field is negative. It is enough that this holds up to small errors. -/
theorem IsCurveSetting.exists_clock_neg (K D : ℝ) : ∃ δ > 0, ∃ ρ₀ : ℝ,
    ∀ (ρ s r : ℝ) (A φ q x : ℝ → Y → ℍ[ℝ]) (U : ℝ → Y → SpinorPair), ρ₀ ≤ ρ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      (∀ p ∈ Ω, ‖A p.1 p.2 - (vortexForm he u v g ρ P σ p.1 p.2 + strengthForm e v μ p.1 p.2)‖ ≤ δ ∧
        ‖φ p.1 p.2 - √(μ p.1 p.2) • vortexSpinor κ g ρ σ B p.1 p.2‖ ≤ δ) →
      (∀ V, IsTestField univ V → pathMean e V ≤ K * pathMean e (pathHessian he u (-1) A φ V)) →
      IsTestField univ q → (∀ t y, imQ (v t y) * q t y = q t y * imQ (direction he u y)) →
      (∀ t y, σ t y = 0 → q t y ≠ 0 → 5 ≤ w t y) → IsTestField univ x →
      (∀ t y, σ t y = 0 → x t y = curveOperator he u P B σ (normalField he u v σ d foot q) t y) →
      1 ≤ curveIntegral e σ foot (fun t y => ⟪clockNormal he u v σ b η t y, q t y⟫) →
      curveIntegral e σ foot (fun t y => ‖q t y‖ ^ 2) ≤ D →
      curveIntegral e σ foot (fun t y => ‖x t y‖ ^ 2) ≤ δ ^ 2 → IsTestField univ U → 0 < s →
      pathMean e (fun t y => pathHessian he u (-1) A φ U t y + r • clockField he b η t y -
        s • unitMode he u v κ g σ d foot q ρ t y) ≤ δ * s → r < 0 := by
  have hn := contMDiff_direction he u h.contMDiff_field h.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (h.field_ne_zero y)
  have h' : IsCurveSetting he u v (curveRegion σ d foot {p | 1 ≤ w p.1 p.2}) σ P B d foot R :=
    { h with isNormalSection := h.isNormalSection_curveRegion hσ hw hwΩ }
  obtain ⟨c, C, ρ₁, hc, hC, h1⟩ :=
    exists_correction h hg hκ hμ hm hμm hμσ hb hbc hη hbη hσ hw hwΩ hwb D
  obtain ⟨M, hM, h2⟩ :=
    h.exists_abs_integral_unitMode_sub_le hσ hg hκ hμ hm hμm hμσ hw hwΩ
  obtain ⟨C₁, hC₁, h3⟩ := h'.exists_pathMean_unitMode_le hg hκ
  obtain ⟨θ, hθ, hθc, hθC⟩ : ∃ θ > 0, θ ≤ c / 4 ∧ θ * C ≤ c := by
    refine ⟨min (c / 4) (c / (C + 1)), by positivity, min_le_left _ _, ?_⟩
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hC).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨E, hE, hE1⟩ : ∃ E, 0 ≤ E ∧ √(|D| + 1) = E := ⟨_, Real.sqrt_nonneg _, rfl⟩
  obtain ⟨G, hG, hG1⟩ : ∃ G, 0 ≤ G ∧ M * ((|K| + 1) * E) + |K| * C₁ = G := ⟨_, by positivity, rfl⟩
  obtain ⟨δ, hδ, hδ1, hδM, hδG, hδc⟩ : ∃ δ > 0, δ ≤ 1 ∧ M * δ ≤ 1 ∧ G * δ ≤ θ / 2 ∧ δ ≤ c / 4 := by
    refine ⟨min (min 1 (1 / M)) (min (θ / 2 / (G + 1)) (c / 4)), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), ?_, ?_,
      (min_le_right _ _).trans (min_le_right _ _)⟩
    · refine (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_right _ _)) hM.le).trans_eq
        (mul_one_div_cancel hM.ne')
    · refine (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hG).trans ?_
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      linarith
  obtain ⟨C₂, ρ₂, h4⟩ := h2 δ hδ hδM
  refine ⟨δ, hδ, max 1 (max ρ₁ (max ρ₂ (2 * |C₂| * ((|K| + 1) * E) / θ))),
    fun ρ s r A φ q x U hρ hA hφ hAφ hK hq hqv hqw hx hxq hq1 hqD hxδ hU hs hr => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨r1, r2, r3, r4⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le r1
  obtain ⟨U', hU', hW⟩ := h1 ρ r2
  obtain ⟨hWt, hWm, hW'⟩ := hW A φ hA hφ fun p hp => (hAφ p hp).imp (·.trans hδ1) (·.trans hδ1)
  obtain ⟨k1, k2, k3⟩ := hW' q hq hqv hqw hq1 hqD
  have hqs : IsTestField (curveRegion σ d foot {p | 1 ≤ w p.1 p.2}) (spread σ d foot q) :=
    isTestField_spread_of_mem hn hn1 h.contMDiff h.dotProduct_self h.isNormalSection h.isRetraction
      h.exists_norm_le (isClosed_le continuous_const hw.contMDiff.continuous)
      (fun p hp => hwΩ _ _ (zero_lt_one.trans_le hp)) hq
      fun t y h0 h1 => (by norm_num : (1 : ℝ) ≤ 5).trans (hqw t y h0 h1)
  have hxs : IsTestField (curveRegion σ d foot {p | 1 ≤ w p.1 p.2}) (spread σ d foot x) :=
    isTestField_spread_of_tsupport hn hn1 h.contMDiff h.dotProduct_self h'.isNormalSection
      h.isRetraction (fun p q hp _ hpq h5 _ => hpq ▸ h5 hp) h.exists_norm_le
      (isTestField_normalField (he := he) (u := u) hn h.contMDiff hqs) hx.1 fun p h0 hp => by
        rw [hxq p.1 p.2 h0, curveOperator_congr (η' := fun _ _ => 0)
          (notMem_tsupport_iff_eventuallyEq.1 hp), curveOperator_zero]
  have hV : IsTestField univ fun t y => U t y + r • U' t y := by
    have e1 := hU.sub (hU'.smul (-r))
    simpa only [neg_smul, sub_neg_eq_add] using e1
  have e1 := h4 ρ A φ q x _ r3 hA hφ hAφ hV hq hqv hqw hx hxq
  have e2 := (h3 ρ 0 x 0 r1 le_rfl hx hxs (by simp) _ (.inr rfl)).1
  have e3 := hK _ hV
  by_contra! hr0
  have e4 (t : ℝ) (y : Y) : pathHessian he u (-1) A φ (fun t y => U t y + r • U' t y) t y =
      pathHessian he u (-1) A φ U t y + r • pathHessian he u (-1) A φ U' t y := by
    have k4 : pathGradient e (fun _ _ => r) t y = 0 := by
      simp [pathGradient, pathDeriv, frameDeriv_fun_const]
    rw [pathHessian_add (hU.1.mdifferentiableAt (by simp))
      ((hU'.smul r).1.mdifferentiableAt (by simp)), pathHessian_smul (f := fun _ _ => r)
        mdifferentiableAt_const (hU'.1.mdifferentiableAt (by simp)), k4, ← symbolBilin_apply,
      map_zero, zero_apply, add_zero]
  have hnt : IsTestField univ (unitMode he u v κ g σ d foot q ρ) := by
    have k4 := (isTestField_mode (κ := κ) hg hρ0 hn hn1 h.contMDiff h.dotProduct_self hσ.contMDiff
      hσ.imQ_mul (isTestField_normalField (he := he) (u := u) hn h.contMDiff hqs)).smul
        (√(∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2))⁻¹
    exact ⟨k4.1, k4.2.1, subset_univ _⟩
  have hLt {V : ℝ → Y → SpinorPair} (hV : IsTestField univ V) :
      IsTestField univ (pathHessian he u (-1) A φ V) :=
    hV.pathHessian (he := he) h.contMDiff_field h.field_ne_zero hA hφ (-1)
  have hFt : IsTestField univ fun t y => pathHessian he u (-1) A φ U t y +
      r • clockField he b η t y - s • unitMode he u v κ g σ d foot q ρ t y := by
    have k4 := ((hLt hU).sub ((isTestField_clockField (he := he) hb hbc hη).smul (-r))).sub
      (hnt.smul s)
    simpa only [neg_smul, sub_neg_eq_add] using k4
  have hGt := (hnt.smul s).sub (hWt.smul r)
  have e5 (t : ℝ) (y : Y) : pathHessian he u (-1) A φ (fun t y => U t y + r • U' t y) t y =
      pathHessian he u (-1) A φ U t y + r • clockField he b η t y -
        s • unitMode he u v κ g σ d foot q ρ t y + (s • unitMode he u v κ g σ d foot q ρ t y -
          r • (clockField he b η t y - pathHessian he u (-1) A φ U' t y)) := by
    rw [e4, smul_sub]
    abel
  have e6 := hFt.pathMean_le_add he hGt zero_le_one zero_le_one
    (F := pathHessian he u (-1) A φ fun t y => U t y + r • U' t y) fun t y => by
      rw [one_mul, one_mul, e5]
      exact norm_add_le _ _
  have e7 := hnt.pathMean_le_add he hWt hs.le hr0 (F := fun t y =>
    s • unitMode he u v κ g σ d foot q ρ t y -
      r • (clockField he b η t y - pathHessian he u (-1) A φ U' t y)) fun t y => by
        refine (norm_sub_le _ _).trans_eq ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.le, Real.norm_of_nonneg hr0]
  have hnc := hnt.isCompactPath
  have e8 : ∫ p : ℝ × Y, ⟪pathHessian he u (-1) A φ (fun t y => U t y + r • U' t y) p.1 p.2,
        unitMode he u v κ g σ d foot q ρ p.1 p.2⟫ ∂(volume.prod (frameVolume e)) =
      (∫ p : ℝ × Y, ⟪pathHessian he u (-1) A φ U p.1 p.2 + r • clockField he b η p.1 p.2 -
        s • unitMode he u v κ g σ d foot q ρ p.1 p.2, unitMode he u v κ g σ d foot q ρ p.1 p.2⟫
          ∂(volume.prod (frameVolume e))) +
      (s * pathMean e (unitMode he u v κ g σ d foot q ρ) ^ 2 - r *
        ∫ p : ℝ × Y, ⟪clockField he b η p.1 p.2 - pathHessian he u (-1) A φ U' p.1 p.2,
          unitMode he u v κ g σ d foot q ρ p.1 p.2⟫ ∂(volume.prod (frameVolume e))) := by
    have i1 := hFt.isCompactPath.integrable_inner he hnc
    have i2 := hGt.isCompactPath.integrable_inner he hnc
    have i3 := (hnc.integrable_inner he hnc).const_mul s
    have i4 := (hWt.isCompactPath.integrable_inner he hnc).const_mul r
    simp only [e5, inner_add_left (_ - _)]
    rw [integral_add i1 i2, pathMean_sq, ← integral_const_mul, ← integral_const_mul]
    simp only [inner_sub_left (_ • unitMode he u v κ g σ d foot q ρ _ _), real_inner_smul_left,
      ← real_inner_self_eq_norm_sq]
    rw [integral_sub i3 i4]
  have hxt := ((isTestField_comode (κ := κ) (he := he) hg hρ0 hn hn1 h.contMDiff h.dotProduct_self
    hσ.contMDiff hσ.imQ_mul hxs).smul (√(∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2))⁻¹).isCompactPath
  have hadd := curveIntegral_add hn hn1 h.contMDiff h.exists_norm_pathDerivs_le h.dotProduct_self
    h'.isNormalSection h.isRetraction h.exists_norm_le
    (isCurveFunction_norm_sq h.isRetraction hq hqs) (isCurveFunction_norm_sq h.isRetraction hx hxs)
    1 1 (h := fun t y => ‖q t y‖ ^ 2 + ‖x t y‖ ^ 2) fun t y _ => by rw [one_mul, one_mul]
  rw [one_mul, one_mul] at hadd
  rw [hadd] at e1
  refine not_le_of_errors hs hρ0 hr0 hc hθ.le hθc hθC hδc k1 ?_ (e6.trans ?_)
    ((hFt.isCompactPath.abs_integral_inner_le he hnc).trans
      (mul_le_mul_of_nonneg_right hr (pathMean_nonneg _))) e8 k3
  · refine le_mul_of_errors hM.le hδ.le hρ0 hθ (pathMean_nonneg _) (pathMean_nonneg _)
      (e2.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2 ⟨hδ.le, hxδ⟩) hC₁)) hC₁ (hG1 ▸ hδG)
        r4 e1 (Real.sqrt_nonneg _) ?_ e3 (hV.isCompactPath.abs_integral_inner_le he hxt)
    rw [← hE1]
    exact Real.sqrt_le_sqrt (add_le_add (hqD.trans (le_abs_self D))
      (hxδ.trans (pow_le_one₀ hδ.le hδ1)))
  · rw [one_mul, one_mul]
    exact add_le_add hr (e7.trans (by gcongr))

end SeibergWitten.VortexSurface
