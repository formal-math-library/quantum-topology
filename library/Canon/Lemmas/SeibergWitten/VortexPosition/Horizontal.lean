/-
The curvature of sections near the pullback of a vortex in horizontal directions.
-/
import Canon.Lemmas.Analysis.PlaneCutoff
import Canon.Lemmas.EmbeddedContact.ManyValued.OffGraph
import Canon.Lemmas.SeibergWitten.VortexPosition.Curvature

/-!
# The curvature in horizontal directions

Consider sections on larger and larger balls of `ℂ × ℂ` that obey the vortex equations up to errors
that tend to zero, and have length one away from `ℂ × {0}`. Then the components of the curvature
with a horizontal vector tend to zero in the mean. For the proof multiply the curvature, a closed
two-form that is nearly positive, with cut-off functions in both factors. In the horizontal factor
there are cut-off functions with small derivatives in square mean.

## Main results

* `SeibergWitten.VortexPosition.integral_mul_horizontal_le`: the estimate with cut-off functions.
* `SeibergWitten.VortexPosition.tendsto_integral_abs_curvature`: the limit.
-/

open Complex EmbeddedContact Filter MeasureTheory Metric Set
open scoped ContDiff Topology

noncomputable section

namespace SeibergWitten.VortexPosition

/-- A mixed component against the derivative of a cut-off function. -/
theorem mul_abs_add_abs_le {c d s r H W e m m' : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hs : 0 ≤ s)
    (hr : 0 ≤ r) (hH : 0 ≤ H) (hW : 0 ≤ W) (he : 0 ≤ e)
    (h : ∀ l > 0, |m| ≤ l * H + l⁻¹ * W + e ∧ |m'| ≤ l * H + l⁻¹ * W + e) :
    2 * r * c * d * s * (|m| + |m'|) ≤
      c ^ 2 * s * H / 2 + 32 * r ^ 2 * d ^ 2 * s * W + 4 * r * c * d * s * e := by
  rcases eq_or_ne (r * c * d) 0 with h0 | h0
  · rw [show 2 * r * c * d * s * (|m| + |m'|) = r * c * d * (2 * s * (|m| + |m'|)) by ring, h0,
      zero_mul]
    positivity
  · have hr' : 0 < r := hr.lt_of_ne' fun h => h0 (by simp [h])
    have hc' : 0 < c := hc.lt_of_ne' fun h => h0 (by simp [h])
    have hd' : 0 < d := hd.lt_of_ne' fun h => h0 (by simp [h])
    obtain ⟨h1, h2⟩ := h (c / (8 * r * d)) (by positivity)
    calc _ ≤ 2 * r * c * d * s * ((c / (8 * r * d) * H + (c / (8 * r * d))⁻¹ * W + e) +
          (c / (8 * r * d) * H + (c / (8 * r * d))⁻¹ * W + e)) := by gcongr
      _ = _ := by
        field_simp
        ring

variable {τ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {V : Set (ℂ × ℂ)}

/-- **The horizontal part** of a nearly positive closed two-form, by the vertical part. -/
theorem integral_mul_horizontal_le {e : ℝ} (he : 0 ≤ e) (hV : IsOpen V) (hτ : ContDiffOn ℝ ∞ τ V)
    (hd : ∀ x ∈ V, extDeriv τ x = 0) (hp : ∀ x ∈ V, IsNearlyPositive (τ x) e) {F : ℂ → ℝ}
    (hF : Continuous F) (hF0 : ∀ z, 0 ≤ F z) (hτF : ∀ x ∈ V,
      |τ x ![(1, 0), (I, 0)]| ≤ F x.2 ∧ τ x ![(0, 1), (0, I)] + e ≤ F x.2) {χ ψ : ℂ → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hψ : ContDiff ℝ 1 ψ) (hχc : HasCompactSupport χ)
    (hψc : HasCompactSupport ψ) (hχ0 : ∀ z, 0 ≤ χ z) (hψ0 : ∀ z, 0 ≤ ψ z)
    (hs : tsupport χ ×ˢ tsupport ψ ⊆ V) (s : Set (ℂ × ℂ)) :
    ∫ x in s, χ x.1 ^ 2 * ψ x.2 * (τ x ![(1, 0), (I, 0)] + e) ≤ ∫ x : ℂ × ℂ,
      (64 * ‖fderiv ℝ χ x.1‖ ^ 2 * (‖x.2‖ ^ 2 * ψ x.2 * F x.2) +
        2 * χ x.1 ^ 2 * (‖x.2‖ * ‖fderiv ℝ ψ x.2‖ * F x.2) +
        e * (8 * (χ x.1 * ‖fderiv ℝ χ x.1‖) * (‖x.2‖ * ψ x.2) + 2 * χ x.1 ^ 2 * ψ x.2)) := by
  set g : ℂ × ℂ → ℝ := fun x => x.2.re * (χ x.1 ^ 2 * ψ x.2) with hg
  have hu (x : ℂ × ℂ) (hx : x ∉ tsupport χ ×ˢ tsupport ψ) : χ x.1 ^ 2 * ψ x.2 = 0 := by
    by_cases h1 : x.1 ∈ tsupport χ
    · rw [image_eq_zero_of_notMem_tsupport fun h => hx ⟨h1, h⟩, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport h1, zero_pow two_ne_zero, zero_mul]
  have hsub {f : ℂ × ℂ → ℝ} (hf : ∀ x ∉ tsupport χ ×ˢ tsupport ψ, f x = 0) :
      tsupport f ⊆ tsupport χ ×ˢ tsupport ψ :=
    closure_minimal (fun x hx => by_contra fun h => hx (hf x h))
      ((isClosed_tsupport χ).prod (isClosed_tsupport ψ))
  have hK := hχc.isCompact.prod hψc.isCompact
  have hgs : tsupport g ⊆ tsupport χ ×ˢ tsupport ψ :=
    hsub fun x hx => by simp only [hg, hu x hx, mul_zero]
  have hgc : HasCompactSupport g := hK.of_isClosed_subset (isClosed_tsupport g) hgs
  have hg' (x : ℂ × ℂ) : HasFDerivAt g (x.2.re • (χ x.1 ^ 2 • (fderiv ℝ ψ x.2 ∘L .snd ℝ ℂ ℂ) +
      ψ x.2 • (2 * χ x.1) • (fderiv ℝ χ x.1 ∘L .fst ℝ ℂ ℂ)) +
      (χ x.1 ^ 2 * ψ x.2) • (reCLM ∘L .snd ℝ ℂ ℂ)) x := by
    have h1 := ((hχ.differentiable one_ne_zero x.1).hasFDerivAt.comp x hasFDerivAt_fst).pow 2
    have h2 := (hψ.differentiable one_ne_zero x.2).hasFDerivAt.comp x hasFDerivAt_snd
    have h3 : HasFDerivAt (fun x : ℂ × ℂ => x.2.re) (reCLM ∘L .snd ℝ ℂ ℂ) x :=
      (reCLM ∘L ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt
    refine (h3.mul (h1.mul h2)).congr_fderiv ?_
    ext <;> simp
  have hg1 : ContDiff ℝ 1 g :=
    (reCLM.contDiff.comp contDiff_snd).mul (((hχ.comp contDiff_fst).pow 2).mul
      (hψ.comp contDiff_snd))
  have h0 := integral_fderiv_mul_horizontal hV hτ hd hg1 hgc (hgs.trans hs) 1
  have hi (v a b : ℂ × ℂ) : Integrable fun x => fderiv ℝ g x v * τ x ![a, b] :=
    integrable_mul_of_hasCompactSupport hV ((hg1.continuous_fderiv one_ne_zero).clm_apply
      continuous_const) (hgc.fderiv_apply ℝ v)
      ((tsupport_fderiv_apply_subset ℝ v).trans (hgs.trans hs))
      ((ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![a, b]).continuous.comp_continuousOn
        hτ.continuousOn)
  set G : ℂ × ℂ → ℝ := fun x => 64 * ‖fderiv ℝ χ x.1‖ ^ 2 * (‖x.2‖ ^ 2 * ψ x.2 * F x.2) +
    2 * χ x.1 ^ 2 * (‖x.2‖ * ‖fderiv ℝ ψ x.2‖ * F x.2) +
    e * (8 * (χ x.1 * ‖fderiv ℝ χ x.1‖) * (‖x.2‖ * ψ x.2) + 2 * χ x.1 ^ 2 * ψ x.2) with hG
  have hG0 (x : ℂ × ℂ) : 0 ≤ G x := by
    have h1 := hF0 x.2
    have h2 := hχ0 x.1
    have h3 := hψ0 x.2
    positivity
  have hGi : Integrable G := by
    have h1 := hχ.continuous
    have h2 := hψ.continuous
    have h3 := hχ.continuous_fderiv one_ne_zero
    have h4 := hψ.continuous_fderiv one_ne_zero
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.intro (hχc.isCompact.prod hψc.isCompact) fun x hx => ?_)
    by_cases h5 : x.1 ∈ tsupport χ
    · have h6 : x.2 ∉ tsupport ψ := fun h => hx ⟨h5, h⟩
      simp [hG, image_eq_zero_of_notMem_tsupport h6, fderiv_of_notMem_tsupport ℝ h6]
    · simp [hG, image_eq_zero_of_notMem_tsupport h5, fderiv_of_notMem_tsupport ℝ h5]
  have hS := (((hi (0, 1) (1, 0) (I, 0)).sub ((hi (I, 0) (1, 0) (0, 1)).sub
    (hi (1, 0) (I, 0) (0, 1)))).const_mul 2).add hGi
  have hL0 (x : ℂ × ℂ) : 0 ≤ χ x.1 ^ 2 * ψ x.2 * (τ x ![(1, 0), (I, 0)] + e) := by
    by_cases hx : x ∈ V
    · exact mul_nonneg (mul_nonneg (sq_nonneg _) (hψ0 _)) (hp x hx).horizontal_nonneg
    · rw [hu x fun h => hx (hs h), zero_mul]
  have hL : Integrable fun x : ℂ × ℂ => χ x.1 ^ 2 * ψ x.2 * (τ x ![(1, 0), (I, 0)] + e) :=
    integrable_mul_of_hasCompactSupport hV (((hχ.continuous.comp continuous_fst).pow 2).mul
      (hψ.continuous.comp continuous_snd)) (hK.of_isClosed_subset (isClosed_tsupport _) (hsub hu))
      ((hsub hu).trans hs) (((ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ
        ![(1, 0), (I, 0)]).continuous.comp_continuousOn hτ.continuousOn).add continuousOn_const)
  refine (setIntegral_le_integral hL (.of_forall hL0)).trans
    ((integral_mono hL hS fun x => ?_).trans_eq ?_)
  · change χ x.1 ^ 2 * ψ x.2 * (τ x ![(1, 0), (I, 0)] + e) ≤
      2 * (fderiv ℝ g x (0, 1) * τ x ![(1, 0), (I, 0)] - (fderiv ℝ g x (I, 0) *
        τ x ![(1, 0), (0, 1)] - fderiv ℝ g x (1, 0) * τ x ![(I, 0), (0, 1)])) + G x
    by_cases hx : x ∈ V
    · have h1 := hχ0 x.1
      have h2 := hψ0 x.2
      have h3 (L : ℂ →L[ℝ] ℝ) {a : ℂ} (ha : ‖a‖ = 1) : |x.2.re * L a| ≤ ‖x.2‖ * ‖L‖ := by
        rw [abs_mul]
        have := L.le_opNorm a
        rw [ha, mul_one] at this
        exact mul_le_mul (abs_re_le_norm _) this (abs_nonneg _) (norm_nonneg _)
      have h4 : |x.2.re * fderiv ℝ ψ x.2 1 * τ x ![(1, 0), (I, 0)]| ≤
          ‖x.2‖ * ‖fderiv ℝ ψ x.2‖ * F x.2 := by
        rw [abs_mul]
        exact mul_le_mul (h3 _ norm_one) (hτF x hx).1 (abs_nonneg _) (by positivity)
      have h5 {a : ℂ} (ha : ‖a‖ = 1) (t : ℝ) :
          |x.2.re * fderiv ℝ χ x.1 a * t| ≤ ‖x.2‖ * ‖fderiv ℝ χ x.1‖ * |t| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (h3 _ ha) (abs_nonneg _)
      have h6 := mul_abs_add_abs_le h1 (norm_nonneg (fderiv ℝ χ x.1)) h2 (norm_nonneg x.2)
        (hp x hx).horizontal_nonneg (hp x hx).vertical_nonneg he fun l hl =>
          ⟨(hp x hx).abs_mixed_le (.inl rfl) hl, (hp x hx).abs_mixed_le (.inr rfl) hl⟩
      have h7 : 32 * ‖x.2‖ ^ 2 * ‖fderiv ℝ χ x.1‖ ^ 2 * ψ x.2 * (τ x ![(0, 1), (0, I)] + e) ≤
          32 * ‖x.2‖ ^ 2 * ‖fderiv ℝ χ x.1‖ ^ 2 * ψ x.2 * F x.2 :=
        mul_le_mul_of_nonneg_left (hτF x hx).2 (by positivity)
      have h8 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le h4) (sq_nonneg (χ x.1))
      have h9 := mul_le_mul_of_nonneg_left (le_of_abs_le (h5 norm_I (τ x ![(1, 0), (0, 1)])))
        (mul_nonneg h1 h2)
      have h10 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le (h5 norm_one (τ x ![(I, 0), (0, 1)])))
        (mul_nonneg h1 h2)
      simp only [(hg' x).fderiv, hG]
      simp only [smul_add, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_snd', smul_eq_mul, ContinuousLinearMap.coe_fst', map_zero, mul_zero,
        add_zero, reCLM_apply, one_re, mul_one, zero_add]
      linarith
    · rw [hu x fun h => hx (hs h), fderiv_of_notMem_tsupport ℝ fun h => hx (hs (hgs h))]
      simpa using hG0 x
  · rw [integral_add' (((hi _ _ _).sub ((hi _ _ _).sub (hi _ _ _))).const_mul 2) hGi,
      integral_const_mul, integral_sub' (hi _ _ _) ((hi _ _ _).sub (hi _ _ _)),
      integral_sub' (hi _ _ _) (hi _ _ _), h0, sub_self, mul_zero, zero_add]

/-- Exponential decay on the plane. -/
theorem integrable_pow_mul_exp_neg {K : ℝ} (hK : 0 < K) (k : ℕ) :
    Integrable fun z : ℂ => ‖z‖ ^ k * Real.exp (-(‖z‖ / K)) := by
  have h1 : Integrable fun z : ℂ => (1 + ‖z‖) ^ (-3 : ℝ) :=
    integrable_one_add_norm (by rw [finrank_real_complex]; norm_num)
  refine (h1.const_mul (Real.exp K⁻¹ * K ^ (k + 3) * (k + 3).factorial)).mono'
    (by fun_prop) (.of_forall fun z => ?_)
  have h2 : 0 < 1 + ‖z‖ := by positivity
  have h3 := Real.pow_div_factorial_le_exp ((1 + ‖z‖) / K) (by positivity) (k + 3)
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg h2.le, show (3 : ℝ) = (3 : ℕ) by norm_num,
    Real.rpow_natCast]
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), Real.exp_neg, ← div_eq_mul_inv,
    div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos _)]
  rw [div_pow, div_div, div_le_iff₀ (by positivity), add_div, Real.exp_add, one_div] at h3
  calc _ ≤ (1 + ‖z‖) ^ k * (1 + ‖z‖) ^ 3 := by
        gcongr
        linarith
    _ = (1 + ‖z‖) ^ (k + 3) := (pow_add _ _ _).symm
    _ ≤ _ := h3
    _ = _ := by ring

section Sequence

variable {κ K : ℝ} {δ R : ℕ → ℝ} {w : ℕ → ℂ × ℂ → ℂ} {A : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}
  (hκ : 0 < κ) (hK : 0 < K) (hδ : Tendsto δ atTop (𝓝 0)) (hR : Tendsto R atTop atTop)
  (h : ∀ n, IsNearPullback κ K (δ n) (R n) (w n) (A n))

include hκ hK hδ hR h in
/-- The curvature of the horizontal planes tends to zero in the mean. -/
theorem eventually_integral_horizontal_le (B : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop,
    ∫ p in ball (0 : ℂ × ℂ) B, (δ n - connectionCurvature (A n) p (1, 0) (I, 0)) ≤ ε := by
  set E : ℂ → ℝ := fun z => Real.exp (-(‖z‖ / K)) with hE
  have hE0 : Continuous E := by fun_prop
  set c₁ := 64 * κ * K * ∫ z, ‖z‖ ^ 2 * E z with hc₁
  have hc₁0 : 0 ≤ c₁ := mul_nonneg (by positivity) (integral_nonneg fun z => by positivity)
  obtain ⟨χ, hχ, hχc, hχ1, hχB, hχε⟩ := PlaneCutoff.exists_integral_le B (ε := ε / 4 / (c₁ + 1))
    (by positivity)
  set c₂ := 2 * κ * K * (∫ ζ, χ ζ ^ 2) * ∫ z, ‖z‖ ^ 1 * E z with hc₂
  have hc₂0 : 0 ≤ c₂ := mul_nonneg (mul_nonneg (by positivity) (integral_nonneg fun z =>
    by positivity)) (integral_nonneg fun z => by positivity)
  obtain ⟨ψ, hψ, hψc, hψ1, hψB, hψε⟩ := PlaneCutoff.exists_norm_fderiv_le B (ε := ε / 4 / (c₂ + 1))
    (by positivity)
  have h1 := hχ.continuous
  have h2 := hψ.continuous
  have h3 := hχ.continuous_fderiv (by simp)
  have h4 := hψ.continuous_fderiv one_ne_zero
  have hc {f g : ℂ → ℝ} (hf : Continuous f) (hg : Continuous g) (hf0 : ∀ z ∉ tsupport χ, f z = 0)
      (hg0 : ∀ z ∉ tsupport ψ, g z = 0) : Integrable fun x : ℂ × ℂ => f x.1 * g x.2 := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.intro (hχc.isCompact.prod hψc.isCompact) fun x hx => ?_)
    by_cases h5 : x.1 ∈ tsupport χ
    · rw [hg0 _ fun h => hx ⟨h5, h⟩, mul_zero]
    · rw [hf0 _ h5, zero_mul]
  have hχ0 (z : ℂ) (hz : z ∉ tsupport χ) : χ z = 0 ∧ fderiv ℝ χ z = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport hz, fderiv_of_notMem_tsupport ℝ hz⟩
  have hψ0 (z : ℂ) (hz : z ∉ tsupport ψ) : ψ z = 0 ∧ fderiv ℝ ψ z = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport hz, fderiv_of_notMem_tsupport ℝ hz⟩
  set P : ℂ × ℂ → ℝ := fun x => 64 * κ * K * ‖fderiv ℝ χ x.1‖ ^ 2 * (‖x.2‖ ^ 2 * ψ x.2 * E x.2)
    with hP
  set Q : ℂ × ℂ → ℝ := fun x => 2 * κ * K * χ x.1 ^ 2 * (‖x.2‖ * ‖fderiv ℝ ψ x.2‖ * E x.2)
    with hQ
  set S : ℂ × ℂ → ℝ := fun x => 64 * (κ + 3) * ‖fderiv ℝ χ x.1‖ ^ 2 * (‖x.2‖ ^ 2 * ψ x.2) +
    2 * (κ + 3) * χ x.1 ^ 2 * (‖x.2‖ * ‖fderiv ℝ ψ x.2‖) +
    (8 * (χ x.1 * ‖fderiv ℝ χ x.1‖) * (‖x.2‖ * ψ x.2) + 2 * χ x.1 ^ 2 * ψ x.2) with hS
  have hPi : Integrable P := hc (f := fun z => 64 * κ * K * ‖fderiv ℝ χ z‖ ^ 2)
    (g := fun z => ‖z‖ ^ 2 * ψ z * E z) (by fun_prop) (by fun_prop)
    (fun z hz => by simp [hχ0 z hz]) fun z hz => by simp [hψ0 z hz]
  have hQi : Integrable Q := hc (f := fun z => 2 * κ * K * χ z ^ 2)
    (g := fun z => ‖z‖ * ‖fderiv ℝ ψ z‖ * E z) (by fun_prop) (by fun_prop)
    (fun z hz => by simp [hχ0 z hz]) fun z hz => by simp [hψ0 z hz]
  have hSi : Integrable S :=
    ((hc (f := fun z => 64 * (κ + 3) * ‖fderiv ℝ χ z‖ ^ 2) (g := fun z => ‖z‖ ^ 2 * ψ z)
      (by fun_prop) (by fun_prop) (fun z hz => by simp [hχ0 z hz]) fun z hz => by
        simp [hψ0 z hz]).add
    (hc (f := fun z => 2 * (κ + 3) * χ z ^ 2) (g := fun z => ‖z‖ * ‖fderiv ℝ ψ z‖)
      (by fun_prop) (by fun_prop) (fun z hz => by simp [hχ0 z hz]) fun z hz => by
        simp [hψ0 z hz])).add
    ((hc (f := fun z => 8 * (χ z * ‖fderiv ℝ χ z‖)) (g := fun z => ‖z‖ * ψ z)
      (by fun_prop) (by fun_prop) (fun z hz => by simp [hχ0 z hz]) fun z hz => by
        simp [hψ0 z hz]).add
    (hc (f := fun z => 2 * χ z ^ 2) (g := ψ)
      (by fun_prop) (by fun_prop) (fun z hz => by simp [hχ0 z hz]) fun z hz => by
        simp [hψ0 z hz]))
  have hPε : ∫ x, P x ≤ ε / 4 := by
    have h5 : ∫ x, P x = (∫ z, 64 * κ * K * ‖fderiv ℝ χ z‖ ^ 2) * ∫ z, ‖z‖ ^ 2 * ψ z * E z :=
      integral_prod_mul (fun z => 64 * κ * K * ‖fderiv ℝ χ z‖ ^ 2) fun z => ‖z‖ ^ 2 * ψ z * E z
    have h6 : ∫ z, ‖z‖ ^ 2 * ψ z * E z ≤ ∫ z, ‖z‖ ^ 2 * E z := by
      refine integral_mono_of_nonneg (.of_forall fun z => ?_) (integrable_pow_mul_exp_neg hK 2)
        (.of_forall fun z => ?_)
      · have := (hψ1 z).1
        positivity
      · have := (hψ1 z).2
        change ‖z‖ ^ 2 * ψ z * E z ≤ ‖z‖ ^ 2 * E z
        gcongr
        exact mul_le_of_le_one_right (sq_nonneg _) this
    rw [h5, integral_const_mul]
    calc _ ≤ 64 * κ * K * (ε / 4 / (c₁ + 1)) * ∫ z, ‖z‖ ^ 2 * E z := by
          gcongr
          exact integral_nonneg fun z => by
            have := (hψ1 z).1
            positivity
      _ = c₁ / (c₁ + 1) * (ε / 4) := by
        rw [hc₁]
        ring
      _ ≤ 1 * (ε / 4) := by
        gcongr
        exact (div_le_one (by positivity)).2 (by linarith)
      _ = ε / 4 := one_mul _
  have hQε : ∫ x, Q x ≤ ε / 4 := by
    have h5 : ∫ x, Q x = (∫ z, 2 * κ * K * χ z ^ 2) * ∫ z, ‖z‖ * ‖fderiv ℝ ψ z‖ * E z :=
      integral_prod_mul (fun z => 2 * κ * K * χ z ^ 2) fun z => ‖z‖ * ‖fderiv ℝ ψ z‖ * E z
    have h6 : ∫ z, ‖z‖ * ‖fderiv ℝ ψ z‖ * E z ≤ ∫ z, ε / 4 / (c₂ + 1) * (‖z‖ ^ 1 * E z) := by
      refine integral_mono_of_nonneg (.of_forall fun z => by positivity)
        ((integrable_pow_mul_exp_neg hK 1).const_mul _) (.of_forall fun z => ?_)
      change ‖z‖ * ‖fderiv ℝ ψ z‖ * E z ≤ ε / 4 / (c₂ + 1) * (‖z‖ ^ 1 * E z)
      calc _ ≤ ‖z‖ * (ε / 4 / (c₂ + 1)) * E z := by
            gcongr
            exact hψε z
        _ = _ := by ring
    rw [integral_const_mul] at h6
    rw [h5, integral_const_mul]
    calc _ ≤ 2 * κ * K * (∫ z, χ z ^ 2) * (ε / 4 / (c₂ + 1) * ∫ z, ‖z‖ ^ 1 * E z) := by
          gcongr
      _ = c₂ / (c₂ + 1) * (ε / 4) := by
        rw [hc₂]
        ring
      _ ≤ 1 * (ε / 4) := by
        gcongr
        exact (div_le_one (by positivity)).2 (by linarith)
      _ = ε / 4 := one_mul _
  have hlim : ∀ᶠ n in atTop, δ n * ∫ x, S x ≤ ε / 2 := by
    have h5 := hδ.mul_const (∫ x, S x)
    rw [zero_mul] at h5
    exact h5.eventually_le_const (half_pos hε)
  obtain ⟨ρ, hρ⟩ := (hχc.isCompact.prod hψc.isCompact).isBounded.subset_ball 0
  filter_upwards [hlim, hR.eventually_ge_atTop (max ρ B), hR.eventually_gt_atTop 0]
    with n hn hRn hR0
  obtain ⟨τ, hτ, hτd, hτA⟩ := exists_twoForm isOpen_ball (h n).contDiffOn_form
  have hδn : 0 ≤ δ n :=
    ((h n).isNearlyPositive (mem_ball_self hR0) (hτA 0 (mem_ball_self hR0))).nonneg
  have key := integral_mul_horizontal_le hδn isOpen_ball hτ hτd
    (fun x hx => (h n).isNearlyPositive hx (hτA x hx))
    (F := fun z => κ * K * E z + (κ + 3) * δ n) (by fun_prop) (fun z => by positivity)
    (fun x hx => (h n).curvature_bounds hκ.le hK.le hx (hτA x hx)) (hχ.of_le (by simp)) hψ hχc hψc
    (fun z => (hχ1 z).1) (fun z => (hψ1 z).1)
    (hρ.trans (ball_subset_ball ((le_max_left ρ B).trans hRn))) (ball 0 B)
  have h5 : ∫ x : ℂ × ℂ, (64 * ‖fderiv ℝ χ x.1‖ ^ 2 *
      (‖x.2‖ ^ 2 * ψ x.2 * (κ * K * E x.2 + (κ + 3) * δ n)) +
      2 * χ x.1 ^ 2 * (‖x.2‖ * ‖fderiv ℝ ψ x.2‖ * (κ * K * E x.2 + (κ + 3) * δ n)) +
      δ n * (8 * (χ x.1 * ‖fderiv ℝ χ x.1‖) * (‖x.2‖ * ψ x.2) + 2 * χ x.1 ^ 2 * ψ x.2)) =
      (∫ x, P x) + (∫ x, Q x) + δ n * ∫ x, S x := by
    rw [← integral_const_mul, ← integral_add hPi hQi,
      ← integral_add (f := fun x => P x + Q x) (hPi.add hQi) (hSi.const_mul (δ n))]
    congr with x
    simp only [hP, hQ, hS]
    ring
  rw [h5] at key
  refine le_of_eq_of_le (setIntegral_congr_fun measurableSet_ball fun x hx => ?_)
    (key.trans (by linarith))
  have h6 : ‖x‖ < B := by simpa using hx
  have h7 := hτA x (ball_subset_ball ((le_max_right ρ B).trans hRn) hx) (1, 0) (I, 0)
  simp only [hχB x.1 ((norm_fst_le x).trans h6.le), hψB x.2 ((norm_snd_le x).trans h6.le), h7]
  ring

include hκ hK hδ hR h in
/-- **The curvature in horizontal directions** tends to zero in the mean. -/
theorem tendsto_integral_abs_curvature (x : ℂ × ℂ) (B : ℝ) : Tendsto (fun n => ∫ p in ball 0 B,
    |connectionCurvature (A n) p (1, 0) x| + |connectionCurvature (A n) p (I, 0) x|) atTop
      (𝓝 0) := by
  set V := volume.real (ball (0 : ℂ × ℂ) B)
  suffices H : ∀ ε > 0, ∀ᶠ n in atTop, ∫ p in ball 0 B, (|connectionCurvature (A n) p (1, 0) x| +
      |connectionCurvature (A n) p (I, 0) x|) ≤ ε from
    tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le (integral_nonneg fun p => by
      positivity), fun a ha => (H _ (half_pos ha)).mono fun n hn => hn.trans_lt (half_lt_self ha)⟩
  intro ε hε
  have hc : 0 ≤ 4 * κ * K * V * ‖x‖ := by positivity
  set l := 3 * (4 * κ * K * V * ‖x‖ + 1) / ε with hl
  have hl0 : 0 < l := by positivity
  have h1 : Tendsto (fun n => δ n * (‖x‖ * V * (4 * l⁻¹ * (κ + 3) + 8))) atTop (𝓝 0) := by
    simpa using hδ.mul_const (‖x‖ * V * (4 * l⁻¹ * (κ + 3) + 8))
  filter_upwards [h1.eventually_le_const (show 0 < ε / 3 by positivity),
    eventually_integral_horizontal_le hκ hK hδ hR h B
      (show 0 < ε / 3 / (‖x‖ * (2 + 4 * l) + 1) by positivity),
    hR.eventually_gt_atTop B] with n h2 h3 hn
  have hB : closedBall (0 : ℂ × ℂ) B ⊆ ball 0 (R n) := closedBall_subset_ball hn
  have h4 : IntegrableOn (fun p => δ n - connectionCurvature (A n) p (1, 0) (I, 0)) (ball 0 B) :=
    ((continuousOn_const.sub (contDiffOn_connectionCurvature isOpen_ball (h n).contDiffOn_form _
      _).continuousOn).mono hB).integrableOn_compact (isCompact_closedBall 0 B) |>.mono_set
        ball_subset_closedBall
  have h5 : IntegrableOn (fun _ : ℂ × ℂ => 4 * l⁻¹ * (κ * K + (κ + 3) * δ n) + 8 * δ n)
      (ball 0 B) := integrableOn_const measure_ball_lt_top.ne
  calc _ ≤ ∫ p in ball 0 B, ‖x‖ * ((2 + 4 * l) * (δ n - connectionCurvature (A n) p (1, 0) (I, 0)) +
        (4 * l⁻¹ * (κ * K + (κ + 3) * δ n) + 8 * δ n)) :=
        integral_mono_of_nonneg (.of_forall fun p => by positivity)
          (((h4.const_mul _).add h5).const_mul _) (ae_restrict_of_forall_mem measurableSet_ball
            fun p hp => (h n).abs_add_abs_le hκ.le hK.le (hB (ball_subset_closedBall hp)) hl0 x)
    _ = ‖x‖ * (2 + 4 * l) * (∫ p in ball 0 B, (δ n - connectionCurvature (A n) p (1, 0) (I, 0))) +
        4 * κ * K * V * ‖x‖ * l⁻¹ + δ n * (‖x‖ * V * (4 * l⁻¹ * (κ + 3) + 8)) := by
      rw [integral_const_mul, integral_add (h4.const_mul _) h5, integral_const_mul,
        setIntegral_const, smul_eq_mul]
      ring
    _ ≤ ‖x‖ * (2 + 4 * l) * (ε / 3 / (‖x‖ * (2 + 4 * l) + 1)) + ε / 3 + ε / 3 := by
      gcongr
      rw [← div_eq_mul_inv, div_le_iff₀ hl0, hl, ← mul_div_assoc, le_div_iff₀ hε]
      linarith
    _ ≤ ε / 3 + ε / 3 + ε / 3 := by
      gcongr
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith
    _ = ε := by ring

end Sequence

end SeibergWitten.VortexPosition
