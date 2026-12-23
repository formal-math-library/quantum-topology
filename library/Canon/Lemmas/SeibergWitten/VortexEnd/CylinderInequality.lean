/-
Inequalities for the Cauchy-Riemann operator on sections of a flat line bundle over a cylinder.
-/
import Canon.Lemmas.Gauge.CylinderDecay.BoxHomotopy
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Inequalities on the cylinder

A section of a flat line bundle over the cylinder is a function `F` on the plane with
`F (b + τ i) = u F b`. The operator `∂₁ - (i ∂₂ + l)` controls both of its parts if the function `l`
of the real part increases or decreases slowly. On most circles the operator `i ∂₂ + l` is bounded
below, and the derivative along the cylinder controls the section on the other circles.

## Main results

* `SeibergWitten.VortexEnd.integral_sq_add_integral_sq_le`: the energy identity.
* `SeibergWitten.VortexEnd.integral_sq_le_of_le_norm`: the spectral gap on a circle.
* `SeibergWitten.VortexEnd.integral_period_sq_le`: some circles control a function.
-/

open Complex MeasureTheory Set Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.VortexEnd

variable {E : Type*} [NormedAddCommGroup E] {τ R : ℝ}

/-- The measure on one period of the cylinder. -/
def periodMeasure (τ : ℝ) : Measure (ℝ × ℝ) := volume.prod (volume.restrict (Ioc 0 τ))

/-- A continuous function is continuous along each horizontal line. -/
theorem continuous_re_line {K : ℂ → E} (hK : Continuous K) (t : ℝ) :
    Continuous fun s : ℝ => K ⟨s, t⟩ :=
  hK.comp (equivRealProdCLM.symm.continuous.comp (by fun_prop : Continuous fun s : ℝ => (s, t)))

/-- A continuous function is continuous along each vertical line. -/
theorem continuous_im_line {K : ℂ → E} (hK : Continuous K) (s : ℝ) :
    Continuous fun t : ℝ => K ⟨s, t⟩ :=
  hK.comp (equivRealProdCLM.symm.continuous.comp (by fun_prop : Continuous fun t : ℝ => (s, t)))

/-- Continuous functions with bounded support in one period are integrable. -/
theorem integrable_period_of_mem {K : ℂ → E} (hK : Continuous K)
    (hK0 : ∀ b : ℂ, b.im ∈ Ioc 0 τ → R ≤ |b.re| → K b = 0) :
    Integrable (fun p : ℝ × ℝ => K ⟨p.1, p.2⟩) (periodMeasure τ) := by
  have h1 : Continuous fun p : ℝ × ℝ => K ⟨p.1, p.2⟩ :=
    hK.comp equivRealProdCLM.symm.continuous
  have h2 : IntegrableOn (fun p : ℝ × ℝ => K ⟨p.1, p.2⟩) (univ ×ˢ Ioc 0 τ) := by
    refine ((h1.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono_right Ioc_subset_Icc_self)).of_forall_sdiff_eq_zero
      (s := Icc (-R) R ×ˢ Ioc 0 τ) (MeasurableSet.univ.prod measurableSet_Ioc) fun p hp => ?_
    refine hK0 _ hp.1.2 ?_
    by_contra! h
    exact hp.2 ⟨abs_le.1 h.le, hp.1.2⟩
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at h2
  exact h2

/-- Continuous functions with support over a bounded interval are integrable. -/
theorem integrable_period {K : ℂ → E} (hK : Continuous K) (hK0 : ∀ b : ℂ, R ≤ |b.re| → K b = 0) :
    Integrable (fun p : ℝ × ℝ => K ⟨p.1, p.2⟩) (periodMeasure τ) :=
  integrable_period_of_mem hK fun b _ hb => hK0 b hb

/-- Integrals over one period of the cylinder. -/
theorem integral_period [NormedSpace ℝ E] {K : ℂ → E} (hτ : 0 ≤ τ) (hK : Continuous K)
    (hK0 : ∀ b : ℂ, R ≤ |b.re| → K b = 0) :
    ∫ s : ℝ, ∫ t in (0 : ℝ)..τ, K ⟨s, t⟩ = ∫ p, K ⟨p.1, p.2⟩ ∂periodMeasure τ := by
  simp_rw [intervalIntegral.integral_of_le hτ]
  exact (integral_prod _ (integrable_period hK hK0)).symm

/-- The integrals over the circles of the cylinder are integrable. -/
theorem integrable_integral_period {K : ℂ → ℝ} (hτ : 0 ≤ τ) (hK : Continuous K)
    (hK0 : ∀ b : ℂ, R ≤ |b.re| → K b = 0) :
    Integrable fun s : ℝ => ∫ t in (0 : ℝ)..τ, K ⟨s, t⟩ := by
  simp_rw [intervalIntegral.integral_of_le hτ]
  exact (integrable_period hK hK0).integral_prod_left

/-- The derivatives of a function with support over a bounded interval. -/
theorem fderiv_eq_zero_of_lt [NormedSpace ℝ E] {K : ℂ → E} (hK0 : ∀ b : ℂ, R ≤ |b.re| → K b = 0)
    {b : ℂ} (hb : R + 1 ≤ |b.re|) : fderiv ℝ K b = 0 := by
  have h1 : K =ᶠ[𝓝 b] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_re.abs).mem_nhds
      (show R < |b.re| by linarith)] with c hc
    exact hK0 c (le_of_lt hc)
  rw [h1.fderiv_eq, fderiv_fun_const]
  rfl

/-- The derivative along a horizontal line. -/
theorem hasDerivAt_re [NormedSpace ℝ E] {K : ℂ → E} (hK : Differentiable ℝ K) (s t : ℝ) :
    HasDerivAt (fun s : ℝ => K ⟨s, t⟩) (fderiv ℝ K ⟨s, t⟩ 1) s := by
  have h1 : HasDerivAt (fun s : ℝ => (⟨s, t⟩ : ℂ)) 1 s := by
    have h2 := (hasDerivAt_id s).ofReal_comp.add_const (t * I : ℂ)
    simpa [mk_eq_add_mul_I] using h2
  exact (hK ⟨s, t⟩).hasFDerivAt.comp_hasDerivAt s h1

/-- The derivative along a vertical line. -/
theorem hasDerivAt_im [NormedSpace ℝ E] {K : ℂ → E} (hK : Differentiable ℝ K) (s t : ℝ) :
    HasDerivAt (fun t : ℝ => K ⟨s, t⟩) (fderiv ℝ K ⟨s, t⟩ I) t := by
  have h1 : HasDerivAt (fun t : ℝ => (⟨s, t⟩ : ℂ)) I t := by
    have h2 := ((hasDerivAt_id t).ofReal_comp.mul_const I).const_add (s : ℂ)
    simpa [mk_eq_add_mul_I] using h2
  exact (hK ⟨s, t⟩).hasFDerivAt.comp_hasDerivAt t h1

/-- Continuous functions with support over a bounded interval are integrable on each line. -/
theorem integrable_re {K : ℂ → E} (hK : Continuous K) (hK0 : ∀ b : ℂ, R ≤ |b.re| → K b = 0)
    (t : ℝ) : Integrable fun s : ℝ => K ⟨s, t⟩ := by
  refine (continuous_re_line hK t).integrable_of_hasCompactSupport
    (.intro (isCompact_Icc (a := -R) (b := R)) fun s hs => hK0 _ ?_)
  by_contra! h
  exact hs (abs_le.1 h.le)

/-- Horizontal derivatives of functions with support over a bounded interval have integral zero. -/
theorem integral_fderiv_one_eq_zero {K : ℂ → ℝ} (hK : ContDiff ℝ 1 K)
    (hK0 : ∀ b : ℂ, R ≤ |b.re| → K b = 0) :
    ∫ p, fderiv ℝ K ⟨p.1, p.2⟩ 1 ∂periodMeasure τ = 0 := by
  have h1 := integrable_period (τ := τ) (R := R + 1) (K := fun b => fderiv ℝ K b 1)
    ((hK.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    fun b hb => by rw [fderiv_eq_zero_of_lt hK0 hb]; rfl
  rw [periodMeasure, integral_prod_symm _ h1]
  refine integral_eq_zero_of_ae (.of_forall fun t => ?_)
  exact integral_eq_zero_of_hasDerivAt_of_integrable
    (fun s => hasDerivAt_re (hK.differentiable one_ne_zero) s t)
    (integrable_re (R := R + 1) ((hK.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (fun b hb => by rw [fderiv_eq_zero_of_lt hK0 hb]; rfl) t)
    (integrable_re hK.continuous hK0 t)

/-- Vertical derivatives of periodic functions have integral zero. -/
theorem integral_fderiv_I_eq_zero {K : ℂ → ℝ} (hτ : 0 ≤ τ) (hK : ContDiff ℝ 1 K)
    (hK0 : ∀ b : ℂ, R ≤ |b.re| → K b = 0) (hKτ : ∀ b, K (b + τ * I) = K b) :
    ∫ p, fderiv ℝ K ⟨p.1, p.2⟩ I ∂periodMeasure τ = 0 := by
  have h1 := integrable_period (τ := τ) (R := R + 1) (K := fun b => fderiv ℝ K b I)
    ((hK.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    fun b hb => by rw [fderiv_eq_zero_of_lt hK0 hb]; rfl
  rw [periodMeasure, integral_prod _ h1]
  refine integral_eq_zero_of_ae (.of_forall fun s => ?_)
  have h2 : Continuous fun t : ℝ => fderiv ℝ K ⟨s, t⟩ I :=
    continuous_im_line ((hK.continuous_fderiv one_ne_zero).clm_apply continuous_const) s
  have h3 := hKτ ⟨s, 0⟩
  have h4 : (⟨s, 0⟩ + τ * I : ℂ) = ⟨s, τ⟩ := by apply Complex.ext <;> simp
  rw [h4] at h3
  simp only [Pi.zero_apply]
  rw [← intervalIntegral.integral_of_le hτ, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_im (hK.differentiable one_ne_zero) s t) (h2.intervalIntegrable _ _), h3,
    sub_self]

/-- **The energy identity.** If the derivative of the function `l` is at least `-ε`, then the
operator `∂₁ - (i ∂₂ + l)` on sections of a flat line bundle controls both of its parts up to `ε`
times the section. -/
theorem integral_sq_add_integral_sq_le {u : ℂ} {F : ℂ → ℂ} {l : ℝ → ℝ} {ε : ℝ} (hτ : 0 ≤ τ)
    (hu : ‖u‖ = 1) (hF : ContDiff ℝ ∞ F) (hF0 : ∀ b : ℂ, R ≤ |b.re| → F b = 0)
    (hFu : ∀ b, F (b + τ * I) = u * F b) (hl : ContDiff ℝ 1 l) (hl0 : ∀ s, -ε ≤ deriv l s) :
    (∫ p, ‖fderiv ℝ F ⟨p.1, p.2⟩ 1‖ ^ 2 ∂periodMeasure τ) +
        ∫ p, ‖I * fderiv ℝ F ⟨p.1, p.2⟩ I + l p.1 * F ⟨p.1, p.2⟩‖ ^ 2 ∂periodMeasure τ ≤
      (∫ p, ‖fderiv ℝ F ⟨p.1, p.2⟩ 1 -
        (I * fderiv ℝ F ⟨p.1, p.2⟩ I + l p.1 * F ⟨p.1, p.2⟩)‖ ^ 2 ∂periodMeasure τ) +
          ε * ∫ p, ‖F ⟨p.1, p.2⟩‖ ^ 2 ∂periodMeasure τ := by
  set Ds : ℂ → ℂ := fun b => fderiv ℝ F b 1 with hDs
  set Dt : ℂ → ℂ := fun b => fderiv ℝ F b I with hDt
  have hs : ContDiff ℝ ∞ Ds := (hF.fderiv_right (by simp)).clm_apply contDiff_const
  have ht : ContDiff ℝ ∞ Dt := (hF.fderiv_right (by simp)).clm_apply contDiff_const
  have hlr : ContDiff ℝ 1 fun b : ℂ => (l b.re : ℂ) :=
    ofRealCLM.contDiff.comp (hl.comp reCLM.contDiff)
  set B : ℂ → ℂ := fun b => I * Dt b + l b.re * F b with hB
  have hB1 : ContDiff ℝ 1 B :=
    (contDiff_const.mul (ht.of_le (by simp))).add (hlr.mul (hF.of_le (by simp)))
  set X : ℂ → ℝ := fun b => (conj (F b) * B b).re with hX
  set Y : ℂ → ℝ := fun b => (conj (F b) * (I * Ds b)).re with hY
  have hX1 : ContDiff ℝ 1 X :=
    reCLM.contDiff.comp ((conjCLE.contDiff.comp (hF.of_le (by simp))).mul hB1)
  have hY1 : ContDiff ℝ 1 Y :=
    reCLM.contDiff.comp ((conjCLE.contDiff.comp (hF.of_le (by simp))).mul
      (contDiff_const.mul (hs.of_le (by simp))))
  have hXY (b : ℂ) : ‖Ds b‖ ^ 2 + ‖B b‖ ^ 2 + deriv l b.re * ‖F b‖ ^ 2 =
      ‖Ds b - B b‖ ^ 2 + fderiv ℝ X b 1 - fderiv ℝ Y b I := by
    have hFd : Differentiable ℝ F := hF.differentiable (by simp)
    have h1 : fderiv ℝ Dt b 1 = fderiv ℝ Ds b I := by
      have h2 : DifferentiableAt ℝ (fderiv ℝ F) b :=
        ((hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) b
      have h3 := ((contDiff_infty.1 hF 2).contDiffAt.isSymmSndFDerivAt (x := b) (by simp)).eq 1 I
      rw [hDt, hDs, fderiv_clm_apply h2 (differentiableAt_const _),
        fderiv_clm_apply h2 (differentiableAt_const _)]
      simpa using h3
    have h2 : fderiv ℝ X b 1 = (conj (Ds b) * B b + conj (F b) * (I * fderiv ℝ Dt b 1 +
        (deriv l b.re * F b + l b.re * Ds b))).re := by
      have h3 := hasDerivAt_re hFd b.re b.im
      have h4 := hasDerivAt_re (ht.differentiable (by simp)) b.re b.im
      have h5 := (hl.differentiable one_ne_zero b.re).hasDerivAt.ofReal_comp
      exact (hasDerivAt_re (hX1.differentiable one_ne_zero) b.re b.im).unique
        (reCLM.hasFDerivAt.comp_hasDerivAt b.re
          (h3.star.mul ((h4.const_mul I).add (h5.mul h3))))
    have h3 : fderiv ℝ Y b I =
        (conj (Dt b) * (I * Ds b) + conj (F b) * (I * fderiv ℝ Ds b I)).re := by
      have h3 := hasDerivAt_im hFd b.re b.im
      have h4 := hasDerivAt_im (hs.differentiable (by simp)) b.re b.im
      exact (hasDerivAt_im (hY1.differentiable one_ne_zero) b.re b.im).unique
        (reCLM.hasFDerivAt.comp_hasDerivAt b.im (h3.star.mul (h4.const_mul I)))
    rw [h2, h3, h1]
    simp only [← normSq_eq_norm_sq, normSq_apply, hB, add_re, sub_re, mul_re, add_im, sub_im,
      mul_im, I_re, I_im, ofReal_re, ofReal_im, conj_re, conj_im]
    ring
  have hDs0 (b : ℂ) (hb : R + 1 ≤ |b.re|) : Ds b = 0 := by simp [hDs, fderiv_eq_zero_of_lt hF0 hb]
  have hB0 (b : ℂ) (hb : R + 1 ≤ |b.re|) : B b = 0 := by
    simp [hB, hDt, fderiv_eq_zero_of_lt hF0 hb, hF0 b (by linarith)]
  have hX0 (b : ℂ) (hb : R ≤ |b.re|) : X b = 0 := by simp [hX, hF0 b hb]
  have hY0 (b : ℂ) (hb : R ≤ |b.re|) : Y b = 0 := by simp [hY, hF0 b hb]
  have hi1 := integrable_period (τ := τ) (R := R + 1) (K := fun b => ‖Ds b‖ ^ 2)
    (hs.continuous.norm.pow 2) fun b hb => by simp [hDs0 b hb]
  have hi2 := integrable_period (τ := τ) (R := R + 1) (K := fun b => ‖B b‖ ^ 2)
    (hB1.continuous.norm.pow 2) fun b hb => by simp [hB0 b hb]
  have hi3 := integrable_period (τ := τ) (R := R + 1) (K := fun b => ‖Ds b - B b‖ ^ 2)
    ((hs.continuous.sub hB1.continuous).norm.pow 2) fun b hb => by simp [hDs0 b hb, hB0 b hb]
  have hi4 := integrable_period (τ := τ) (R := R + 1) (K := fun b => fderiv ℝ X b 1)
    ((hX1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    fun b hb => by simp [fderiv_eq_zero_of_lt hX0 hb]
  have hi5 := integrable_period (τ := τ) (R := R + 1) (K := fun b => fderiv ℝ Y b I)
    ((hY1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    fun b hb => by simp [fderiv_eq_zero_of_lt hY0 hb]
  have hYτ (b : ℂ) : Y (b + τ * I) = Y b := by
    have h1 : Ds (b + τ * I) = u * Ds b := by
      have h2 : (fun c => F (c + τ * I)) = fun c => u * F c := funext hFu
      have h3 := congrArg (fun f => fderiv ℝ f b 1) h2
      rw [fderiv_comp_add_right, fderiv_const_mul (hF.differentiable (by simp) b)] at h3
      simpa using h3
    have h4 : conj u * u = 1 := by rw [conj_mul', hu]; simp
    simp only [hY, h1, hFu, map_mul]
    congr 1
    linear_combination (conj (F b) * (I * Ds b)) * h4
  have hi6 := (integrable_period (τ := τ) (R := R) (K := fun b => ‖F b‖ ^ 2)
    (hF.continuous.norm.pow 2) fun b hb => by simp [hF0 b hb]).const_mul ε
  have hi7 : Integrable (fun p : ℝ × ℝ => ‖Ds ⟨p.1, p.2⟩ - B ⟨p.1, p.2⟩‖ ^ 2 +
    ε * ‖F ⟨p.1, p.2⟩‖ ^ 2) (periodMeasure τ) := hi3.add hi6
  have hi8 : Integrable (fun p : ℝ × ℝ => ‖Ds ⟨p.1, p.2⟩ - B ⟨p.1, p.2⟩‖ ^ 2 +
    ε * ‖F ⟨p.1, p.2⟩‖ ^ 2 + fderiv ℝ X ⟨p.1, p.2⟩ 1) (periodMeasure τ) := hi7.add hi4
  calc _ = ∫ p, (‖Ds ⟨p.1, p.2⟩‖ ^ 2 + ‖B ⟨p.1, p.2⟩‖ ^ 2) ∂periodMeasure τ :=
        (integral_add hi1 hi2).symm
    _ ≤ ∫ p, (‖Ds ⟨p.1, p.2⟩ - B ⟨p.1, p.2⟩‖ ^ 2 + ε * ‖F ⟨p.1, p.2⟩‖ ^ 2 +
          fderiv ℝ X ⟨p.1, p.2⟩ 1 - fderiv ℝ Y ⟨p.1, p.2⟩ I) ∂periodMeasure τ := by
        refine integral_mono (hi1.add hi2) (hi8.sub hi5) fun p => ?_
        have h1 := hXY ⟨p.1, p.2⟩
        have h2 := mul_le_mul_of_nonneg_right (hl0 p.1) (sq_nonneg ‖F ⟨p.1, p.2⟩‖)
        simp only at h1 ⊢
        linarith
    _ = _ := by
        rw [integral_sub hi8 hi5, integral_add hi7 hi4, integral_add hi3 hi6, integral_const_mul,
          integral_fderiv_one_eq_zero hX1 hX0, integral_fderiv_I_eq_zero hτ hY1 hY0 hYτ, add_zero,
          sub_zero]

/-- A translation moves a function on the line by at most the length times the derivative. -/
theorem integral_norm_sub_sq_le {h h' : ℝ → ℂ} {a : ℝ} (ha : 0 < a)
    (hh : ∀ s, HasDerivAt h (h' s) s) (hc : Continuous h') (h0 : ∀ s, R ≤ |s| → h' s = 0) :
    ∫ s, ‖h (s + a) - h s‖ ^ 2 ≤ a ^ 2 * ∫ s, ‖h' s‖ ^ 2 := by
  have h1 (s : ℝ) : ‖h (s + a) - h s‖ ^ 2 ≤ a * ∫ u in (0 : ℝ)..a, ‖h' (s + u)‖ ^ 2 := by
    have h2 : h (s + a) - h s = ∫ u in (0 : ℝ)..a, h' (s + u) := by
      rw [intervalIntegral.integral_comp_add_left, add_zero,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hh u)
          (hc.intervalIntegrable _ _)]
    have h3 := Gauge.CylinderDecay.sq_intervalIntegral_le (h := fun u => ‖h' (s + u)‖)
      (by fun_prop) ha
    rw [sub_zero] at h3
    refine le_trans ?_ h3
    rw [h2]
    gcongr
    exact intervalIntegral.norm_integral_le_integral_norm ha.le
  have h2 := integrable_period_of_mem (τ := a) (R := R + a) (K := fun b => ‖h' (b.re + b.im)‖ ^ 2)
    (by fun_prop) fun b hb hR => by
      rw [h0 _ ?_, norm_zero, zero_pow two_ne_zero]
      have := abs_sub_abs_le_abs_sub b.re (-b.im)
      rw [abs_neg, abs_of_pos hb.1, sub_neg_eq_add] at this
      linarith [hb.2]
  simp only at h2
  calc ∫ s, ‖h (s + a) - h s‖ ^ 2 ≤ ∫ s, a * ∫ u in (0 : ℝ)..a, ‖h' (s + u)‖ ^ 2 := by
        refine integral_mono_of_nonneg (.of_forall fun s => by positivity) (.const_mul ?_ a)
          (.of_forall h1)
        simp_rw [intervalIntegral.integral_of_le ha.le]
        exact h2.integral_prod_left
    _ = a * ∫ u in (0 : ℝ)..a, ∫ s, ‖h' (s + u)‖ ^ 2 := by
        rw [integral_const_mul]
        simp_rw [intervalIntegral.integral_of_le ha.le]
        rw [integral_integral_swap h2]
    _ = _ := by
        simp_rw [integral_add_right_eq_self fun s => ‖h' s‖ ^ 2]
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        ring

/-- A translation moves a function on the cylinder by at most the length times the derivative. -/
theorem integral_period_norm_sub_sq_le {F : ℂ → ℂ} {a : ℝ} (ha : 0 ≤ a) (hF : ContDiff ℝ 1 F)
    (hF0 : ∀ b : ℂ, R ≤ |b.re| → F b = 0) :
    ∫ p, ‖F (⟨p.1, p.2⟩ + a) - F ⟨p.1, p.2⟩‖ ^ 2 ∂periodMeasure τ ≤
      a ^ 2 * ∫ p, ‖fderiv ℝ F ⟨p.1, p.2⟩ 1‖ ^ 2 ∂periodMeasure τ := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  have hc : Continuous fun b => fderiv ℝ F b 1 :=
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hc0 (b : ℂ) (hb : R + 1 ≤ |b.re|) : fderiv ℝ F b 1 = 0 := by
    simp [fderiv_eq_zero_of_lt hF0 hb]
  have h1 := integrable_period (τ := τ) (R := R + 1) (K := fun b => ‖fderiv ℝ F b 1‖ ^ 2)
    (hc.norm.pow 2) fun b hb => by simp [hc0 b hb]
  have h2 := integrable_period (τ := τ) (R := R + a) (K := fun b => ‖F (b + a) - F b‖ ^ 2)
    (((hF.continuous.comp (continuous_id.add continuous_const)).sub hF.continuous).norm.pow 2)
    fun b hb => by
      have := abs_sub_abs_le_abs_sub b.re (-a)
      rw [abs_neg, abs_of_pos ha, sub_neg_eq_add] at this
      rw [hF0 b (by linarith), hF0 (b + a) (by simpa using by linarith)]
      simp
  rw [periodMeasure, integral_prod_symm _ h2, integral_prod_symm _ h1, ← integral_const_mul]
  refine integral_mono h2.integral_prod_right (h1.integral_prod_right.const_mul _) fun t => ?_
  have h3 (s : ℝ) : (⟨s, t⟩ + a : ℂ) = ⟨s + a, t⟩ := by apply Complex.ext <;> simp
  simp only [h3]
  exact integral_norm_sub_sq_le ha (fun s => hasDerivAt_re (hF.differentiable one_ne_zero) s t)
    (continuous_re_line hc t) fun s hs => hc0 _ hs

/-- **The spectral gap.** On sections of a flat line bundle over a circle, the operator `i ∂ + l`
is bounded below if `exp (-(i l τ))` is far from the inverse of the holonomy. -/
theorem integral_sq_le_of_le_norm {c l : ℝ} {u : ℂ} {G G' : ℝ → ℂ} (hτ : 0 < τ) (hc : 0 < c)
    (hu : c ≤ ‖exp (-(l * τ * I)) * u - 1‖) (hG : ∀ t, HasDerivAt G (G' t) t)
    (hG' : Continuous G') (hGτ : G τ = u * G 0) :
    ∫ t in (0 : ℝ)..τ, ‖G t‖ ^ 2 ≤
      (τ * (1 / c + 1)) ^ 2 * ∫ t in (0 : ℝ)..τ, ‖I * G' t + l * G t‖ ^ 2 := by
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun t => (hG t).continuousAt
  set q : ℝ → ℝ := fun t => ‖I * G' t + l * G t‖ with hq
  have hqc : Continuous q := by fun_prop
  set H : ℝ → ℂ := fun t => exp (-(l * t * I)) * G t with hH
  have hHG (t : ℝ) : ‖H t‖ = ‖G t‖ := by
    have h1 : (-(l * t * I) : ℂ) = (-(l * t) : ℝ) * I := by push_cast; ring
    rw [hH, norm_mul, h1, norm_exp_ofReal_mul_I, one_mul]
  have hH' (t : ℝ) : HasDerivAt H (-I * exp (-(l * t * I)) * (I * G' t + l * G t)) t := by
    have h1 : HasDerivAt (fun t : ℝ => (-(l * t * I) : ℂ)) (-(l * I)) t := by
      simpa using (((hasDerivAt_id t).ofReal_comp.const_mul (l : ℂ)).mul_const I).fun_neg
    convert! h1.cexp.mul (hG t) using 1
    linear_combination -exp (-(l * t * I)) * G' t * I_mul_I
  have h1 (t : ℝ) (ht : t ∈ Icc 0 τ) : ‖H t - H 0‖ ≤ ∫ t in (0 : ℝ)..τ, q t := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hH' t)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
    have h2 (t : ℝ) : ‖-I * exp (-(l * t * I)) * (I * G' t + l * G t)‖ = q t := by
      have h1 : (-(l * t * I) : ℂ) = (-(l * t) : ℝ) * I := by push_cast; ring
      rw [norm_mul, norm_mul, norm_neg, norm_I, h1, norm_exp_ofReal_mul_I, one_mul, one_mul]
    simp only [h2]
    exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (.of_forall fun t => norm_nonneg _) (hqc.intervalIntegrable _ _)
  have h2 : ‖H 0‖ ≤ 1 / c * ∫ t in (0 : ℝ)..τ, q t := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
    refine le_trans ?_ (h1 τ (right_mem_Icc.2 hτ.le))
    have h3 : H τ - H 0 = (exp (-(l * τ * I)) * u - 1) * H 0 := by
      simp only [hH, hGτ]
      simp
      ring
    rw [h3, norm_mul (exp (-(l * τ * I)) * u - 1)]
    gcongr
  have h3 (t : ℝ) (ht : t ∈ Icc 0 τ) :
      ‖G t‖ ^ 2 ≤ (1 / c + 1) ^ 2 * (τ * ∫ t in (0 : ℝ)..τ, q t ^ 2) := by
    have h4 := Gauge.CylinderDecay.sq_intervalIntegral_le hqc hτ
    have h5 : ‖G t‖ ≤ (1 / c + 1) * ∫ t in (0 : ℝ)..τ, q t := by
      rw [← hHG]
      linarith [norm_le_norm_sub_add (H t) (H 0), h1 t ht]
    rw [sub_zero] at h4
    calc ‖G t‖ ^ 2 ≤ ((1 / c + 1) * ∫ t in (0 : ℝ)..τ, q t) ^ 2 := by gcongr
      _ = (1 / c + 1) ^ 2 * (∫ t in (0 : ℝ)..τ, q t) ^ 2 := by ring
      _ ≤ _ := by gcongr
  refine (intervalIntegral.integral_mono_on hτ.le ((hGc.norm.pow 2).intervalIntegrable _ _)
    intervalIntegrable_const h3).trans_eq ?_
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

/-- A function on the cylinder is controlled by its horizontal derivative and by its values on some
of the circles. -/
theorem integral_period_sq_le {F G : ℂ → ℂ} {C L : ℝ} {n : ℕ} (hτ : 0 ≤ τ) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hF : ContDiff ℝ 1 F) (hF0 : ∀ b : ℂ, R ≤ |b.re| → F b = 0) (hG : Continuous G)
    (hG0 : ∀ b : ℂ, R ≤ |b.re| → G b = 0)
    (h : ∀ s : ℝ, ∃ j ∈ Finset.range (n + 1), ∫ t in (0 : ℝ)..τ, ‖F ⟨s + j * L, t⟩‖ ^ 2 ≤
      C * ∫ t in (0 : ℝ)..τ, ‖G ⟨s + j * L, t⟩‖ ^ 2) :
    ∫ p, ‖F ⟨p.1, p.2⟩‖ ^ 2 ∂periodMeasure τ ≤
      ∑ j ∈ Finset.range (n + 1), (2 * C * (∫ p, ‖G ⟨p.1, p.2⟩‖ ^ 2 ∂periodMeasure τ) +
        2 * ((j * L) ^ 2 * ∫ p, ‖fderiv ℝ F ⟨p.1, p.2⟩ 1‖ ^ 2 ∂periodMeasure τ)) := by
  set D : ℕ → ℂ → ℝ := fun j b => ‖F (b + (j * L : ℝ)) - F b‖ ^ 2 with hD
  have hDc (j : ℕ) : Continuous (D j) :=
    ((hF.continuous.comp (continuous_id.add continuous_const)).sub hF.continuous).norm.pow 2
  have hD0 (j : ℕ) (b : ℂ) (hb : R + j * L ≤ |b.re|) : D j b = 0 := by
    have h1 : 0 ≤ j * L := by positivity
    have := abs_sub_abs_le_abs_sub b.re (-(j * L))
    rw [abs_neg, abs_of_nonneg h1, sub_neg_eq_add] at this
    simp only [hD]
    rw [hF0 b (by linarith), hF0 _ (by simpa using by linarith)]
    simp
  have hF2 : Continuous fun b => ‖F b‖ ^ 2 := hF.continuous.norm.pow 2
  have hG2 : Continuous fun b => ‖G b‖ ^ 2 := hG.norm.pow 2
  have hF3 (b : ℂ) (hb : R ≤ |b.re|) : ‖F b‖ ^ 2 = 0 := by simp [hF0 b hb]
  have hG3 (b : ℂ) (hb : R ≤ |b.re|) : ‖G b‖ ^ 2 = 0 := by simp [hG0 b hb]
  -- the inequality on each circle
  have h1 (s : ℝ) : ∫ t in (0 : ℝ)..τ, ‖F ⟨s, t⟩‖ ^ 2 ≤ ∑ j ∈ Finset.range (n + 1),
      (2 * C * (∫ t in (0 : ℝ)..τ, ‖G ⟨s + j * L, t⟩‖ ^ 2) +
        2 * ∫ t in (0 : ℝ)..τ, D j ⟨s, t⟩) := by
    obtain ⟨j, hj, h1⟩ := h s
    have h2 (t : ℝ) : ‖F ⟨s, t⟩‖ ^ 2 ≤ 2 * ‖F ⟨s + j * L, t⟩‖ ^ 2 + 2 * D j ⟨s, t⟩ := by
      have h3 : (⟨s, t⟩ + (j * L : ℝ) : ℂ) = ⟨s + j * L, t⟩ := by apply Complex.ext <;> simp
      simp only [hD, h3]
      have h4 := norm_le_norm_sub_add (F ⟨s, t⟩) (F ⟨s + j * L, t⟩)
      rw [norm_sub_rev] at h4
      have h5 := pow_le_pow_left₀ (norm_nonneg _) h4 2
      nlinarith [sq_nonneg (‖F ⟨s + j * L, t⟩ - F ⟨s, t⟩‖ - ‖F ⟨s + j * L, t⟩‖)]
    have h3 : ∫ t in (0 : ℝ)..τ, ‖F ⟨s, t⟩‖ ^ 2 ≤
        2 * (∫ t in (0 : ℝ)..τ, ‖F ⟨s + j * L, t⟩‖ ^ 2) + 2 * ∫ t in (0 : ℝ)..τ, D j ⟨s, t⟩ := by
      have h4 := (continuous_im_line hF2 (s + j * L)).const_mul 2
      have h5 := (continuous_im_line (hDc j) s).const_mul 2
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (h4.intervalIntegrable _ _) (h5.intervalIntegrable _ _)]
      exact intervalIntegral.integral_mono_on hτ ((continuous_im_line hF2 s).intervalIntegrable _ _)
        ((h4.add h5).intervalIntegrable _ _) fun t _ => h2 t
    refine (h3.trans ?_).trans (Finset.single_le_sum (fun j _ => ?_) hj)
    · linarith
    · have h4 : 0 ≤ ∫ t in (0 : ℝ)..τ, ‖G ⟨s + j * L, t⟩‖ ^ 2 :=
        intervalIntegral.integral_nonneg hτ fun t _ => by positivity
      have h5 : 0 ≤ ∫ t in (0 : ℝ)..τ, D j ⟨s, t⟩ :=
        intervalIntegral.integral_nonneg hτ fun t _ => by positivity
      positivity
  have h2 (j : ℕ) : Integrable fun s : ℝ => 2 * C * (∫ t in (0 : ℝ)..τ, ‖G ⟨s + j * L, t⟩‖ ^ 2) +
      2 * ∫ t in (0 : ℝ)..τ, D j ⟨s, t⟩ :=
    (((integrable_integral_period hτ hG2 hG3).comp_add_right (j * L)).const_mul _).add
      ((integrable_integral_period hτ (hDc j) (hD0 j)).const_mul 2)
  rw [← integral_period hτ hF2 hF3, ← integral_period hτ hG2 hG3]
  refine (integral_mono (integrable_integral_period hτ hF2 hF3)
    (integrable_finsetSum _ fun j _ => h2 j) h1).trans ?_
  rw [integral_finsetSum _ fun j _ => h2 j]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [integral_add (((integrable_integral_period hτ hG2 hG3).comp_add_right (j * L)).const_mul _)
    ((integrable_integral_period hτ (hDc j) (hD0 j)).const_mul 2), integral_const_mul,
    integral_const_mul, integral_add_right_eq_self fun s => ∫ t in (0 : ℝ)..τ, ‖G ⟨s, t⟩‖ ^ 2,
    integral_period hτ (hDc j) (hD0 j)]
  gcongr
  exact integral_period_norm_sub_sq_le (by positivity) hF hF0

end SeibergWitten.VortexEnd
