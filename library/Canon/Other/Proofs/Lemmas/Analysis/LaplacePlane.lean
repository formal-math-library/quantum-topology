import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Laplace's method in the plane with complex exponents

An integral over rectangles that contain a fixed neighbourhood of a point, whose integrand is
dominated by a Gaussian of width `1 / √N` there and converges at that scale, is asymptotic to the
integral of the limit divided by `N`. For a quadratic form with negative definite real part this
integral is not zero.

## Main results

* `Complex.integral_cexp_quadratic_form_ne_zero`
* `Complex.tendsto_mul_integral_rectangle`
-/

noncomputable section

open MeasureTheory Set Filter Topology

namespace Complex

variable {A B C : ℂ} {κ : ℝ}

/-- A Gaussian of negative definite real part is dominated by a product of real Gaussians. -/
theorem norm_cexp_quadratic_form_le
    (h : ∀ a b : ℝ, (A * a ^ 2 + B * a * b + C * b ^ 2).re ≤ -κ * (a ^ 2 + b ^ 2)) (k : ℂ)
    (s : ℝ × ℝ) :
    ‖exp (A * s.1 ^ 2 + B * s.1 * s.2 + C * s.2 ^ 2 + k)‖ ≤
      Real.exp k.re * (Real.exp (-κ * s.1 ^ 2) * Real.exp (-κ * s.2 ^ 2)) := by
  rw [norm_exp, ← Real.exp_add, ← Real.exp_add, add_re]
  exact Real.exp_le_exp.2 (by linarith [h s.1 s.2])

/-- The Gaussian integral of a quadratic form with negative definite real part is not zero. -/
theorem integral_cexp_quadratic_form_ne_zero (hκ : 0 < κ)
    (h : ∀ a b : ℝ, (A * a ^ 2 + B * a * b + C * b ^ 2).re ≤ -κ * (a ^ 2 + b ^ 2)) (k : ℂ) :
    ∫ s : ℝ × ℝ, exp (A * s.1 ^ 2 + B * s.1 * s.2 + C * s.2 ^ 2 + k) ≠ 0 := by
  have hC : C.re < 0 := by
    have := h 0 1
    simp at this
    linarith
  have hint : Integrable (fun s : ℝ × ℝ => exp (A * s.1 ^ 2 + B * s.1 * s.2 + C * s.2 ^ 2 + k))
      (volume.prod volume) :=
    (((integrable_exp_neg_mul_sq hκ).mul_prod (integrable_exp_neg_mul_sq hκ)).const_mul
      (Real.exp k.re)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
        (Eventually.of_forall (norm_cexp_quadratic_form_le h k))
  have hC0 : C ≠ 0 := fun e => by simp [e] at hC
  rw [Measure.volume_eq_prod, integral_prod _ hint]
  have inner : ∀ x : ℝ, ∫ y : ℝ, exp (A * (x : ℂ) ^ 2 + B * x * y + C * (y : ℂ) ^ 2 + k) =
      (Real.pi / -C) ^ (1 / 2 : ℂ) * exp ((A - B ^ 2 / (4 * C)) * (x : ℂ) ^ 2 + 0 * x + k) := by
    intro x
    convert integral_cexp_quadratic (b := C) hC (B * x) (A * (x : ℂ) ^ 2 + k) using 1
    · exact integral_congr_ae (Eventually.of_forall fun y => by simp only; ring_nf)
    · congr 2
      field_simp
      ring
  rw [integral_congr_ae (Eventually.of_forall inner), integral_const_mul]
  have hneg : (A - B ^ 2 / (4 * C)).re < 0 := by
    have hsq : B.re ^ 2 / (4 * C.re) ≤ (B ^ 2 / (4 * C)).re := by
      obtain ⟨p, q⟩ := B
      obtain ⟨c, d⟩ := C
      have hc : c < 0 := hC
      have hn : 0 < c * c + d * d := by nlinarith [sq_nonneg d]
      simp [sq, div_re, normSq_apply]
      rw [← add_div, div_le_iff_of_neg (by linarith), div_mul_eq_mul_div,
        div_le_iff₀ (by nlinarith)]
      nlinarith [sq_nonneg (q * c - p * d)]
    set t := -B.re / (2 * C.re) with ht
    have h1 := h 1 t
    simp [← ofReal_pow] at h1
    have e : A.re + B.re * t + C.re * t ^ 2 = A.re - B.re ^ 2 / (4 * C.re) := by
      rw [ht]
      field_simp
      ring
    rw [sub_re]
    nlinarith [sq_nonneg t]
  rw [integral_cexp_quadratic hneg 0 k]
  have hpow : ∀ z : ℂ, z.re < 0 → ((Real.pi : ℂ) / -z) ^ (1 / 2 : ℂ) ≠ 0 := fun z hz => by
    rw [Ne, cpow_eq_zero_iff]
    push Not
    intro h
    rcases div_eq_zero_iff.1 h with h | h
    · exact absurd (ofReal_eq_zero.1 h) Real.pi_ne_zero
    · rw [neg_eq_zero] at h
      simp [h] at hz
  exact mul_ne_zero (hpow C hC) (mul_ne_zero (hpow _ hneg) (exp_ne_zero _))

/-- Laplace's method on rectangles around `(x₀, w₀)`. -/
theorem tendsto_mul_integral_rectangle {F : ℕ → ℝ → ℝ → ℂ} {g : ℝ × ℝ → ℂ} {a b : ℕ → ℝ}
    {c d x₀ w₀ δ K : ℝ} (hδ : 0 < δ) (hκ : 0 < κ)
    (hab : ∀ᶠ N in atTop, a N ≤ x₀ - δ ∧ x₀ + δ ≤ b N) (hc : c ≤ w₀ - δ) (hd : w₀ + δ ≤ d)
    (hF : ∀ᶠ N in atTop, ContinuousOn (fun p : ℝ × ℝ => F N p.1 p.2) (Icc (a N) (b N) ×ˢ Icc c d))
    (hK : 0 ≤ K) (hle : ∀ᶠ N in atTop, ∀ x ∈ Icc (a N) (b N), ∀ w ∈ Icc c d,
      ‖F N x w‖ ≤ K * Real.exp (-κ * (N * ((x - x₀) ^ 2 + (w - w₀) ^ 2))))
    (hlim : ∀ s : ℝ × ℝ, Tendsto (fun N : ℕ =>
      F N (x₀ + s.1 * (Real.sqrt N)⁻¹) (w₀ + s.2 * (Real.sqrt N)⁻¹)) atTop (𝓝 (g s))) :
    Tendsto (fun N : ℕ => (N : ℂ) * ∫ x in a N..b N, ∫ w in c..d, F N x w) atTop
      (𝓝 (∫ s, g s)) := by
  set R : ℕ → Set (ℝ × ℝ) := fun N =>
    Ioc ((a N - x₀) * Real.sqrt N) ((b N - x₀) * Real.sqrt N) ×ˢ
      Ioc ((c - w₀) * Real.sqrt N) ((d - w₀) * Real.sqrt N) with hR
  set G : ℕ → ℝ × ℝ → ℂ := fun N =>
    (R N).indicator fun s => F N (x₀ + s.1 * (Real.sqrt N)⁻¹) (w₀ + s.2 * (Real.sqrt N)⁻¹) with hG
  have hmem : ∀ {N : ℕ}, 0 < N → ∀ {u l r v : ℝ}, v ∈ Icc ((l - u) * Real.sqrt N)
    ((r - u) * Real.sqrt N) →
      u + v * (Real.sqrt N)⁻¹ ∈ Icc l r := by
    intro N hN u l r v hv
    have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 (Nat.cast_pos.2 hN)
    have h1 := (le_div_iff₀ hs).2 hv.1
    have h2 := (div_le_iff₀ hs).2 hv.2
    rw [div_eq_mul_inv] at h1 h2
    constructor <;> linarith
  have heq : ∀ᶠ N in atTop, ∫ s, G N s = (N : ℂ) * ∫ x in a N..b N, ∫ w in c..d, F N x w := by
    filter_upwards [eventually_gt_atTop 0, hab, hF] with N hN hN' hFN
    have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 (Nat.cast_pos.2 hN)
    set r := (Real.sqrt N)⁻¹ with hr
    have hr0 : 0 < r := inv_pos.2 hs
    set A' := (a N - x₀) * Real.sqrt N
    set B' := (b N - x₀) * Real.sqrt N
    set C' := (c - w₀) * Real.sqrt N
    set D' := (d - w₀) * Real.sqrt N
    have hAB : A' ≤ B' := mul_le_mul_of_nonneg_right (by linarith) hs.le
    have hCD : C' ≤ D' := mul_le_mul_of_nonneg_right (by linarith) hs.le
    have hcont : ContinuousOn (fun s : ℝ × ℝ => F N (x₀ + s.1 * r) (w₀ + s.2 * r))
        (Icc A' B' ×ˢ Icc C' D') :=
      hFN.comp (f := fun s : ℝ × ℝ => (x₀ + s.1 * r, w₀ + s.2 * r)) (by fun_prop)
        fun s hs' => ⟨hmem hN hs'.1, hmem hN hs'.2⟩
    have hint : IntegrableOn (fun s : ℝ × ℝ => F N (x₀ + s.1 * r) (w₀ + s.2 * r))
        (Ioc A' B' ×ˢ Ioc C' D') (volume.prod volume) :=
      (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    simp only [hG, hR]
    rw [integral_indicator (measurableSet_Ioc.prod measurableSet_Ioc), Measure.volume_eq_prod,
      setIntegral_prod _ hint]
    simp only [← intervalIntegral.integral_of_le hAB, ← intervalIntegral.integral_of_le hCD]
    have inner : ∀ x : ℝ, ∫ y in C'..D', F N x (w₀ + y * r) = r⁻¹ • ∫ w in c..d, F N x w := by
      intro x
      have := intervalIntegral.integral_comp_mul_add (a := C') (b := D') (F N x) hr0.ne' w₀
      rw [show r * C' + w₀ = c by simp only [C', hr]; field_simp; ring,
        show r * D' + w₀ = d by simp only [D', hr]; field_simp; ring] at this
      rw [← this]
      exact intervalIntegral.integral_congr fun y _ => by ring_nf
    simp only [inner, intervalIntegral.integral_smul]
    have := intervalIntegral.integral_comp_mul_add (a := A') (b := B')
      (fun x => ∫ w in c..d, F N x w) hr0.ne' x₀
    rw [show r * A' + x₀ = a N by simp only [A', hr]; field_simp; ring,
      show r * B' + x₀ = b N by simp only [B', hr]; field_simp; ring] at this
    rw [show (∫ x in A'..B', ∫ w in c..d, F N (x₀ + x * r) w) =
      ∫ x in A'..B', ∫ w in c..d, F N (r * x + x₀) w from
        intervalIntegral.integral_congr fun x _ => by ring_nf, this, smul_smul,
      real_smul, hr, inv_inv, Real.mul_self_sqrt (Nat.cast_nonneg N), ofReal_natCast]
  refine Tendsto.congr' heq ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (fun s => K * (Real.exp (-κ * s.1 ^ 2) * Real.exp (-κ * s.2 ^ 2))) ?_ ?_ ?_ ?_
  · filter_upwards [eventually_gt_atTop 0, hF] with N hN hFN
    refine (aestronglyMeasurable_indicator_iff (measurableSet_Ioc.prod measurableSet_Ioc)).2 ?_
    refine ((hFN.comp (f := fun s : ℝ × ℝ =>
      (x₀ + s.1 * (Real.sqrt N)⁻¹, w₀ + s.2 * (Real.sqrt N)⁻¹)) (by fun_prop)
        fun s hs' => ⟨hmem hN hs'.1, hmem hN hs'.2⟩).mono
          (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).aestronglyMeasurable
            (measurableSet_Ioc.prod measurableSet_Ioc)
  · filter_upwards [eventually_gt_atTop 0, hle] with N hN hN'
    refine Eventually.of_forall fun s => ?_
    simp only [hG]
    by_cases hs : s ∈ R N
    · rw [indicator_of_mem hs]
      refine (hN' _ (hmem hN (Ioc_subset_Icc_self hs.1)) _
        (hmem hN (Ioc_subset_Icc_self hs.2))).trans (le_of_eq ?_)
      have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
      rw [← Real.exp_add, add_sub_cancel_left, add_sub_cancel_left, mul_pow, mul_pow, inv_pow,
        Real.sq_sqrt hN0.le]
      field_simp
      ring_nf
    · rw [indicator_of_notMem hs, norm_zero]
      positivity
  · exact ((integrable_exp_neg_mul_sq hκ).mul_prod (integrable_exp_neg_mul_sq hκ)).const_mul _
  · refine Eventually.of_forall fun s => (hlim s).congr' ?_
    filter_upwards [hab,
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      ((|s.1| + |s.2| + 1) / δ)] with N hN hbig
    rw [Function.comp_apply, div_le_iff₀ hδ] at hbig
    have hn := Real.sqrt_nonneg (N : ℝ)
    have e1 := mul_le_mul_of_nonneg_right (show a N - x₀ ≤ -δ by linarith) hn
    have e2 := mul_le_mul_of_nonneg_right (show δ ≤ b N - x₀ by linarith) hn
    have e3 := mul_le_mul_of_nonneg_right (show c - w₀ ≤ -δ by linarith) hn
    have e4 := mul_le_mul_of_nonneg_right (show δ ≤ d - w₀ by linarith) hn
    simp only [hG]
    rw [indicator_of_mem]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      linarith [le_abs_self s.1, neg_abs_le s.1, le_abs_self s.2, neg_abs_le s.2,
        abs_nonneg s.1, abs_nonneg s.2]

end Complex

end
