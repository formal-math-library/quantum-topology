/-
The composition of two kernels of round forms over a seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.Glasser
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Composing round kernels over a seam

The round form at the height `t` over a point `a` of the seam is an affine expression in `a` times
`K t a = (‖a‖ ^ 2 + t ^ 2) ^ (-(m + 1) / 2)`, `m` the dimension of the seam.  The integral over
the seam of a product of two of these is computed by writing each power as an integral of
Gaussians: against `K t a * K s (c - a)` an affine map `Φ` has the integral
`κ * K (t + s) c * (Φ 0 / t + Φ c / s)`.  For the products of round forms this is the round form at
`(c, t + s)`.

## Main definitions

* `QuantisationTheory.BVBFV.CrossPropagator.seamKernel`: the kernel.
* `QuantisationTheory.BVBFV.CrossPropagator.compositionConstant`: the constant `κ`.

## Main results

* `QuantisationTheory.BVBFV.CrossPropagator.integral_seamKernel_mul`
* `QuantisationTheory.BVBFV.CrossPropagator.integral_seamKernel_mul_smul`
* `QuantisationTheory.BVBFV.CrossPropagator.integral_seamKernel_mul_affine`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Real

noncomputable section

namespace QuantisationTheory.BVBFV.CrossPropagator

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable (V) in
/-- Half of one more than the dimension of the seam. -/
def halfDegree : ℝ :=
  ((finrank ℝ V : ℝ) + 1) / 2

/-- The kernel of a round form at the height `t` over a point of the seam. -/
def seamKernel (t : ℝ) (a : V) : ℝ :=
  (‖a‖ ^ 2 + t ^ 2) ^ (-halfDegree V)

variable (V) in
/-- The constant of the composition. -/
def compositionConstant : ℝ :=
  π ^ halfDegree V / Gamma (halfDegree V)

variable (V) in
omit [FiniteDimensional ℝ V] in
/-- Half of one more than the dimension is positive. -/
theorem halfDegree_pos : 0 < halfDegree V := by
  unfold halfDegree
  positivity

omit [FiniteDimensional ℝ V] in
/-- The kernel is positive. -/
theorem seamKernel_pos {t : ℝ} (ht : 0 < t) (a : V) : 0 < seamKernel t a :=
  rpow_pos_of_pos (by positivity) _

omit [FiniteDimensional ℝ V] in
/-- The kernel is continuous. -/
theorem continuous_seamKernel {t : ℝ} (ht : 0 < t) : Continuous fun a : V => seamKernel t a :=
  Continuous.rpow_const (by fun_prop) fun a => Or.inl (by positivity)

omit [FiniteDimensional ℝ V] in
/-- The kernel is at most its value over the origin. -/
theorem seamKernel_le {t : ℝ} (ht : 0 < t) (a : V) : seamKernel t a ≤ seamKernel t (0 : V) :=
  rpow_le_rpow_of_nonpos (by simp; positivity) (by simp)
    (neg_nonpos.2 (halfDegree_pos V).le)

omit [FiniteDimensional ℝ V] in
/-- The distance to the origin times the kernel is bounded. -/
theorem norm_mul_seamKernel_le {t : ℝ} (ht : 0 < t) (a : V) :
    ‖a‖ * seamKernel t a ≤ (t ^ 2) ^ (1 / 2 - halfDegree V) := by
  have hX : 0 < ‖a‖ ^ 2 + t ^ 2 := by positivity
  have ha : ‖a‖ ≤ (‖a‖ ^ 2 + t ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← sqrt_eq_rpow]
    exact le_sqrt_of_sq_le (by simp [sq_nonneg])
  calc ‖a‖ * seamKernel t a ≤ (‖a‖ ^ 2 + t ^ 2) ^ (1 / 2 : ℝ) * seamKernel t a :=
        mul_le_mul_of_nonneg_right ha (seamKernel_pos ht a).le
    _ = (‖a‖ ^ 2 + t ^ 2) ^ (1 / 2 - halfDegree V) := by
        rw [seamKernel, ← rpow_add hX, ← sub_eq_add_neg]
    _ ≤ (t ^ 2) ^ (1 / 2 - halfDegree V) :=
        rpow_le_rpow_of_nonpos (by positivity) (by simp) (by
          unfold halfDegree
          have : (0 : ℝ) ≤ (finrank ℝ V : ℝ) := Nat.cast_nonneg _
          linarith)

variable [MeasurableSpace V] [BorelSpace V]

/-- The kernel is integrable over the seam. -/
theorem integrable_seamKernel {t : ℝ} (ht : 0 < t) : Integrable fun a : V => seamKernel t a := by
  have hμ : 0 < min 1 (t ^ 2) := lt_min one_pos (by positivity)
  have h := (integrable_rpow_neg_one_add_norm_sq (E := V) (μ := volume)
    (r := (finrank ℝ V : ℝ) + 1) (lt_add_one _)).const_mul (min 1 (t ^ 2) ^ (-halfDegree V))
  refine h.mono' (continuous_seamKernel ht).aestronglyMeasurable (ae_of_all _ fun a => ?_)
  rw [norm_of_nonneg (seamKernel_pos ht a).le, neg_div, ← halfDegree, seamKernel,
    ← mul_rpow hμ.le (by positivity)]
  refine rpow_le_rpow_of_nonpos (by positivity) ?_ (neg_nonpos.2 (halfDegree_pos V).le)
  nlinarith [min_le_left 1 (t ^ 2), min_le_right 1 (t ^ 2), sq_nonneg ‖a‖]

/-- A product of two kernels is integrable. -/
theorem integrable_seamKernel_mul {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (c : V) :
    Integrable fun a : V => seamKernel t a * seamKernel s (c - a) := by
  refine ((integrable_seamKernel ht).mul_const (seamKernel s (0 : V))).mono'
    ((continuous_seamKernel ht).mul
      ((continuous_seamKernel hs).comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    (ae_of_all _ fun a => ?_)
  rw [norm_of_nonneg (mul_nonneg (seamKernel_pos ht a).le (seamKernel_pos hs _).le)]
  exact mul_le_mul_of_nonneg_left (seamKernel_le hs _) (seamKernel_pos ht a).le

/-- A product of two kernels times the point is integrable. -/
theorem integrable_seamKernel_mul_smul {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (c : V) :
    Integrable fun a : V => (seamKernel t a * seamKernel s (c - a)) • a := by
  have h := ((integrable_seamKernel hs).comp_sub_left c).const_mul
    ((t ^ 2) ^ (1 / 2 - halfDegree V))
  refine h.mono' (((continuous_seamKernel ht).mul
      ((continuous_seamKernel hs).comp (continuous_const.sub continuous_id))).smul
        continuous_id).aestronglyMeasurable (ae_of_all _ fun a => ?_)
  rw [norm_smul, norm_of_nonneg (mul_nonneg (seamKernel_pos ht a).le (seamKernel_pos hs _).le),
    mul_comm (seamKernel t a * _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (norm_mul_seamKernel_le ht a) (seamKernel_pos hs _).le

/-! ### The Gaussian integrals over the seam -/

/-- The Gaussian which represents a product of two kernels at the parameters `r`. -/
def seamGaussian (t s : ℝ) (c a : V) (r : ℝ × ℝ) : ℝ :=
  r.1 ^ (halfDegree V - 1) * exp (-((‖a‖ ^ 2 + t ^ 2) * r.1)) *
    (r.2 ^ (halfDegree V - 1) * exp (-((‖c - a‖ ^ 2 + s ^ 2) * r.2)))

/-- Its integral over the seam. -/
def gaussianMass (t s : ℝ) (c : V) (r : ℝ × ℝ) : ℝ :=
  r.1 ^ (halfDegree V - 1) * r.2 ^ (halfDegree V - 1) *
    (π / (r.1 + r.2)) ^ ((finrank ℝ V : ℝ) / 2) *
      exp (-(r.1 * r.2 / (r.1 + r.2) * ‖c‖ ^ 2 + r.1 * t ^ 2 + r.2 * s ^ 2))

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
/-- The Gaussian completed to a square. -/
theorem seamGaussian_eq {r : ℝ × ℝ} (hr : r.1 + r.2 ≠ 0) (t s : ℝ) (c a : V) :
    seamGaussian t s c a r = r.1 ^ (halfDegree V - 1) * r.2 ^ (halfDegree V - 1) *
      exp (-(r.1 * r.2 / (r.1 + r.2) * ‖c‖ ^ 2 + r.1 * t ^ 2 + r.2 * s ^ 2)) *
        exp (-(r.1 + r.2) * ‖a - (r.2 / (r.1 + r.2)) • c‖ ^ 2) := by
  rw [seamGaussian, mul_mul_mul_comm, ← exp_add, mul_assoc _ (exp _) (exp _), ← exp_add]
  congr 2
  rw [norm_sub_sq_real c a, norm_sub_sq_real a, inner_smul_right, real_inner_comm a c, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp
  ring

/-- The integral of a Gaussian over the seam, and of the Gaussian times the point. -/
theorem integral_gaussian_smul_shift {σ : ℝ} (hσ : 0 < σ) (b : V) :
    (∫ a : V, exp (-σ * ‖a - b‖ ^ 2)) = (π / σ) ^ ((finrank ℝ V : ℝ) / 2) ∧
      (Integrable (fun a : V => exp (-σ * ‖a - b‖ ^ 2) • a) →
        ∫ a : V, exp (-σ * ‖a - b‖ ^ 2) • a =
          (π / σ) ^ ((finrank ℝ V : ℝ) / 2) • b) := by
  have hmass := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := V) hσ
  refine ⟨(integral_sub_right_eq_self (fun a : V => exp (-σ * ‖a‖ ^ 2)) b).trans hmass,
    fun h => ?_⟩
  have h' : Integrable fun a : V => exp (-σ * ‖a‖ ^ 2) • (a + b) := by
    simpa using h.comp_add_right b
  have he : Integrable fun a : V => exp (-σ * ‖a‖ ^ 2) :=
    Integrable.of_integral_ne_zero (by rw [hmass]; positivity)
  have he' : Integrable fun a : V => exp (-σ * ‖a‖ ^ 2) • a :=
    (h'.sub (he.smul_const b)).congr (ae_of_all _ fun a => by simp [smul_add])
  have hodd : ∫ a : V, exp (-σ * ‖a‖ ^ 2) • a = 0 := by
    have h2 := integral_neg_eq_self (fun a : V => exp (-σ * ‖a‖ ^ 2) • a) volume
    simp only [norm_neg, smul_neg, integral_neg] at h2
    set x := ∫ a : V, exp (-σ * ‖a‖ ^ 2) • a
    refine (smul_eq_zero.1 (show (2 : ℝ) • x = 0 from ?_)).resolve_left two_ne_zero
    rw [two_smul]
    nth_rewrite 1 [← h2]
    exact neg_add_cancel x
  rw [← integral_add_right_eq_self _ b]
  simp only [add_sub_cancel_right, smul_add]
  rw [integral_add he' (he.smul_const b), hodd, integral_smul_const, hmass, zero_add]

/-- The half-line squared. -/
def parameterMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))

/-- Almost every parameter has two positive entries. -/
theorem ae_pos_parameterMeasure : ∀ᵐ r ∂parameterMeasure, 0 < r.1 ∧ 0 < r.2 := by
  rw [parameterMeasure, Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
/-- A Gaussian is nonnegative. -/
theorem seamGaussian_nonneg {r : ℝ × ℝ} (h₁ : 0 < r.1) (h₂ : 0 < r.2) (t s : ℝ) (c a : V) :
    0 ≤ seamGaussian t s c a r := by
  unfold seamGaussian
  positivity

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
/-- A product of two kernels is an integral of Gaussians, which is absolutely convergent. -/
theorem integrable_and_integral_seamGaussian {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (c a : V) :
    Integrable (seamGaussian t s c a) parameterMeasure ∧
      ∫ r, seamGaussian t s c a r ∂parameterMeasure =
        Gamma (halfDegree V) ^ 2 * (seamKernel t a * seamKernel s (c - a)) := by
  have hp := halfDegree_pos V
  have key : ∀ {x : ℝ}, 0 < x → IntegrableOn
      (fun r => r ^ (halfDegree V - 1) * exp (-(x * r))) (Ioi 0) ∧
      ∫ r in Ioi 0, r ^ (halfDegree V - 1) * exp (-(x * r)) =
        Gamma (halfDegree V) * x ^ (-halfDegree V) := fun {x} hx => by
    have h := integral_rpow_mul_exp_neg_mul_Ioi hp hx
    refine ⟨Integrable.of_integral_ne_zero ?_, ?_⟩
    · rw [h]
      exact mul_ne_zero (by positivity) (Gamma_pos_of_pos hp).ne'
    · rw [h, one_div, inv_rpow hx.le, ← rpow_neg hx.le, mul_comm]
  obtain ⟨hi₁, hv₁⟩ := key (show 0 < ‖a‖ ^ 2 + t ^ 2 by positivity)
  obtain ⟨hi₂, hv₂⟩ := key (show 0 < ‖c - a‖ ^ 2 + s ^ 2 by positivity)
  refine ⟨hi₁.mul_prod hi₂, ?_⟩
  rw [parameterMeasure]
  refine (integral_prod_mul (fun x : ℝ => x ^ (halfDegree V - 1) * exp (-((‖a‖ ^ 2 + t ^ 2) * x)))
    (fun x : ℝ => x ^ (halfDegree V - 1) * exp (-((‖c - a‖ ^ 2 + s ^ 2) * x)))).trans ?_
  rw [hv₁, hv₂, seamKernel, seamKernel]
  ring

/-- The Gaussians, and the Gaussians times the point, are absolutely integrable jointly. -/
theorem integrable_uncurry_seamGaussian {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (c : V) :
    Integrable (fun q : V × ℝ × ℝ => seamGaussian t s c q.1 q.2)
        ((volume : Measure V).prod parameterMeasure) ∧
      Integrable (fun q : V × ℝ × ℝ => seamGaussian t s c q.1 q.2 • q.1)
        ((volume : Measure V).prod parameterMeasure) := by
  have hm : AEStronglyMeasurable (fun q : V × ℝ × ℝ => seamGaussian t s c q.1 q.2)
      ((volume : Measure V).prod parameterMeasure) := by
    unfold seamGaussian
    fun_prop
  have hnorm : ∀ a : V, ∫ r, ‖seamGaussian t s c a r‖ ∂parameterMeasure =
      Gamma (halfDegree V) ^ 2 * (seamKernel t a * seamKernel s (c - a)) := fun a => by
    rw [← (integrable_and_integral_seamGaussian ht hs c a).2]
    refine integral_congr_ae ?_
    filter_upwards [ae_pos_parameterMeasure] with r hr
    exact norm_of_nonneg (seamGaussian_nonneg hr.1 hr.2 t s c a)
  have : SFinite parameterMeasure := by unfold parameterMeasure; infer_instance
  refine ⟨(integrable_prod_iff hm).2
    ⟨ae_of_all _ fun a => (integrable_and_integral_seamGaussian ht hs c a).1, ?_⟩,
    (integrable_prod_iff (hm.smul continuous_fst.aestronglyMeasurable)).2
      ⟨ae_of_all _ fun a => ((integrable_and_integral_seamGaussian ht hs c a).1).smul_const a,
        ?_⟩⟩
  · simpa only [hnorm] using (integrable_seamKernel_mul ht hs c).const_mul _
  · have h := (integrable_seamKernel_mul_smul ht hs c).norm.const_mul (Gamma (halfDegree V) ^ 2)
    refine h.congr (ae_of_all _ fun a => ?_)
    simp only [Pi.smul_apply', norm_smul, integral_mul_const, hnorm,
      norm_of_nonneg (mul_nonneg (seamKernel_pos ht a).le (seamKernel_pos hs _).le)]
    ring

/-- The integrals over the seam as integrals over the parameters. -/
theorem integral_seamKernel_mul_eq_parameters {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (c : V) :
    Integrable (gaussianMass t s c) parameterMeasure ∧
      Gamma (halfDegree V) ^ 2 * ∫ a : V, seamKernel t a * seamKernel s (c - a) =
          ∫ r, gaussianMass t s c r ∂parameterMeasure ∧
      Gamma (halfDegree V) ^ 2 • ∫ a : V, (seamKernel t a * seamKernel s (c - a)) • a =
        (∫ r, r.2 / (r.1 + r.2) * gaussianMass t s c r ∂parameterMeasure) • c := by
  have : SFinite parameterMeasure := by unfold parameterMeasure; infer_instance
  obtain ⟨h₀, h₁⟩ := integrable_uncurry_seamGaussian ht hs c
  have hrule : ∀ᵐ r ∂parameterMeasure, Integrable (fun a => seamGaussian t s c a r • a) →
      (∫ a : V, seamGaussian t s c a r) = gaussianMass t s c r ∧
        ∫ a : V, seamGaussian t s c a r • a =
          (r.2 / (r.1 + r.2) * gaussianMass t s c r) • c := by
    filter_upwards [ae_pos_parameterMeasure] with r hr hint
    have hσ : 0 < r.1 + r.2 := add_pos hr.1 hr.2
    obtain ⟨hg₀, hg₁⟩ := integral_gaussian_smul_shift hσ ((r.2 / (r.1 + r.2)) • c)
    simp only [seamGaussian_eq hσ.ne'] at hint ⊢
    set C := r.1 ^ (halfDegree V - 1) * r.2 ^ (halfDegree V - 1) *
      exp (-(r.1 * r.2 / (r.1 + r.2) * ‖c‖ ^ 2 + r.1 * t ^ 2 + r.2 * s ^ 2)) with hC
    have hC0 : C ≠ 0 := mul_ne_zero
      (mul_ne_zero (rpow_pos_of_pos hr.1 _).ne' (rpow_pos_of_pos hr.2 _).ne') (exp_ne_zero _)
    refine ⟨?_, ?_⟩
    · rw [integral_const_mul, hg₀, hC, gaussianMass]
      ring
    · simp only [← smul_smul C] at hint ⊢
      rw [integral_smul, hg₁ ((integrable_smul_iff hC0 _).1 hint), smul_smul, smul_smul, hC,
        gaussianMass]
      congr 1
      ring
  have hae₀ : ∀ᵐ r ∂parameterMeasure, (∫ a : V, seamGaussian t s c a r) = gaussianMass t s c r := by
    filter_upwards [hrule, h₁.prod_left_ae] with r hr h
    exact (hr h).1
  have hae₁ : ∀ᵐ r ∂parameterMeasure, ∫ a : V, seamGaussian t s c a r • a =
      (r.2 / (r.1 + r.2) * gaussianMass t s c r) • c := by
    filter_upwards [hrule, h₁.prod_left_ae] with r hr h
    exact (hr h).2
  refine ⟨h₀.integral_prod_right.congr hae₀, ?_, ?_⟩
  · rw [← integral_congr_ae hae₀, ← integral_integral_swap h₀, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun a =>
      (integrable_and_integral_seamGaussian ht hs c a).2.symm)
  · rw [← integral_smul_const, ← integral_congr_ae hae₁, ← integral_integral_swap h₁,
      ← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    simp only [integral_smul_const, (integrable_and_integral_seamGaussian ht hs c a).2, smul_smul]

/-! ### The integral over the parameters -/

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
/-- The integrand after the substitutions `r₁ = r₂ y` and `r₂ = u (1 + y) / y`. -/
theorem gaussianMass_substituted {y u : ℝ} (hy : 0 < y) (hu : 0 < u) (t s : ℝ) (c : V) :
    (1 + y) / y * (u * ((1 + y) / y) * (u * ((1 + y) / y) /
        (u * ((1 + y) / y) * y + u * ((1 + y) / y)) *
      gaussianMass t s c (u * ((1 + y) / y) * y, u * ((1 + y) / y)))) =
      π ^ ((finrank ℝ V : ℝ) / 2) * u ^ ((finrank ℝ V : ℝ) / 2) *
        exp (-(u * (‖c‖ ^ 2 + t ^ 2 + s ^ 2))) *
          (y ^ (-(3 / 2) : ℝ) * exp (-(u * (t ^ 2 * y + s ^ 2 / y)))) := by
  set k := (1 + y) / y with hk
  have hk0 : 0 < k := div_pos (by linarith) hy
  have h1 : 0 < 1 + y := by linarith
  have hky : k * y = 1 + y := by rw [hk, div_mul_cancel₀ _ hy.ne']
  have hr1 : u * k * y = u * (1 + y) := by rw [mul_assoc, hky]
  have hsum : u * k * y + u * k = u * k * (1 + y) := by ring
  have hfrac : u * k / (u * k * (1 + y)) = (1 + y)⁻¹ := by field_simp
  have hexp : -(u * (1 + y) * (u * k) / (u * k * (1 + y)) * ‖c‖ ^ 2 + u * (1 + y) * t ^ 2 +
      u * k * s ^ 2) = -(u * (‖c‖ ^ 2 + t ^ 2 + s ^ 2)) + -(u * (t ^ 2 * y + s ^ 2 / y)) := by
    rw [hk]
    field_simp
    ring
  have hmass : gaussianMass t s c (u * k * y, u * k) =
      (u * (1 + y)) ^ (halfDegree V - 1) * (u * k) ^ (halfDegree V - 1) *
        (π / (u * k * (1 + y))) ^ ((finrank ℝ V : ℝ) / 2) *
        (exp (-(u * (‖c‖ ^ 2 + t ^ 2 + s ^ 2))) * exp (-(u * (t ^ 2 * y + s ^ 2 / y)))) := by
    simp only [gaussianMass]
    rw [hsum, hr1, hexp, exp_add]
  have hscalar : k * (u * k * ((1 + y)⁻¹ * ((u * (1 + y)) ^ (halfDegree V - 1) *
      (u * k) ^ (halfDegree V - 1) * (π / (u * k * (1 + y))) ^ ((finrank ℝ V : ℝ) / 2)))) =
      π ^ ((finrank ℝ V : ℝ) / 2) * u ^ ((finrank ℝ V : ℝ) / 2) * y ^ (-(3 / 2) : ℝ) := by
    have hlk : log k = log (1 + y) - log y := by rw [hk, log_div h1.ne' hy.ne']
    rw [← Real.exp_log (show 0 < k * (u * k * ((1 + y)⁻¹ * ((u * (1 + y)) ^ (halfDegree V - 1) *
        (u * k) ^ (halfDegree V - 1) * (π / (u * k * (1 + y))) ^ ((finrank ℝ V : ℝ) / 2)))) by
      positivity), ← Real.exp_log (show 0 < π ^ ((finrank ℝ V : ℝ) / 2) *
        u ^ ((finrank ℝ V : ℝ) / 2) * y ^ (-(3 / 2) : ℝ) by positivity)]
    congr 1
    simp (disch := positivity) only [log_mul, log_div, log_inv, log_rpow]
    rw [hlk, halfDegree]
    ring
  rw [hmass, hsum, hfrac]
  linear_combination (exp (-(u * (‖c‖ ^ 2 + t ^ 2 + s ^ 2))) *
    exp (-(u * (t ^ 2 * y + s ^ 2 / y)))) * hscalar

/-- The integral over `y` after the substitutions. -/
theorem integral_rpow_mul_exp_inv {t s u : ℝ} (ht : 0 < t) (hs : 0 < s) (hu : 0 < u) :
    ∫ y in Ioi 0, y ^ (-(3 / 2) : ℝ) * exp (-(u * (t ^ 2 * y + s ^ 2 / y))) =
      √π / (s * √u) * exp (-(u * (2 * (t * s)))) := by
  rw [← integral_comp_rpow_Ioi_of_pos (p := 2) two_pos]
  have hg := integral_glasser (a := t * √u) (b := s * √u) (by positivity) (by positivity)
  rw [show exp (-(u * (2 * (t * s)))) = exp (-(2 * (t * √u * (s * √u)))) by
    congr 1; linear_combination (2 * t * s) * (mul_self_sqrt hu.le).symm.symm]
  rw [show √π / (s * √u) * exp (-(2 * (t * √u * (s * √u)))) =
      2 / (s * √u) * (√π / 2 * exp (-(2 * (t * √u * (s * √u))))) by ring, ← hg,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
  have hy : (x ^ (2 : ℝ)) ^ (-(3 / 2) : ℝ) = (x ^ 3)⁻¹ := by
    rw [← rpow_mul hx.le, show (2 : ℝ) * -(3 / 2) = -((3 : ℕ) : ℝ) by norm_num, rpow_neg hx.le,
      rpow_natCast]
  have he : -((t * √u) ^ 2 * x ^ 2 + (s * √u) ^ 2 / x ^ 2) =
      -(u * (t ^ 2 * x ^ 2 + s ^ 2 / x ^ 2)) := by
    rw [mul_pow, mul_pow, sq_sqrt hu.le]
    ring
  rw [hy]
  simp only [smul_eq_mul, show (2 : ℝ) - 1 = 1 by norm_num, rpow_one, rpow_two, he]
  field_simp

/-- The weighted integral over the parameters. -/
theorem integral_weight_gaussianMass {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (c : V) :
    Integrable (fun r : ℝ × ℝ => r.2 / (r.1 + r.2) * gaussianMass t s c r) parameterMeasure ∧
      ∫ r, r.2 / (r.1 + r.2) * gaussianMass t s c r ∂parameterMeasure =
        π ^ halfDegree V * Gamma (halfDegree V) / s * seamKernel (t + s) c := by
  set μ := (volume : Measure ℝ).restrict (Ioi 0) with hμ
  set F : ℝ → ℝ → ℝ := fun x r => r / (x + r) * gaussianMass t s c (x, r) with hF
  have hFi : Integrable (fun q : ℝ × ℝ => F q.1 q.2) (μ.prod μ) := by
    refine ((integral_seamKernel_mul_eq_parameters ht hs c).1).mono'
      (by simp only [hF, gaussianMass]; fun_prop) ?_
    filter_upwards [ae_pos_parameterMeasure] with r hr
    have h0 : 0 ≤ gaussianMass t s c r := by
      obtain ⟨h₁, h₂⟩ := hr
      unfold gaussianMass
      positivity
    have hw : r.2 / (r.1 + r.2) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hr.2.le (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    rw [norm_of_nonneg (mul_nonneg hw.1 h0)]
    exact mul_le_of_le_one_left h0 hw.2
  refine ⟨hFi, ?_⟩
  have hpos : ∀ᵐ r ∂μ, 0 < r := ae_restrict_mem measurableSet_Ioi
  -- First the substitution `x = r y` for fixed `r`.
  set F₁ : ℝ → ℝ → ℝ := fun y r => r * F (r * y) r with hF₁
  have hF₁i : Integrable (fun q : ℝ × ℝ => F₁ q.1 q.2) (μ.prod μ) := by
    refine (integrable_prod_iff' (by simp only [hF₁, hF, gaussianMass]; fun_prop)).2 ⟨?_, ?_⟩
    · filter_upwards [hFi.prod_left_ae, hpos] with r h hr
      refine Integrable.const_mul ?_ r
      exact (integrableOn_Ioi_comp_mul_left_iff (fun x => F x r) 0 hr).2 (by rwa [mul_zero])
    · refine hFi.norm.integral_prod_right.congr ?_
      filter_upwards [hpos] with r hr
      simp only [hF₁, norm_mul, norm_of_nonneg hr.le, integral_const_mul]
      rw [hμ, integral_comp_mul_left_Ioi (fun x => ‖F x r‖) 0 hr, mul_zero, smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  have hstep₁ : ∫ q, F q.1 q.2 ∂μ.prod μ = ∫ q, F₁ q.1 q.2 ∂μ.prod μ := by
    rw [integral_prod_symm _ hFi, integral_prod_symm _ hF₁i]
    refine integral_congr_ae ?_
    filter_upwards [hpos] with r hr
    simp only [hF₁, integral_const_mul]
    rw [hμ, integral_comp_mul_left_Ioi (fun x => F x r) 0 hr, mul_zero, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hr.ne', one_mul]
  -- Then the substitution `r = u (1 + y) / y` for fixed `y`.
  set H : ℝ → ℝ → ℝ := fun y u => (1 + y) / y * F₁ y (u * ((1 + y) / y)) with hH
  have hHi : Integrable (fun q : ℝ × ℝ => H q.1 q.2) (μ.prod μ) := by
    refine (integrable_prod_iff (by simp only [hH, hF₁, hF, gaussianMass]; fun_prop)).2 ⟨?_, ?_⟩
    · filter_upwards [hF₁i.prod_right_ae, hpos] with y h hy
      refine Integrable.const_mul ?_ ((1 + y) / y)
      exact (integrableOn_Ioi_comp_mul_right_iff (F₁ y) 0 (by positivity)).2 (by rwa [zero_mul])
    · refine hF₁i.norm.integral_prod_left.congr ?_
      filter_upwards [hpos] with y hy
      have hk : 0 < (1 + y) / y := by positivity
      simp only [hH, norm_mul, norm_of_nonneg hk.le, integral_const_mul]
      rw [hμ, integral_comp_mul_right_Ioi (fun r => ‖F₁ y r‖) 0 hk, zero_mul, smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul]
  have hstep₂ : ∫ q, F₁ q.1 q.2 ∂μ.prod μ = ∫ u, ∫ y, H y u ∂μ ∂μ := by
    rw [← integral_prod_symm _ hHi, integral_prod _ hF₁i, integral_prod _ hHi]
    refine integral_congr_ae ?_
    filter_upwards [hpos] with y hy
    have hk : 0 < (1 + y) / y := by positivity
    simp only [hH, integral_const_mul]
    rw [hμ, integral_comp_mul_right_Ioi (F₁ y) 0 hk, zero_mul, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hk.ne', one_mul]
  have hinner : ∀ᵐ u ∂μ, ∫ y, H y u ∂μ = π ^ halfDegree V / s *
      (u ^ (halfDegree V - 1) * exp (-((‖c‖ ^ 2 + (t + s) ^ 2) * u))) := by
    filter_upwards [hpos] with u hu
    have h : ∀ᵐ y ∂μ, H y u = π ^ ((finrank ℝ V : ℝ) / 2) * u ^ ((finrank ℝ V : ℝ) / 2) *
        exp (-(u * (‖c‖ ^ 2 + t ^ 2 + s ^ 2))) *
          (y ^ (-(3 / 2) : ℝ) * exp (-(u * (t ^ 2 * y + s ^ 2 / y)))) := by
      filter_upwards [hpos] with y hy
      simp only [hH, hF₁, hF]
      exact gaussianMass_substituted hy hu t s c
    rw [integral_congr_ae h, integral_const_mul, hμ, integral_rpow_mul_exp_inv ht hs hu]
    have hπ : π ^ halfDegree V = π ^ ((finrank ℝ V : ℝ) / 2) * √π := by
      rw [sqrt_eq_rpow, ← rpow_add pi_pos, halfDegree, add_div]
    have hu' : u ^ (halfDegree V - 1) = u ^ ((finrank ℝ V : ℝ) / 2) / √u := by
      rw [sqrt_eq_rpow, ← rpow_sub hu, halfDegree]
      ring_nf
    rw [show exp (-((‖c‖ ^ 2 + (t + s) ^ 2) * u)) = exp (-(u * (‖c‖ ^ 2 + t ^ 2 + s ^ 2))) *
      exp (-(u * (2 * (t * s)))) by rw [← exp_add]; ring_nf, hπ, hu']
    field_simp
  calc ∫ r, r.2 / (r.1 + r.2) * gaussianMass t s c r ∂parameterMeasure
      = ∫ u, ∫ y, H y u ∂μ ∂μ := hstep₁.trans hstep₂
    _ = ∫ u in Ioi 0, π ^ halfDegree V / s *
          (u ^ (halfDegree V - 1) * exp (-((‖c‖ ^ 2 + (t + s) ^ 2) * u))) :=
        integral_congr_ae hinner
    _ = _ := by
        have hX : 0 < ‖c‖ ^ 2 + (t + s) ^ 2 := by positivity
        rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_Ioi (halfDegree_pos V) hX, one_div,
          inv_rpow hX.le, ← rpow_neg hX.le, seamKernel]
        ring

/-! ### The composition -/

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
/-- Exchanging the parameters exchanges the heights. -/
theorem gaussianMass_swap (t s : ℝ) (c : V) (r : ℝ × ℝ) :
    gaussianMass s t c r.swap = gaussianMass t s c r := by
  simp only [gaussianMass, Prod.fst_swap, Prod.snd_swap, add_comm r.2 r.1]
  ring_nf

/-- **The mass of the product of two kernels.** -/
theorem integral_seamKernel_mul {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (c : V) :
    ∫ a : V, seamKernel t a * seamKernel s (c - a) =
      compositionConstant V * seamKernel (t + s) c * (1 / t + 1 / s) := by
  obtain ⟨-, h, -⟩ := integral_seamKernel_mul_eq_parameters ht hs c
  obtain ⟨hi₁, hv₁⟩ := integral_weight_gaussianMass ht hs c
  obtain ⟨hi₂, hv₂⟩ := integral_weight_gaussianMass hs ht c
  have hswap : MeasurePreserving Prod.swap parameterMeasure parameterMeasure :=
    Measure.measurePreserving_swap
  have hi₂' := hswap.integrable_comp_of_integrable hi₂
  have hv₂' := hv₂
  rw [parameterMeasure, ← integral_prod_swap, ← parameterMeasure] at hv₂'
  have hsum : ∫ r, gaussianMass t s c r ∂parameterMeasure =
      π ^ halfDegree V * Gamma (halfDegree V) / s * seamKernel (t + s) c +
        π ^ halfDegree V * Gamma (halfDegree V) / t * seamKernel (s + t) c := by
    have hi₂'' : Integrable (fun z : ℝ × ℝ => z.swap.2 / (z.swap.1 + z.swap.2) *
        gaussianMass s t c z.swap) parameterMeasure := hi₂'
    rw [← hv₁, ← hv₂', ← integral_add hi₁ hi₂'']
    refine integral_congr_ae ?_
    filter_upwards [ae_pos_parameterMeasure] with r hr
    have : r.1 + r.2 ≠ 0 := (add_pos hr.1 hr.2).ne'
    simp only [gaussianMass_swap, Prod.fst_swap, Prod.snd_swap, add_comm r.2 r.1]
    field_simp
    ring
  rw [hsum, add_comm s t] at h
  have hΓ := (Gamma_pos_of_pos (halfDegree_pos V)).ne'
  refine mul_left_cancel₀ (pow_ne_zero 2 hΓ) (h.trans ?_)
  rw [compositionConstant]
  field_simp
  ring

/-- **The first moment of the product of two kernels.** -/
theorem integral_seamKernel_mul_smul {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (c : V) :
    ∫ a : V, (seamKernel t a * seamKernel s (c - a)) • a =
      (compositionConstant V * seamKernel (t + s) c / s) • c := by
  obtain ⟨-, -, h⟩ := integral_seamKernel_mul_eq_parameters ht hs c
  rw [(integral_weight_gaussianMass ht hs c).2] at h
  refine smul_right_injective V (pow_ne_zero 2 (Gamma_pos_of_pos (halfDegree_pos V)).ne')
    (h.trans ?_)
  simp only [smul_smul, compositionConstant]
  congr 1
  have := (Gamma_pos_of_pos (halfDegree_pos V)).ne'
  field_simp

/-- **The composition against an affine map**: only the ends `0` and `c` are seen. -/
theorem integral_seamKernel_mul_affine {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (c : V) (Φ : V →ᴬ[ℝ] F) :
    Integrable (fun a : V => (seamKernel t a * seamKernel s (c - a)) • Φ a) ∧
      ∫ a : V, (seamKernel t a * seamKernel s (c - a)) • Φ a =
        (compositionConstant V * seamKernel (t + s) c) • ((1 / t) • Φ 0 + (1 / s) • Φ c) := by
  set w : V → ℝ := fun a => seamKernel t a * seamKernel s (c - a)
  have hΦ : ∀ a, Φ a = Φ 0 + Φ.contLinear a := fun a => by
    rw [add_comm]
    simpa using Φ.decomp ▸ congrFun Φ.decomp a
  have h₀ := (integrable_seamKernel_mul ht hs c).smul_const (Φ 0)
  have h₁ := Φ.contLinear.integrable_comp (integrable_seamKernel_mul_smul ht hs c)
  have hsplit : ∀ a, w a • Φ a = w a • Φ 0 + Φ.contLinear (w a • a) := fun a => by
    rw [hΦ a, smul_add, map_smul]
  refine ⟨(h₀.add h₁).congr (ae_of_all _ fun a => (hsplit a).symm), ?_⟩
  rw [integral_congr_ae (ae_of_all _ hsplit), integral_add h₀ h₁, integral_smul_const,
    Φ.contLinear.integral_comp_comm (integrable_seamKernel_mul_smul ht hs c),
    integral_seamKernel_mul ht hs c, integral_seamKernel_mul_smul ht hs c, map_smul, hΦ c]
  module

end QuantisationTheory.BVBFV.CrossPropagator
