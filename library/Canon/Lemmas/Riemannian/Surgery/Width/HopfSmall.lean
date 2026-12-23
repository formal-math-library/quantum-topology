/-
A Cauchy estimate in `L¹` for a function whose `∂̄`-derivative is a small `∂`-derivative.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Wirtinger
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Smallness of a Hopf differential

If `∂̄F = ∂h + k` weakly on a large disc with `h`, `k` small in `L¹`, and `F` varies little in
`L¹` under small translations, then `F` is small in `L¹` on the unit disc: smoothing with the
kernel `φ_r = ∂̄(z̄ / (π (r² + |z|²)))` turns `F` into a Cauchy integral which costs `log (1/r)`
on `h`, and the cut-off is put at the one of `n` dyadic radii that carries little of `F`.

## Main definitions

* `Riemannian.Width.cauchyKernel`, `smoothingKernel`: the kernel and its `∂̄`-derivative.

## Main results

* `Riemannian.Width.exists_hopf_estimate`: the estimate.
-/

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContDiff Real
open StableMappingClass.Moduli

noncomputable section

namespace Riemannian.Width

/-- The smoothed Cauchy kernel `z̄ / (π (r² + |z|²))`. -/
def cauchyKernel (r : ℝ) (z : ℂ) : ℂ :=
  conj z / ((π * (r ^ 2 + ‖z‖ ^ 2) : ℝ) : ℂ)

/-- Its `∂̄`-derivative `r² / (π (r² + |z|²)²)`, a probability density. -/
def smoothingKernel (r : ℝ) (z : ℂ) : ℝ :=
  r ^ 2 / (π * (r ^ 2 + ‖z‖ ^ 2) ^ 2)

variable {r : ℝ}

/-- The kernel is smooth, with the stated Wirtinger derivatives. -/
theorem wirtinger_cauchyKernel (hr : 0 < r) (z : ℂ) :
    ContDiff ℝ ∞ (cauchyKernel r) ∧
      wirtinger (cauchyKernel r) z = -(conj z) ^ 2 / ((π * (r ^ 2 + ‖z‖ ^ 2) ^ 2 : ℝ) : ℂ) ∧
      wirtingerBar (cauchyKernel r) z = (smoothingKernel r z : ℂ) := by
  have hd : ∀ w : ℂ, (π * (r ^ 2 + ‖w‖ ^ 2) : ℝ) ≠ 0 := fun w => by positivity
  have hsq : ContDiff ℝ ∞ fun w : ℂ => (π * (r ^ 2 + ‖w‖ ^ 2) : ℝ) :=
    contDiff_const.mul (contDiff_const.add (contDiff_norm_sq ℝ))
  have heq : cauchyKernel r = fun w => conj w * (((π * (r ^ 2 + ‖w‖ ^ 2))⁻¹ : ℝ) : ℂ) := by
    funext w
    simp [cauchyKernel, div_eq_mul_inv]
  have hs : ContDiff ℝ ∞ (cauchyKernel r) :=
    heq ▸ (conjCLE : ℂ →L[ℝ] ℂ).contDiff.mul (ofRealCLM.contDiff.comp (hsq.inv hd))
  refine ⟨hs, eq_wirtinger_of_fderiv_apply fun v => ?_⟩
  have h1 : HasFDerivAt (fun w : ℂ => conj w) (conjCLE : ℂ →L[ℝ] ℂ) z :=
    (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt
  have h2 := (hasDerivAt_inv (hd z)).comp_hasFDerivAt (f := fun w : ℂ => π * (r ^ 2 + ‖w‖ ^ 2)) z
    ((((hasFDerivAt_id z).norm_sq).const_add (r ^ 2)).const_mul π)
  have h3 := h1.mul (ofRealCLM.hasFDerivAt.comp z h2)
  rw [heq]
  simp only [Function.comp_def, ofRealCLM_apply, id] at h3
  rw [show (fun w : ℂ => conj w * (((π * (r ^ 2 + ‖w‖ ^ 2))⁻¹ : ℝ) : ℂ)) =
    (fun w => conj w) * fun w => (((π * (r ^ 2 + ‖w‖ ^ 2))⁻¹ : ℝ) : ℂ) from rfl, h3.fderiv]
  have hre : ((z.re * v.re + z.im * v.im : ℝ) : ℂ) = (z * conj v + conj z * v) / 2 := by
    apply Complex.ext <;> simp
    all_goals ring
  have hzz : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by rw [mul_conj, normSq_eq_norm_sq]
  simp only [smoothingKernel, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ofRealCLM_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply, innerSL_apply_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, Complex.inner, nsmul_eq_mul, Nat.cast_ofNat]
  rw [show (v * conj z).re = z.re * v.re + z.im * v.im by simp; ring]
  push_cast
  push_cast at hre hzz
  rw [hre, hzz]
  have hne : ((r : ℂ) ^ 2 + z * conj z) ≠ 0 := by
    rw [← hzz]
    exact_mod_cast (by positivity : (r ^ 2 + ‖z‖ ^ 2 : ℝ) ≠ 0)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp
  ring

/-- An integral of a radial function over the plane. -/
theorem integral_radial (f : ℝ → ℝ) :
    ∫ z : ℂ, f ‖z‖ = 2 * π * ∫ y in Ioi (0 : ℝ), y * f y := by
  rw [integral_fun_norm_addHaar, Complex.finrank_real_complex, Measure.real,
    Complex.volume_ball]
  simp [mul_assoc]

/-- An integral of a radial function over a disc. -/
theorem setIntegral_radial (f : ℝ → ℝ) (R : ℝ) :
    ∫ z in closedBall (0 : ℂ) R, f ‖z‖ = 2 * π * ∫ y in Ioc (0 : ℝ) R, y * f y := by
  rw [← integral_indicator measurableSet_closedBall]
  have h : (closedBall (0 : ℂ) R).indicator (fun z => f ‖z‖) =
      fun z => (Iic R).indicator f ‖z‖ := by
    funext z
    by_cases hz : ‖z‖ ≤ R <;> simp [indicator, hz]
  rw [h, integral_radial, show (fun y => y * (Iic R).indicator f y) =
    (Iic R).indicator fun y => y * f y from funext fun y => by
      by_cases hy : y ≤ R <;> simp [indicator, hy],
    setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic]

/-- The integral over a bounded interval as a difference of two over half-lines. -/
theorem integral_sub_Ioi_eq_Ioc {g : ℝ → ℝ} {a b : ℝ} (hg : IntegrableOn g (Ioi a))
    (hab : a ≤ b) : (∫ y in Ioi a, g y) - ∫ y in Ioi b, g y = ∫ y in Ioc a b, g y := by
  rw [← Ioc_union_Ioi_eq_Ioi hab, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hg.mono_set Ioc_subset_Ioi_self) (hg.mono_set (Ioi_subset_Ioi hab)), add_sub_cancel_right]

/-- The smoothing kernel is a probability density whose tail beyond `s` has mass at most
`r² / s²`. -/
theorem smoothingKernel_mass (hr : 0 < r) :
    Integrable (smoothingKernel r) ∧ (∫ z, smoothingKernel r z = 1) ∧
      ∀ s > 0, ∫ z in (closedBall (0 : ℂ) s)ᶜ, smoothingKernel r z ≤ r ^ 2 / s ^ 2 := by
  set f : ℝ → ℝ := fun y => r ^ 2 / (π * (r ^ 2 + y ^ 2) ^ 2) with hf
  set P : ℝ → ℝ := fun y => -(r ^ 2 / (r ^ 2 + y ^ 2)) with hP
  have hden : ∀ y : ℝ, r ^ 2 + y ^ 2 ≠ 0 := fun y => by positivity
  have hder : ∀ y, HasDerivAt P (2 * π * (y * f y)) y := fun y => by
    have h := (((hasDerivAt_pow 2 y).const_add (r ^ 2)).inv (hden y)).const_mul (r ^ 2)
    refine (h.neg.congr_of_eventuallyEq (.of_forall fun w => ?_)).congr_deriv ?_
    · simp [hP, div_eq_mul_inv]
    · simp only [hf, Nat.cast_ofNat]
      field_simp
      ring
  have hlim : Tendsto P atTop (𝓝 0) := by
    have h : Tendsto (fun y : ℝ => r ^ 2 + y ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)
    simpa [hP, div_eq_mul_inv] using ((h.inv_tendsto_atTop).const_mul (r ^ 2)).neg
  have hpos : ∀ y ∈ Ioi (0 : ℝ), 0 ≤ 2 * π * (y * f y) := fun y hy => by
    have : 0 < y := hy
    positivity
  have hi : IntegrableOn (fun y => 2 * π * (y * f y)) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun y _ => hder y) hpos hlim
  have hi' : IntegrableOn (fun y => y * f y) (Ioi 0) :=
    ((integrable_const_mul_iff (IsUnit.mk0 _ (by positivity)) _).1 hi)
  have hint : Integrable (smoothingKernel r) := by
    refine (integrable_fun_norm_addHaar (f := f) (μ := (volume : Measure ℂ))).2 ?_
    simpa [Complex.finrank_real_complex] using hi'
  have hmass : ∀ s, 0 ≤ s → 2 * π * ∫ y in Ioi s, y * f y = r ^ 2 / (r ^ 2 + s ^ 2) :=
    fun s hs => by
      rw [← integral_const_mul, integral_Ioi_of_hasDerivAt_of_tendsto' (fun y _ => hder y)
        (hi.mono_set (Ioi_subset_Ioi hs)) hlim]
      simp [hP]
  have htot : ∫ z, smoothingKernel r z = 1 := by
    rw [show (∫ z, smoothingKernel r z) = ∫ z : ℂ, f ‖z‖ from rfl, integral_radial,
      hmass 0 le_rfl]
    field_simp
    ring
  refine ⟨hint, htot, fun s hs => ?_⟩
  rw [setIntegral_compl measurableSet_closedBall hint, htot,
    show (∫ z in closedBall (0 : ℂ) s, smoothingKernel r z) =
      ∫ z in closedBall (0 : ℂ) s, f ‖z‖ from rfl, setIntegral_radial,
    ← integral_sub_Ioi_eq_Ioc hi' hs.le]
  · have h0 := hmass 0 le_rfl
    have h1 := hmass s hs.le
    rw [zero_pow two_ne_zero, add_zero, div_self (by positivity)] at h0
    rw [mul_sub, h0, h1, sub_sub_cancel]
    gcongr
    nlinarith

/-- The integrals of the kernel and of its `∂`-derivative over a disc. -/
theorem setIntegral_cauchyKernel_le (hr : 0 < r) {R : ℝ} (hR : 0 ≤ R) :
    (∫ z in closedBall (0 : ℂ) R, ‖cauchyKernel r z‖ ≤ 2 * R) ∧
      ∫ z in closedBall (0 : ℂ) R, ‖wirtinger (cauchyKernel r) z‖ ≤
        Real.log (1 + R ^ 2 / r ^ 2) := by
  have hn : ∀ z : ℂ, ‖cauchyKernel r z‖ = ‖z‖ / (π * (r ^ 2 + ‖z‖ ^ 2)) := fun z => by
    rw [cauchyKernel, norm_div, norm_conj, norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  have hn' : ∀ z : ℂ, ‖wirtinger (cauchyKernel r) z‖ =
      ‖z‖ ^ 2 / (π * (r ^ 2 + ‖z‖ ^ 2) ^ 2) := fun z => by
    rw [(wirtinger_cauchyKernel hr z).2.1, norm_div, norm_neg, norm_pow, norm_conj, norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  simp only [hn, hn']
  constructor
  · rw [setIntegral_radial (fun y => y / (π * (r ^ 2 + y ^ 2))), ← integral_const_mul]
    have hc : Continuous fun y : ℝ => 2 * π * (y * (y / (π * (r ^ 2 + y ^ 2)))) :=
      continuous_const.mul (continuous_id.mul (continuous_id.div
        (continuous_const.mul (continuous_const.add (continuous_pow 2))) fun y => by positivity))
    calc ∫ y in Ioc (0 : ℝ) R, 2 * π * (y * (y / (π * (r ^ 2 + y ^ 2))))
        ≤ ∫ _ in Ioc (0 : ℝ) R, (2 : ℝ) := by
          refine setIntegral_mono_on hc.integrableOn_Ioc (continuous_const.integrableOn_Ioc)
            measurableSet_Ioc fun y _ => ?_
          rw [show 2 * π * (y * (y / (π * (r ^ 2 + y ^ 2)))) = 2 * (y ^ 2 / (r ^ 2 + y ^ 2)) by
            field_simp]
          linarith [(div_le_one (by positivity : (0 : ℝ) < r ^ 2 + y ^ 2)).2
            (by nlinarith : y ^ 2 ≤ r ^ 2 + y ^ 2)]
      _ = 2 * R := by simp [hR, mul_comm]
  · rw [setIntegral_radial (fun y => y ^ 2 / (π * (r ^ 2 + y ^ 2) ^ 2)), ← integral_const_mul]
    have hc : Continuous fun y : ℝ => 2 * π * (y * (y ^ 2 / (π * (r ^ 2 + y ^ 2) ^ 2))) :=
      continuous_const.mul (continuous_id.mul ((continuous_pow 2).div
        (continuous_const.mul ((continuous_const.add (continuous_pow 2)).pow 2))
        fun y => by positivity))
    have hc' : Continuous fun y : ℝ => 2 * y / (r ^ 2 + y ^ 2) :=
      (continuous_const.mul continuous_id).div (continuous_const.add (continuous_pow 2))
        fun y => by positivity
    calc ∫ y in Ioc (0 : ℝ) R, 2 * π * (y * (y ^ 2 / (π * (r ^ 2 + y ^ 2) ^ 2)))
        ≤ ∫ y in Ioc (0 : ℝ) R, 2 * y / (r ^ 2 + y ^ 2) := by
          refine setIntegral_mono_on hc.integrableOn_Ioc hc'.integrableOn_Ioc
            measurableSet_Ioc fun y hy => ?_
          have : 0 < y := hy.1
          rw [show 2 * π * (y * (y ^ 2 / (π * (r ^ 2 + y ^ 2) ^ 2))) =
            2 * y / (r ^ 2 + y ^ 2) * (y ^ 2 / (r ^ 2 + y ^ 2)) by field_simp]
          exact mul_le_of_le_one_right (by positivity)
            ((div_le_one (by positivity)).2 (by nlinarith))
      _ = Real.log (1 + R ^ 2 / r ^ 2) := by
          rw [← intervalIntegral.integral_of_le hR,
            intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => Real.log (r ^ 2 + y ^ 2))
              (fun y _ => by
                simpa using ((hasDerivAt_pow 2 y).const_add (r ^ 2)).log (by positivity))
              (hc'.intervalIntegrable _ _),
            zero_pow two_ne_zero, add_zero, ← Real.log_div (by positivity) (by positivity)]
          congr 1
          field_simp

/-- The integral over the unit disc of a convolution of a field supported in a disc of radius `R`
with a continuous kernel. -/
theorem setIntegral_conv_le {a K : ℂ → ℝ} {R : ℝ} (ha : Integrable a) (ha0 : ∀ x, 0 ≤ a x)
    (haR : ∀ x, R < ‖x‖ → a x = 0) (hK : Continuous K) (hK0 : ∀ x, 0 ≤ K x) :
    IntegrableOn (fun z => ∫ x, a x * K (z - x)) (closedBall 0 1) ∧
      ∫ z in closedBall (0 : ℂ) 1, ∫ x, a x * K (z - x) ≤
        (∫ x, a x) * ∫ x in closedBall (0 : ℂ) (R + 1), K x := by
  set K' := (closedBall (0 : ℂ) (R + 1)).indicator K with hK'
  have hK'i : Integrable K' := (hK.continuousOn.integrableOn_compact
    (isCompact_closedBall _ _)).integrable_indicator measurableSet_closedBall
  have hK'0 : ∀ x, 0 ≤ K' x := fun x => indicator_nonneg (fun x _ => hK0 x) x
  have hp : Integrable (fun p : ℂ × ℂ => a p.2 * K' (p.1 - p.2)) (volume.prod volume) :=
    ha.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hK'i
  have heq : ∀ z ∈ closedBall (0 : ℂ) 1,
      ∫ x, a x * K (z - x) = ∫ x, a x * K' (z - x) := fun z hz => by
    refine integral_congr_ae (.of_forall fun x => ?_)
    show a x * K (z - x) = a x * K' (z - x)
    by_cases hx : R < ‖x‖
    · simp [haR x hx]
    · rw [hK', indicator_of_mem (mem_closedBall_zero_iff.2 ?_)]
      linarith [norm_sub_le z x, mem_closedBall_zero_iff.1 hz, not_lt.1 hx]
  have hi : Integrable fun z => ∫ x, a x * K' (z - x) := hp.integral_prod_left
  refine ⟨hi.integrableOn.congr_fun (fun z hz => (heq z hz).symm) measurableSet_closedBall, ?_⟩
  calc ∫ z in closedBall (0 : ℂ) 1, ∫ x, a x * K (z - x)
      = ∫ z in closedBall (0 : ℂ) 1, ∫ x, a x * K' (z - x) :=
        setIntegral_congr_fun measurableSet_closedBall heq
    _ ≤ ∫ z, ∫ x, a x * K' (z - x) := setIntegral_le_integral hi
        (.of_forall fun z => integral_nonneg fun x => mul_nonneg (ha0 x) (hK'0 _))
    _ = (∫ x, a x) * ∫ x in closedBall (0 : ℂ) (R + 1), K x := by
        rw [integral_integral_swap hp]
        simp only [integral_const_mul, integral_sub_right_eq_self, hK']
        rw [integral_mul_const, integral_indicator measurableSet_closedBall]

/-- The defect of smoothing: if translating by at most `s` moves `F` by at most `η` in `L¹` of the
unit disc, smoothing at scale `r` moves it by at most `η + 2 E r² / s²`. -/
theorem setIntegral_smoothing_defect_le (hr : 0 < r) {F H : ℂ → ℂ} {E η s : ℝ}
    (hF : IntegrableOn F (closedBall 0 1)) (hH : Integrable H) (hs : 0 < s)
    (hFE : ∫ z in closedBall (0 : ℂ) 1, ‖F z‖ ≤ E) (hHE : ∫ z, ‖H z‖ ≤ E) (hη : 0 ≤ η)
    (hmod : ∀ y, ‖y‖ ≤ s → ∫ z in closedBall (0 : ℂ) 1, ‖F z - H (z - y)‖ ≤ η) :
    IntegrableOn (fun z => ∫ y, smoothingKernel r y • H (z - y)) (closedBall 0 1) ∧
    ∫ z in closedBall (0 : ℂ) 1, ‖F z - ∫ y, smoothingKernel r y • H (z - y)‖ ≤
      η + 2 * E * (r ^ 2 / s ^ 2) := by
  obtain ⟨hφ, hφ1, hφs⟩ := smoothingKernel_mass hr
  set B := closedBall (0 : ℂ) 1
  have hφ0 : ∀ y, 0 ≤ smoothingKernel r y := fun y => by unfold smoothingKernel; positivity
  have hE : 0 ≤ E := (integral_nonneg fun z => norm_nonneg _).trans hHE
  have hp : Integrable (fun p : ℂ × ℂ => smoothingKernel r p.2 • H (p.1 - p.2))
      ((volume.restrict B).prod volume) :=
    (hφ.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) hH).mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hq : Integrable (fun p : ℂ × ℂ => smoothingKernel r p.2 • F p.1)
      ((volume.restrict B).prod volume) :=
    (Integrable.smul_prod (hf := hφ) (hg := hF)).swap
  have hd : Integrable (fun p : ℂ × ℂ => smoothingKernel r p.2 * ‖F p.1 - H (p.1 - p.2)‖)
      ((volume.restrict B).prod volume) :=
    (hq.sub hp).norm.congr (.of_forall fun p => by
      show ‖smoothingKernel r p.2 • F p.1 - smoothingKernel r p.2 • H (p.1 - p.2)‖ = _
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hφ0 _)])
  refine ⟨hp.integral_prod_left, ?_⟩
  calc ∫ z in B, ‖F z - ∫ y, smoothingKernel r y • H (z - y)‖
      ≤ ∫ z in B, ∫ y, smoothingKernel r y * ‖F z - H (z - y)‖ := by
        refine integral_mono_ae (hF.sub hp.integral_prod_left).norm hd.integral_prod_left ?_
        filter_upwards [hp.prod_right_ae] with z hz
        have h : F z - ∫ y, smoothingKernel r y • H (z - y) =
            ∫ y, smoothingKernel r y • (F z - H (z - y)) := by
          simp only [smul_sub]
          rw [integral_sub (hφ.smul_const _) hz, integral_smul_const, hφ1, one_smul]
        rw [h]
        refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun y => ?_))
        show ‖smoothingKernel r y • (F z - H (z - y))‖ = _
        rw [norm_smul, Real.norm_of_nonneg (hφ0 _)]
    _ = ∫ y, smoothingKernel r y * ∫ z in B, ‖F z - H (z - y)‖ := by
        rw [integral_integral_swap hd]
        simp only [integral_const_mul]
    _ ≤ ∫ y, η * smoothingKernel r y +
          2 * E * (closedBall (0 : ℂ) s)ᶜ.indicator (smoothingKernel r) y := by
        refine integral_mono_ae ?_ ((hφ.const_mul η).add
          ((hφ.indicator measurableSet_closedBall.compl).const_mul (2 * E))) (.of_forall fun y => ?_)
        · simpa only [integral_const_mul] using hd.integral_prod_right
        · show smoothingKernel r y * _ ≤ η * smoothingKernel r y + _
          by_cases hy : ‖y‖ ≤ s
          · rw [indicator_of_notMem (by simpa using hy), mul_zero, add_zero, mul_comm η]
            exact mul_le_mul_of_nonneg_left (hmod y hy) (hφ0 y)
          · rw [indicator_of_mem (by simpa using hy), mul_comm (2 * E)]
            refine le_add_of_nonneg_of_le (mul_nonneg hη (hφ0 y))
              (mul_le_mul_of_nonneg_left ?_ (hφ0 y))
            have hHy : Integrable fun z => H (z - y) := hH.comp_sub_right y
            calc ∫ z in B, ‖F z - H (z - y)‖ ≤ ∫ z in B, (‖F z‖ + ‖H (z - y)‖) :=
                  setIntegral_mono (hF.sub hHy.integrableOn).norm
                    (hF.norm.add hHy.norm.integrableOn) fun z => norm_sub_le _ _
              _ = (∫ z in B, ‖F z‖) + ∫ z in B, ‖H (z - y)‖ :=
                  integral_add hF.norm hHy.norm.integrableOn
              _ ≤ E + E := add_le_add hFE ((setIntegral_le_integral hHy.norm
                  (.of_forall fun z => norm_nonneg _)).trans
                  ((integral_sub_right_eq_self (fun z => ‖H z‖) y).trans_le hHE))
              _ = 2 * E := (two_mul E).symm
    _ ≤ η + 2 * E * (r ^ 2 / s ^ 2) := by
        rw [integral_add (hφ.const_mul η)
            ((hφ.indicator measurableSet_closedBall.compl).const_mul (2 * E)),
          integral_const_mul, integral_const_mul,
          integral_indicator measurableSet_closedBall.compl, hφ1, mul_one]
        gcongr
        exact hφs s hs

/-- The smoothing of a cut-off solution of `∂̄F = ∂h + k` is a Cauchy integral. -/
theorem norm_smoothing_le (hr : 0 < r) {N : ℝ} {F h k : ℂ → ℂ}
    (hF : IntegrableOn F (closedBall 0 N)) (hh : IntegrableOn h (closedBall 0 N))
    (hk : IntegrableOn k (closedBall 0 N))
    (heq : ∀ ψ : ℂ → ℂ, ContDiff ℝ ∞ ψ → (∀ x, N < ‖x‖ → ψ x = 0) →
      ∫ x, F x * wirtingerBar ψ x = (∫ x, h x * wirtinger ψ x) - ∫ x, k x * ψ x)
    {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχN : ∀ x, N ≤ ‖x‖ → χ x = 0)
    (z : ℂ) :
    ‖∫ y, smoothingKernel r y • ((χ (z - y) : ℂ) * F (z - y))‖ ≤
      (∫ x, (closedBall (0 : ℂ) N).indicator
          (fun x => ‖fderiv ℝ χ x‖ * (‖F x‖ + ‖h x‖) + |χ x| * ‖k x‖) x *
        ‖cauchyKernel r (z - x)‖) +
      ∫ x, (closedBall (0 : ℂ) N).indicator (fun x => |χ x| * ‖h x‖) x *
        ‖wirtinger (cauchyKernel r) (z - x)‖ := by
  set B := closedBall (0 : ℂ) N
  set p : ℂ → ℂ := fun x => cauchyKernel r (z - x) with hp
  set c : ℂ → ℂ := fun x => (χ x : ℂ) with hc
  have hP := (wirtinger_cauchyKernel hr 0).1
  have hps : ContDiff ℝ ∞ p := hP.comp (contDiff_const.sub contDiff_id)
  have hcs : ContDiff ℝ ∞ c := ofRealCLM.contDiff.comp hχ
  have hpd : ∀ x, wirtinger p x = -wirtinger (cauchyKernel r) (z - x) ∧
      wirtingerBar p x = -(smoothingKernel r (z - x) : ℂ) := fun x => by
    rw [← (wirtinger_cauchyKernel hr (z - x)).2.2]
    refine eq_wirtinger_of_fderiv_apply fun v => ?_
    have h : HasFDerivAt p ((fderiv ℝ (cauchyKernel r) (z - x)).comp
        (-ContinuousLinearMap.id ℝ ℂ)) x :=
      (hP.differentiable (by simp) _).hasFDerivAt.comp x ((hasFDerivAt_id x).const_sub z)
    rw [h.fderiv, ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.id_apply, map_neg, fderiv_apply_eq]
    ring
  have hprod : ∀ x, wirtinger (fun w => c w * p w) x =
        wirtinger c x * p x + c x * wirtinger p x ∧
      wirtingerBar (fun w => c w * p w) x = wirtingerBar c x * p x + c x * wirtingerBar p x :=
    fun x => wirtinger_mul (hcs.differentiable (by simp) x) (hps.differentiable (by simp) x)
  have hdc : ∀ x, ‖wirtinger c x‖ ≤ ‖fderiv ℝ χ x‖ ∧ ‖wirtingerBar c x‖ ≤ ‖fderiv ℝ χ x‖ :=
    fun x => by
      have h : fderiv ℝ c x = ofRealCLM.comp (fderiv ℝ χ x) :=
        (ofRealCLM.hasFDerivAt.comp x (hχ.differentiable (by simp) x).hasFDerivAt).fderiv
      have hv : ∀ v : ℂ, ‖v‖ = 1 → ‖fderiv ℝ c x v‖ ≤ ‖fderiv ℝ χ x‖ := fun v hv => by
        rw [h, ContinuousLinearMap.comp_apply, ofRealCLM_apply, norm_real]
        simpa [hv] using (fderiv ℝ χ x).le_opNorm v
      have h1 := hv 1 norm_one
      have h2 := hv I norm_I
      constructor
      · rw [wirtinger, norm_div, Complex.norm_ofNat]
        linarith [norm_sub_le (fderiv ℝ c x 1) (I * fderiv ℝ c x I),
          (show ‖I * fderiv ℝ c x I‖ = ‖fderiv ℝ c x I‖ by simp)]
      · rw [wirtingerBar, norm_div, Complex.norm_ofNat]
        linarith [norm_add_le (fderiv ℝ c x 1) (I * fderiv ℝ c x I),
          (show ‖I * fderiv ℝ c x I‖ = ‖fderiv ℝ c x I‖ by simp)]
  have hc0 : ∀ x, N ≤ ‖x‖ → c x = 0 := fun x hx => by simp [hc, hχN x hx]
  have hdc0 : ∀ x, N < ‖x‖ → fderiv ℝ χ x = 0 := fun x hx => by
    have hev : χ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with w hw
      exact hχN w (le_of_lt hw)
    rw [hev.fderiv_eq, fderiv_const_apply]
  have hwc := continuousOn_wirtinger isOpen_univ (hcs.of_le (by simp)).contDiffOn
  have hwp := continuousOn_wirtinger isOpen_univ (hps.of_le (by simp)).contDiffOn
  simp only [continuousOn_univ] at hwc hwp
  have hint : ∀ {f q : ℂ → ℂ}, IntegrableOn f B → Continuous q → (∀ x, N < ‖x‖ → q x = 0) →
      Integrable fun x => f x * q x := fun {f q} hf hq hq0 => by
    refine (integrableOn_iff_integrable_of_support_subset (s := B) fun x hx => ?_).1
      (hf.mul_continuousOn hq.continuousOn (isCompact_closedBall _ _))
    by_contra hxB
    exact hx (by simp [hq0 x (by simpa [B] using hxB)])
  have hwc0 : ∀ x, N < ‖x‖ → wirtinger c x = 0 ∧ wirtingerBar c x = 0 := fun x hx =>
    ⟨norm_le_zero_iff.1 ((hdc x).1.trans (by simp [hdc0 x hx])),
      norm_le_zero_iff.1 ((hdc x).2.trans (by simp [hdc0 x hx]))⟩
  have i1 : Integrable fun x => F x * (wirtingerBar c x * p x) :=
    hint hF (hwc.2.mul hps.continuous) fun x hx => by simp [(hwc0 x hx).2]
  have i2 : Integrable fun x => F x * (c x * wirtingerBar p x) :=
    hint hF (hcs.continuous.mul hwp.2) fun x hx => by simp [hc0 x hx.le]
  have i3 : Integrable fun x => h x * (wirtinger c x * p x) :=
    hint hh (hwc.1.mul hps.continuous) fun x hx => by simp [(hwc0 x hx).1]
  have i4 : Integrable fun x => h x * (c x * wirtinger p x) :=
    hint hh (hcs.continuous.mul hwp.1) fun x hx => by simp [hc0 x hx.le]
  have i5 : Integrable fun x => k x * (c x * p x) :=
    hint hk (hcs.continuous.mul hps.continuous) fun x hx => by simp [hc0 x hx.le]
  have hweak := heq _ (hcs.mul hps) fun x hx => by simp [hc0 x hx.le]
  simp only [fun x => (hprod x).1, fun x => (hprod x).2, mul_add] at hweak
  rw [integral_add i1 i2, integral_add i3 i4] at hweak
  have hkey : ∫ y, smoothingKernel r y • ((χ (z - y) : ℂ) * F (z - y)) =
      (∫ x, F x * (wirtingerBar c x * p x)) - (∫ x, h x * (wirtinger c x * p x)) -
        (∫ x, h x * (c x * wirtinger p x)) + ∫ x, k x * (c x * p x) := by
    rw [← integral_sub_left_eq_self
      (fun y => smoothingKernel r y • ((χ (z - y) : ℂ) * F (z - y))) volume z]
    have h2 : (fun x => smoothingKernel r (z - x) • ((χ (z - (z - x)) : ℂ) * F (z - (z - x)))) =
        fun x => -(F x * (c x * wirtingerBar p x)) := by
      funext x
      rw [sub_sub_cancel, (hpd x).2, real_smul]
      ring
    rw [h2, integral_neg]
    linear_combination (norm := ring) -hweak
  rw [hkey]
  have hbound : ∀ x,
      ‖F x * (wirtingerBar c x * p x) - h x * (wirtinger c x * p x) + k x * (c x * p x)‖ ≤
        B.indicator (fun x => ‖fderiv ℝ χ x‖ * (‖F x‖ + ‖h x‖) + |χ x| * ‖k x‖) x *
          ‖cauchyKernel r (z - x)‖ := fun x => by
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
      simp only [norm_mul, hc, norm_real, Real.norm_eq_abs]
      have a1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hdc x).2 (norm_nonneg (p x)))
        (norm_nonneg (F x))
      have a2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hdc x).1 (norm_nonneg (p x)))
        (norm_nonneg (h x))
      simp only [hp, hc] at a1 a2 ⊢
      linarith
    · rw [indicator_of_notMem hx, zero_mul]
      simp only [B, mem_closedBall_zero_iff, not_le] at hx
      simp [(hwc0 x hx).1, (hwc0 x hx).2, hc0 x hx.le]
  have hbound' : ∀ x, ‖h x * (c x * wirtinger p x)‖ ≤
      B.indicator (fun x => |χ x| * ‖h x‖) x * ‖wirtinger (cauchyKernel r) (z - x)‖ := fun x => by
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx, (hpd x).1]
      simp only [norm_mul, norm_neg, hc, norm_real, Real.norm_eq_abs]
      exact le_of_eq (by ring)
    · rw [indicator_of_notMem hx, zero_mul]
      simp only [B, mem_closedBall_zero_iff, not_le] at hx
      simp [hc0 x hx.le]
  have hpc : Continuous fun x => ‖p x‖ := hps.continuous.norm
  have hqc : Continuous fun x => ‖wirtinger (cauchyKernel r) (z - x)‖ :=
    hwp.1.norm.congr fun x => by rw [(hpd x).1, norm_neg]
  have hA : Integrable fun x =>
      B.indicator (fun x => ‖fderiv ℝ χ x‖ * (‖F x‖ + ‖h x‖) + |χ x| * ‖k x‖) x *
        ‖cauchyKernel r (z - x)‖ := by
    have h : IntegrableOn (fun x => ‖fderiv ℝ χ x‖ * (‖F x‖ + ‖h x‖) + |χ x| * ‖k x‖) B :=
      (IntegrableOn.continuousOn_mul ((hχ.continuous_fderiv (by simp)).norm.continuousOn)
        (hF.norm.add hh.norm) (isCompact_closedBall _ _)).add
        (IntegrableOn.continuousOn_mul hχ.continuous.abs.continuousOn hk.norm
          (isCompact_closedBall _ _))
    have h2 := (h.mul_continuousOn hpc.continuousOn (isCompact_closedBall _ _)).integrable_indicator
      measurableSet_closedBall
    refine h2.congr (.of_forall fun x => ?_)
    exact indicator_mul_left _ _ (fun x => ‖p x‖)
  have hB' : Integrable fun x =>
      B.indicator (fun x => |χ x| * ‖h x‖) x * ‖wirtinger (cauchyKernel r) (z - x)‖ := by
    have h : IntegrableOn (fun x => |χ x| * ‖h x‖) B :=
      IntegrableOn.continuousOn_mul hχ.continuous.abs.continuousOn hh.norm
        (isCompact_closedBall _ _)
    have h2 := (h.mul_continuousOn hqc.continuousOn (isCompact_closedBall _ _)).integrable_indicator
      measurableSet_closedBall
    refine h2.congr (.of_forall fun x => ?_)
    exact indicator_mul_left _ _ (fun x => ‖wirtinger (cauchyKernel r) (z - x)‖)
  calc _ = ‖(∫ x, F x * (wirtingerBar c x * p x) - h x * (wirtinger c x * p x) +
          k x * (c x * p x)) - ∫ x, h x * (c x * wirtinger p x)‖ := by
        have i13 : Integrable fun x =>
            F x * (wirtingerBar c x * p x) - h x * (wirtinger c x * p x) := i1.sub i3
        rw [integral_add i13 i5, integral_sub i1 i3]
        congr 1
        ring
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add
        (norm_integral_le_of_norm_le hA (.of_forall hbound))
        (norm_integral_le_of_norm_le hB' (.of_forall hbound')))

/-- A cut-off at radius `R`, with derivative of size `D / R` on one annulus. -/
theorem exists_cutoff :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ R : ℝ, 0 < R → ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, |χ x| ≤ 1) ∧
      (∀ x, ‖x‖ ≤ R → χ x = 1) ∧ (∀ x, 3 / 2 * R ≤ ‖x‖ → χ x = 0) ∧
      ∀ x, ‖fderiv ℝ χ x‖ ≤
        {x : ℂ | R ≤ ‖x‖ ∧ ‖x‖ < 2 * R}.indicator (fun _ => D / R) x := by
  let β : ContDiffBump (0 : ℂ) := ⟨1, 3 / 2, one_pos, by norm_num⟩
  obtain ⟨C₀, hC₀⟩ := (β.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (β.contDiff.continuous_fderiv (n := 1) one_ne_zero)
  set D := max C₀ 0
  refine ⟨D, le_max_right _ _, fun R hR0 => ?_⟩
  let A : Set ℂ := {x | R ≤ ‖x‖ ∧ ‖x‖ < 2 * R}
  set χ : ℂ → ℝ := fun x => β (R⁻¹ • x) with hχdef
  have hnorm : ∀ x : ℂ, ‖R⁻¹ • x‖ = ‖x‖ / R := fun x => by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hR0.le, inv_mul_eq_div]
  have hχs : ContDiff ℝ ∞ χ := β.contDiff.comp (contDiff_id.const_smul _)
  have hχ1 : ∀ x, |χ x| ≤ 1 := fun x => by
    rw [abs_of_nonneg β.nonneg]; exact β.le_one
  have hone : ∀ x, ‖x‖ ≤ R → χ x = 1 := fun x hx =>
    β.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (by
      rw [hnorm, div_le_iff₀ hR0, show β.rIn = 1 from rfl, one_mul]; exact hx))
  have hzero : ∀ x, 3 / 2 * R ≤ ‖x‖ → χ x = 0 := fun x hx =>
    β.zero_of_le_dist (by
      rw [dist_zero_right, hnorm, le_div_iff₀ hR0]; exact hx)
  have hdχ : ∀ x, ‖fderiv ℝ χ x‖ ≤ A.indicator (fun _ => D / R) x := fun x => by
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      have h : HasFDerivAt χ ((fderiv ℝ β (R⁻¹ • x)).comp
          (R⁻¹ • ContinuousLinearMap.id ℝ ℂ)) x :=
        (β.contDiff.differentiable (n := 1) one_ne_zero _).hasFDerivAt.comp x
          ((hasFDerivAt_id x).const_smul R⁻¹)
      rw [h.fderiv]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hR0.le, ContinuousLinearMap.norm_id, mul_one,
        div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right ((hC₀ _).trans (le_max_left _ _)) (by positivity)
    · rw [indicator_of_notMem hx]
      refine le_of_eq (norm_eq_zero.2 ?_)
      simp only [A, mem_ofPred_eq, not_and_or, not_le, not_lt] at hx
      rcases hx with hx | hx
      · have hev : χ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with w hw
          exact hone w (le_of_lt hw)
        rw [hev.fderiv_eq, fderiv_const_apply]
      · have h32 : 3 / 2 * R < ‖x‖ := by
          linarith
        have hev : χ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h32] with w hw
          exact hzero w (le_of_lt hw)
        rw [hev.fderiv_eq, fderiv_const_apply]
  exact ⟨χ, hχs, hχ1, hone, hzero, hdχ⟩

/-- Of `n` dyadic annuli in the disc of radius `2^(n+1)` one carries at most the `n`-th part. -/
theorem exists_annulus {n : ℕ} (hn : 1 ≤ n) {F : ℂ → ℂ} {E : ℝ}
    (hF : IntegrableOn F (closedBall 0 ((2 : ℝ) ^ (n + 1))))
    (hFE : ∫ x in closedBall (0 : ℂ) ((2 : ℝ) ^ (n + 1)), ‖F x‖ ≤ E) :
    ∃ j < n, ∫ x in {x : ℂ | (2 : ℝ) ^ (j + 1) ≤ ‖x‖ ∧ ‖x‖ < 2 * 2 ^ (j + 1)}, ‖F x‖ ≤ E / n := by
  set A : ℕ → Set ℂ := fun j => {x | (2 : ℝ) ^ (j + 1) ≤ ‖x‖ ∧ ‖x‖ < 2 * 2 ^ (j + 1)} with hA
  have hFn : IntegrableOn (fun x => ‖F x‖) (closedBall 0 ((2 : ℝ) ^ (n + 1))) :=
    Integrable.norm hF
  have hAm : ∀ j, MeasurableSet (A j) := fun j =>
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  have hAd : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨hi1, hi2⟩ ⟨hj1, hj2⟩
    rw [← pow_succ'] at hi2 hj2
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · linarith [pow_le_pow_right₀ (one_le_two (α := ℝ)) (show i + 1 + 1 ≤ j + 1 by omega)]
    · linarith [pow_le_pow_right₀ (one_le_two (α := ℝ)) (show j + 1 + 1 ≤ i + 1 by omega)]
  have hAB : ∀ j ∈ Finset.range n, A j ⊆ closedBall 0 ((2 : ℝ) ^ (n + 1)) := fun j hj x hx =>
    mem_closedBall_zero_iff.2 (hx.2.le.trans (by
      rw [← pow_succ']
      exact pow_le_pow_right₀ one_le_two (by have := Finset.mem_range.1 hj; omega)))
  obtain ⟨j, hj, hjE⟩ : ∃ j ∈ Finset.range n, ∫ x in A j, ‖F x‖ ≤ E / n := by
    refine Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.2 (by omega)) ?_
    rw [← integral_biUnion_finset _ (fun j _ => hAm j) (fun i _ j _ hij => hAd hij)
      (fun j hj => hFn.mono_set (hAB j hj)), Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]
    exact (setIntegral_mono_set hFn (.of_forall fun x => norm_nonneg _)
      (iUnion₂_subset hAB).eventuallyLE).trans hFE
  exact ⟨j, Finset.mem_range.1 hj, hjE⟩

/-- The estimate for one cut-off. -/
theorem setIntegral_le_of_cutoff (hr : 0 < r) {N R D E E' δ η s : ℝ} (hR : 2 ≤ R)
    (hRN : 2 * R ≤ N) (hD : 0 ≤ D) (hs : 0 < s) (hs1 : s ≤ 1) {F h k : ℂ → ℂ}
    (hF : IntegrableOn F (closedBall 0 N)) (hh : IntegrableOn h (closedBall 0 N))
    (hk : IntegrableOn k (closedBall 0 N))
    (heq : ∀ ψ : ℂ → ℂ, ContDiff ℝ ∞ ψ → (∀ x, N < ‖x‖ → ψ x = 0) →
      ∫ x, F x * wirtingerBar ψ x = (∫ x, h x * wirtinger ψ x) - ∫ x, k x * ψ x)
    (hFE : ∫ x in closedBall (0 : ℂ) N, ‖F x‖ ≤ E)
    (hhk : ∫ x in closedBall (0 : ℂ) N, (‖h x‖ + ‖k x‖) ≤ δ)
    (hη : ∀ y : ℂ, ‖y‖ ≤ s → ∫ z in closedBall (0 : ℂ) 1, ‖F z - F (z - y)‖ ≤ η)
    {χ : ℂ → ℝ} (hχs : ContDiff ℝ ∞ χ) (hχ1 : ∀ x, |χ x| ≤ 1)
    (hone : ∀ x, ‖x‖ ≤ R → χ x = 1) (hzero : ∀ x, 3 / 2 * R ≤ ‖x‖ → χ x = 0)
    (hdχ : ∀ x, ‖fderiv ℝ χ x‖ ≤
      {x : ℂ | R ≤ ‖x‖ ∧ ‖x‖ < 2 * R}.indicator (fun _ => D / R) x)
    (hjE : ∫ x in {x : ℂ | R ≤ ‖x‖ ∧ ‖x‖ < 2 * R}, ‖F x‖ ≤ E') :
    ∫ z in closedBall (0 : ℂ) 1, ‖F z‖ ≤ (η + 2 * E * (r ^ 2 / s ^ 2)) +
      ((D / R * (E' + δ) + δ) * (2 * (2 * R + 1)) +
        δ * Real.log (1 + (N + 1) ^ 2 / r ^ 2)) := by
  set B := closedBall (0 : ℂ) N
  set A : Set ℂ := {x : ℂ | R ≤ ‖x‖ ∧ ‖x‖ < 2 * R} with hA
  have hAm : MeasurableSet A := (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)
  have hAB : A ⊆ B := fun x hx => mem_closedBall_zero_iff.2 (hx.2.le.trans hRN)
  have hη0 : 0 ≤ η := (integral_nonneg fun z => norm_nonneg _).trans
    (hη 0 (by simpa using hs.le))
  have hδ0 : 0 ≤ δ := (integral_nonneg fun z => by positivity).trans hhk
  have hE'0 : 0 ≤ E' := (integral_nonneg fun z => norm_nonneg _).trans hjE
  have hFn : IntegrableOn (fun x => ‖F x‖) B := Integrable.norm hF
  have hhn : IntegrableOn (fun x => ‖h x‖) B := Integrable.norm hh
  have hkn : IntegrableOn (fun x => ‖k x‖) B := Integrable.norm hk
  have hR0 : 0 < R := by linarith
  have hχN : ∀ x, N ≤ ‖x‖ → χ x = 0 := fun x hx => hzero x (le_trans (by linarith) hx)
  set H : ℂ → ℂ := fun x => (χ x : ℂ) * F x with hH
  have hHB : ∀ x, x ∉ B → H x = 0 := fun x hx => by
    simp [hH, hχN x (le_of_lt (not_le.1 fun hle => hx (mem_closedBall_zero_iff.2 hle)))]
  have hHi : Integrable H := (integrableOn_iff_integrable_of_support_subset (s := B) fun x hx => by
    by_contra hxB; exact hx (hHB x hxB)).1 (hF.continuousOn_mul
      (continuous_ofReal.comp hχs.continuous).continuousOn (isCompact_closedBall _ _))
  have hHE : ∫ x, ‖H x‖ ≤ E := by
    refine (integral_mono hHi.norm (hFn.integrable_indicator measurableSet_closedBall)
      fun x => ?_).trans ((integral_indicator measurableSet_closedBall).trans_le hFE)
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      simpa [hH] using mul_le_of_le_one_left (norm_nonneg (F x)) (hχ1 x)
    · rw [indicator_of_notMem hx, hHB x hx, norm_zero]
  have h1B : closedBall (0 : ℂ) 1 ⊆ B := closedBall_subset_closedBall (by linarith)
  obtain ⟨hsm, hdef⟩ := setIntegral_smoothing_defect_le hr (H := H) (hF.mono_set h1B) hHi hs
    ((setIntegral_mono_set hFn (.of_forall fun x => norm_nonneg _) h1B.eventuallyLE).trans hFE)
    hHE hη0 fun y hy => by
      refine (setIntegral_congr_fun measurableSet_closedBall fun z hz => ?_).trans_le (hη y hy)
      show ‖F z - H (z - y)‖ = ‖F z - F (z - y)‖
      rw [hH]
      simp [hone (z - y) (by linarith [norm_sub_le z y, mem_closedBall_zero_iff.1 hz])]
  -- the Cauchy integral
  set a : ℂ → ℝ :=
    B.indicator (fun x => ‖fderiv ℝ χ x‖ * (‖F x‖ + ‖h x‖) + |χ x| * ‖k x‖) with ha
  set b : ℂ → ℝ := B.indicator (fun x => |χ x| * ‖h x‖) with hb
  have hai : Integrable a :=
    ((IntegrableOn.continuousOn_mul (hχs.continuous_fderiv (by simp)).norm.continuousOn
      (hFn.add hhn : IntegrableOn (fun x => ‖F x‖ + ‖h x‖) B) (isCompact_closedBall _ _)).add
      (IntegrableOn.continuousOn_mul hχs.continuous.abs.continuousOn hkn
        (isCompact_closedBall _ _))).integrable_indicator measurableSet_closedBall
  have hbi : Integrable b := (IntegrableOn.continuousOn_mul hχs.continuous.abs.continuousOn
    hhn (isCompact_closedBall _ _)).integrable_indicator measurableSet_closedBall
  have hout : ∀ {f : ℂ → ℝ} x, N < ‖x‖ → B.indicator f x = 0 := fun {f} x hx =>
    indicator_of_notMem (fun hxB => by linarith [mem_closedBall_zero_iff.1 hxB]) _
  have hPc := (wirtinger_cauchyKernel hr 0).1
  have hPd : Continuous (wirtinger (cauchyKernel r)) := by
    simpa [continuousOn_univ] using (continuousOn_wirtinger isOpen_univ (hPc.of_le (by simp)).contDiffOn).1
  have haR : ∀ x, 2 * R < ‖x‖ → a x = 0 := fun x hx => by
    have hxA : x ∉ A := fun hxA => by
      linarith [hxA.2]
    have h0 := hdχ x
    rw [indicator_of_notMem hxA] at h0
    simp [ha, le_antisymm h0 (norm_nonneg _), hzero x (by linarith)]
  obtain ⟨hai', hacv⟩ := setIntegral_conv_le hai
    (fun x => indicator_nonneg (fun x _ => by positivity) x) haR hPc.continuous.norm
    (fun x => norm_nonneg _)
  obtain ⟨hbi', hbcv⟩ := setIntegral_conv_le hbi
    (fun x => indicator_nonneg (fun x _ => by positivity) x) hout hPd.norm
    (fun x => norm_nonneg _)
  have hK2 := (setIntegral_cauchyKernel_le hr (show (0 : ℝ) ≤ N + 1 by linarith)).2
  have hK1 := (setIntegral_cauchyKernel_le hr (show (0 : ℝ) ≤ 2 * R + 1 by positivity)).1
  have hk_le : ∫ x in B, ‖k x‖ ≤ δ :=
    (setIntegral_mono hkn (hhn.add hkn) fun x => by
      simp).trans hhk
  have hh_le : ∫ x in B, ‖h x‖ ≤ δ :=
    (setIntegral_mono hhn (hhn.add hkn) fun x => by
      simp).trans hhk
  have ha_le : ∫ x, a x ≤ D / R * (E' + δ) + δ := by
    have hFh : IntegrableOn (fun x => ‖F x‖ + ‖h x‖) B := hFn.add hhn
    have hjh : IntegrableOn (fun x => D / R * (‖F x‖ + ‖h x‖)) A :=
      ((hFh.mono_set hAB).const_mul _)
    refine (integral_mono hai ((hjh.integrable_indicator hAm).add
      (hkn.integrable_indicator measurableSet_closedBall)) fun x => ?_).trans ?_
    · by_cases hx : x ∈ B
      · show a x ≤ A.indicator (fun x => D / R * (‖F x‖ + ‖h x‖)) x +
          B.indicator (fun x => ‖k x‖) x
        rw [ha, indicator_of_mem hx, indicator_of_mem hx]
        refine add_le_add ?_ (mul_le_of_le_one_left (norm_nonneg _) (hχ1 x))
        by_cases hxA : x ∈ A
        · rw [indicator_of_mem hxA]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          simpa [indicator_of_mem hxA] using hdχ x
        · rw [indicator_of_notMem hxA]
          have h0 := hdχ x
          rw [indicator_of_notMem hxA] at h0
          rw [le_antisymm h0 (norm_nonneg _), zero_mul]
      · show a x ≤ _
        rw [ha, indicator_of_notMem hx]
        exact add_nonneg (indicator_nonneg (fun x _ => by positivity) x)
          (indicator_nonneg (fun x _ => norm_nonneg _) x)
    · show ∫ x, A.indicator (fun x => D / R * (‖F x‖ + ‖h x‖)) x +
          B.indicator (fun x => ‖k x‖) x ≤ _
      rw [integral_add (hjh.integrable_indicator hAm)
        (hkn.integrable_indicator measurableSet_closedBall),
        integral_indicator hAm, integral_indicator measurableSet_closedBall,
        integral_const_mul, integral_add (hFn.mono_set hAB)
          (hhn.mono_set hAB)]
      gcongr
      exact (setIntegral_mono_set hhn (.of_forall fun x => norm_nonneg _)
        hAB.eventuallyLE).trans hh_le
  have hb_le : ∫ x, b x ≤ δ :=
    (integral_indicator measurableSet_closedBall).trans_le ((setIntegral_mono
      (IntegrableOn.continuousOn_mul hχs.continuous.abs.continuousOn hhn
        (isCompact_closedBall _ _)) hhn
      fun x => mul_le_of_le_one_left (norm_nonneg _) (hχ1 x)).trans hh_le)
  have hd1 : IntegrableOn (fun z => ‖F z - ∫ y, smoothingKernel r y • H (z - y)‖)
      (closedBall 0 1) := ((hF.mono_set h1B).sub hsm).norm
  calc ∫ z in closedBall (0 : ℂ) 1, ‖F z‖
      ≤ ∫ z in closedBall (0 : ℂ) 1, (‖F z - ∫ y, smoothingKernel r y • H (z - y)‖ +
          ((∫ x, a x * ‖cauchyKernel r (z - x)‖) +
            ∫ x, b x * ‖wirtinger (cauchyKernel r) (z - x)‖)) :=
        setIntegral_mono (hF.mono_set h1B).norm (hd1.add (hai'.add hbi')) fun z =>
          (norm_le_norm_sub_add _ (∫ y, smoothingKernel r y • H (z - y))).trans
            (add_le_add le_rfl (norm_smoothing_le hr hF hh hk heq hχs hχN z))
    _ = (∫ z in closedBall (0 : ℂ) 1, ‖F z - ∫ y, smoothingKernel r y • H (z - y)‖) +
        ((∫ z in closedBall (0 : ℂ) 1, ∫ x, a x * ‖cauchyKernel r (z - x)‖) +
          ∫ z in closedBall (0 : ℂ) 1, ∫ x, b x * ‖wirtinger (cauchyKernel r) (z - x)‖) := by
        have hsum : IntegrableOn (fun z => (∫ x, a x * ‖cauchyKernel r (z - x)‖) +
            ∫ x, b x * ‖wirtinger (cauchyKernel r) (z - x)‖) (closedBall 0 1) := hai'.add hbi'
        rw [integral_add hd1 hsum, integral_add hai' hbi']
    _ ≤ _ := add_le_add hdef (add_le_add
        (hacv.trans (mul_le_mul ha_le hK1 (integral_nonneg fun x => norm_nonneg _) (by positivity)))
        (hbcv.trans (mul_le_mul hb_le hK2 (integral_nonneg fun x => norm_nonneg _) hδ0)))

/-- **The Cauchy estimate.**  If `∂̄F = ∂h + k` weakly on the disc of radius `2^(n+1)`, then the
`L¹` norm of `F` on the unit disc is at most its `L¹` modulus of continuity at scale `s` plus
`C (E r² / s² + E / n + δ (2^n + log (1 + 4^(n+1) / r²)))`, where `E` bounds `∫ ‖F‖` and `δ`
bounds `∫ ‖h‖ + ‖k‖` on the disc. -/
theorem exists_hopf_estimate :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (F h k : ℂ → ℂ) (E δ η r s : ℝ), 1 ≤ n → 0 < r → 0 < s → s ≤ 1 →
      IntegrableOn F (closedBall 0 ((2 : ℝ) ^ (n + 1))) →
      IntegrableOn h (closedBall 0 ((2 : ℝ) ^ (n + 1))) →
      IntegrableOn k (closedBall 0 ((2 : ℝ) ^ (n + 1))) →
      (∀ ψ : ℂ → ℂ, ContDiff ℝ ∞ ψ → (∀ x, (2 : ℝ) ^ (n + 1) < ‖x‖ → ψ x = 0) →
        ∫ x, F x * wirtingerBar ψ x = (∫ x, h x * wirtinger ψ x) - ∫ x, k x * ψ x) →
      ∫ x in closedBall (0 : ℂ) ((2 : ℝ) ^ (n + 1)), ‖F x‖ ≤ E →
      ∫ x in closedBall (0 : ℂ) ((2 : ℝ) ^ (n + 1)), (‖h x‖ + ‖k x‖) ≤ δ →
      (∀ y : ℂ, ‖y‖ ≤ s → ∫ z in closedBall (0 : ℂ) 1, ‖F z - F (z - y)‖ ≤ η) →
      ∫ z in closedBall (0 : ℂ) 1, ‖F z‖ ≤ η + C * (E * (r ^ 2 / s ^ 2) + E / n +
        δ * (2 ^ n + Real.log (1 + 4 ^ (n + 1) / r ^ 2))) := by
  obtain ⟨D, hD, hcut⟩ := exists_cutoff
  refine ⟨7 * (D + 1), by positivity,
    fun n F h k E δ η r s hn hr hs hs1 hF hh hk heq hFE hhk hη => ?_⟩
  set N : ℝ := (2 : ℝ) ^ (n + 1) with hN
  have hE0 : 0 ≤ E := (integral_nonneg fun z => norm_nonneg _).trans hFE
  have hδ0 : 0 ≤ δ := (integral_nonneg fun z => by positivity).trans hhk
  obtain ⟨j, hj, hjE⟩ := exists_annulus hn hF hFE
  set R : ℝ := 2 ^ (j + 1) with hR
  have hR2 : 2 ≤ R := le_self_pow₀ one_le_two (by omega)
  have hR0 : 0 < R := by linarith
  have hRn : R ≤ 2 ^ n := pow_le_pow_right₀ one_le_two (by omega)
  have hNn : N = 2 * 2 ^ n := by rw [hN, pow_succ]; ring
  obtain ⟨χ, hχs, hχ1, hone, hzero, hdχ⟩ := hcut R hR0
  have hmain := setIntegral_le_of_cutoff hr hR2 (by linarith) hD hs hs1 hF hh hk heq hFE hhk hη
    hχs hχ1 hone hzero hdχ hjE
  have hlog : Real.log (1 + (N + 1) ^ 2 / r ^ 2) ≤
      2 * 2 ^ n + Real.log (1 + 4 ^ (n + 1) / r ^ 2) := by
    have hN4 : (4 : ℝ) ^ (n + 1) = N ^ 2 := by
      rw [hN, ← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm]
    rw [hN4]
    have hN4' : (N + 1) ^ 2 ≤ 4 * N ^ 2 := by nlinarith
    have h4 : Real.log 4 ≤ 2 * 2 ^ n := by
      have h2n : (2 : ℝ) ≤ 2 ^ n := le_self_pow₀ one_le_two (by omega)
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
    calc Real.log (1 + (N + 1) ^ 2 / r ^ 2) ≤ Real.log (4 * (1 + N ^ 2 / r ^ 2)) := by
          refine Real.log_le_log (by positivity) ?_
          rw [mul_add, ← mul_div_assoc]
          gcongr
          · norm_num
      _ = Real.log 4 + Real.log (1 + N ^ 2 / r ^ 2) :=
          Real.log_mul (by norm_num) (by positivity)
      _ ≤ _ := by linarith
  -- collect
  set q := r ^ 2 / s ^ 2
  set l := Real.log (1 + 4 ^ (n + 1) / r ^ 2)
  have hq : 0 ≤ q := by positivity
  have hl : 0 ≤ l := Real.log_nonneg (by
    linarith [show (0 : ℝ) ≤ 4 ^ (n + 1) / r ^ 2 by positivity])
  have hEn : 0 ≤ E / n := by positivity
  have h1 : (D / R * (E / n + δ) + δ) * (2 * (2 * R + 1)) ≤
      5 * D * (E / n + δ) + 5 * R * δ := by
    rw [add_mul]
    refine add_le_add ?_ (by nlinarith)
    rw [show D / R * (E / n + δ) * (2 * (2 * R + 1)) =
      D * (E / n + δ) * ((4 * R + 2) / R) by ring, mul_comm 5, mul_right_comm D 5]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_iff₀ hR0]
    linarith
  have h2 : δ * Real.log (1 + (N + 1) ^ 2 / r ^ 2) ≤ δ * (2 * 2 ^ n + l) :=
    mul_le_mul_of_nonneg_left hlog hδ0
  have h3 : R * δ ≤ 2 ^ n * δ := mul_le_mul_of_nonneg_right hRn hδ0
  have h4 : δ ≤ 2 ^ n * δ := le_mul_of_one_le_left hδ0 (one_le_pow₀ one_le_two)
  refine hmain.trans ?_
  have h5 : D * δ ≤ D * (2 ^ n * δ) := mul_le_mul_of_nonneg_left h4 hD
  nlinarith [mul_nonneg hD (mul_nonneg hδ0 (by positivity : (0 : ℝ) ≤ 2 ^ n)),
    mul_nonneg hδ0 (by positivity : (0 : ℝ) ≤ 2 ^ n), mul_nonneg hE0 hq, mul_nonneg hδ0 hl, mul_nonneg hD (mul_nonneg hE0 hq),
    mul_nonneg hD hEn, mul_nonneg hD (mul_nonneg hδ0 hl), mul_le_mul_of_nonneg_left h4 hD]

end Riemannian.Width
