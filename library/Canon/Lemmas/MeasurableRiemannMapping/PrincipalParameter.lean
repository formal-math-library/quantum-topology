/-
The principal solution as a function of the coefficient.
-/
import Canon.Lemmas.MeasurableRiemannMapping.Principal
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Schwarz

/-!
# Dependence of the principal solution on the coefficient

If `μ t` is holomorphic in `t` at each point, with one bound `k < 1` and supports in one disc, the
operators of multiplication by `μ t` are holomorphic in `t`, by the Schwarz lemma twice.  So is the
density `(1 - μ S)⁻¹ μ`, and with it every integral of the remainder against a bounded function of
bounded support.  Far out the remainder is bounded by a constant of the disc and of `k` alone.

## Main statements

* `MeasurableRiemann.norm_principalRemainder_le`: the uniform bound far out.
* `MeasurableRiemann.differentiableOn_beltramiDensity`: holomorphy of the density.
* `MeasurableRiemann.differentiableOn_integral_principalRemainder`: holomorphy of the integrals.
-/

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real ComplexConjugate ComplexInnerProductSpace ENNReal

noncomputable section

namespace MeasurableRiemann

open StableMappingClass.Moduli

variable {μ : ℂ → ℂ} {k R : ℝ}

/-- The indicator of a closed disc as an element of `L²`. -/
def discLp (R : ℝ) : Lp ℂ 2 (volume : Measure ℂ) :=
  indicatorConstLp 2 (measurableSet_closedBall (x := (0 : ℂ)) (ε := R))
    measure_closedBall_lt_top.ne 1

/-- A coefficient supported in the disc is its multiplication applied to the indicator. -/
theorem toLp_eq_mulOperator (hm : AEStronglyMeasurable μ volume) (hb : ∀ z, ‖μ z‖ ≤ k)
    (hs : ∀ z, R < ‖z‖ → μ z = 0) :
    (memLp_two_of_bound hm hb hs).toLp μ = mulOperator μ (discLp R) := by
  refine Lp.ext ?_
  filter_upwards [(memLp_two_of_bound hm hb hs).coeFn_toLp, coeFn_mulOperator hm hb (discLp R),
    indicatorConstLp_coeFn (μ := (volume : Measure ℂ)) (p := 2)
      (hs := measurableSet_closedBall (x := (0 : ℂ)) (ε := R))
      (hμs := measure_closedBall_lt_top.ne) (c := (1 : ℂ))] with z h1 h2 h3
  simp only [discLp] at h2 ⊢
  rw [h1, h2, h3]
  by_cases h : z ∈ closedBall (0 : ℂ) R
  · rw [indicator_of_mem h, mul_one]
  · rw [indicator_of_notMem h, mul_zero,
      hs z (not_le.1 fun h' => h (mem_closedBall_zero_iff.2 h'))]

/-- The density has `L¹` norm at most the area of the disc times `k / (1 - k)`. -/
theorem integral_norm_beltramiDensity_le (hm : AEStronglyMeasurable μ volume)
    (hb : ∀ z, ‖μ z‖ ≤ k) (hk : k < 1) (hs : ∀ z, R < ‖z‖ → μ z = 0) :
    ∫ z, ‖beltramiDensity μ z‖ ≤ volume.real (closedBall (0 : ℂ) R) * (k / (1 - k)) := by
  set A := volume.real (closedBall (0 : ℂ) R)
  have hk0 : 0 ≤ k := (norm_nonneg _).trans (hb 0)
  have hone : ‖discLp R‖ = Real.sqrt A := by
    rw [discLp, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul,
      Real.sqrt_eq_rpow]
    norm_num [A]
  have h1 : ‖beltramiDensity μ‖ ≤ k * Real.sqrt A / (1 - k) := by
    refine (norm_beltramiDensity_le hm hb hk (memLp_two_of_bound hm hb hs)).trans ?_
    rw [toLp_eq_mulOperator hm hb hs, ← hone]
    exact div_le_div_of_nonneg_right
      ((mulOperator μ).le_of_opNorm_le (norm_mulOperator_le hm hb) _) (by linarith)
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (s := closedBall (0 : ℂ) R)
    ((beltramiDensity_ae_zero hm hb hk hs).mono fun z hz hz' => by
      rw [hz (not_le.1 fun h => hz' (mem_closedBall_zero_iff.2 h)), norm_zero])]
  refine ((setIntegral_norm_coe_le _ measure_closedBall_lt_top.ne).trans
    (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _))).trans_eq ?_
  rw [mul_div_assoc', mul_left_comm, Real.mul_self_sqrt measureReal_nonneg]
  ring

/-- **The bound far out**, uniform over the coefficients of one disc and one bound. -/
theorem norm_principalRemainder_le (hm : AEStronglyMeasurable μ volume) (hb : ∀ z, ‖μ z‖ ≤ k)
    (hk : k < 1) (hs : ∀ z, R < ‖z‖ → μ z = 0) {z : ℂ} (hz : R + 1 ≤ ‖z‖) :
    ‖principalRemainder μ z‖ ≤ π⁻¹ * (volume.real (closedBall (0 : ℂ) R) * (k / (1 - k))) := by
  refine (norm_cauchyTransform_le (integrable_beltramiDensity hm hb hk hs)
    (beltramiDensity_ae_zero hm hb hk hs) (by linarith)).trans ?_
  refine (div_le_self (mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _))
    (by linarith)).trans ?_
  exact mul_le_mul_of_nonneg_left (integral_norm_beltramiDensity_le hm hb hk hs) (by positivity)

/-- A function holomorphic and bounded by `k` on a disc differs from its linear part at the centre
quadratically. -/
theorem norm_sub_sub_mul_deriv_le {g : ℂ → ℂ} {t₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (ball t₀ r)) (hk : ∀ t ∈ ball t₀ r, ‖g t‖ ≤ k) :
    ‖deriv g t₀‖ ≤ 2 * k / r ∧ ∀ t ∈ ball t₀ r,
      ‖g t - g t₀ - (t - t₀) * deriv g t₀‖ ≤ 4 * k / r ^ 2 * ‖t - t₀‖ ^ 2 := by
  have hmaps : MapsTo g (ball t₀ r) (closedBall (g t₀) (2 * k)) := fun t ht => by
    rw [mem_closedBall, dist_eq_norm]
    linarith [norm_sub_le (g t) (g t₀), hk t ht, hk t₀ (mem_ball_self hr)]
  have hq : ∀ t ∈ ball t₀ r, ‖dslope g t₀ t‖ ≤ 2 * k / r := fun t ht =>
    norm_dslope_le_div_of_mapsTo_ball hg hmaps ht
  have hqd : DifferentiableOn ℂ (dslope g t₀) (ball t₀ r) :=
    (differentiableOn_dslope (ball_mem_nhds t₀ hr)).2 hg
  have hqmaps : MapsTo (dslope g t₀) (ball t₀ r) (closedBall (dslope g t₀ t₀) (4 * k / r)) :=
    fun t ht => by
    rw [mem_closedBall, dist_eq_norm]
    refine (norm_sub_le _ _).trans ((add_le_add (hq t ht) (hq t₀ (mem_ball_self hr))).trans_eq ?_)
    ring
  refine ⟨by simpa only [dslope_same] using hq t₀ (mem_ball_self hr), fun t ht => ?_⟩
  have h := dist_le_div_mul_dist_of_mapsTo_ball hqd hqmaps ht
  rw [dist_eq_norm, dist_eq_norm, dslope_same] at h
  have he : g t - g t₀ = (t - t₀) * dslope g t₀ t := by
    rw [← smul_eq_mul, sub_smul_dslope]
  rw [he, ← mul_sub, norm_mul]
  refine (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq ?_
  ring

section Parameter

variable {U : Set ℂ} {μ : ℂ → ℂ → ℂ}

/-- The operators of multiplication by a pointwise holomorphic bounded family are holomorphic. -/
theorem differentiableAt_mulOperator (hU : IsOpen U)
    (hm : ∀ t ∈ U, AEStronglyMeasurable (μ t) volume) (hb : ∀ t ∈ U, ∀ z, ‖μ t z‖ ≤ k)
    (hd : ∀ z, DifferentiableOn ℂ (fun t => μ t z) U) {t₀ : ℂ} (ht₀ : t₀ ∈ U) :
    DifferentiableAt ℂ (fun t => mulOperator (μ t)) t₀ := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hU t₀ ht₀
  have hk : 0 ≤ k := (norm_nonneg _).trans (hb t₀ ht₀ 0)
  set D : ℂ → ℂ := fun z => deriv (fun t => μ t z) t₀
  have hS := fun z => norm_sub_sub_mul_deriv_le (k := k) hr ((hd z).mono hsub)
    fun t ht => hb t (hsub ht) z
  have hDb : ∀ z, ‖D z‖ ≤ 2 * k / r := fun z => (hS z).1
  have hDm : AEStronglyMeasurable D volume := by
    set h : ℕ → ℂ := fun n => ((r / 2 / ((n : ℝ) + 1) : ℝ) : ℂ)
    have hn : ∀ n, ‖h n‖ = r / 2 / ((n : ℝ) + 1) := fun n => by
      simp only [h, norm_real]
      exact Real.norm_of_nonneg (by positivity)
    have hlim : Tendsto (fun n => ‖h n‖) atTop (𝓝 0) := by
      simp only [hn]
      exact tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have hin : ∀ n, t₀ + h n ∈ ball t₀ r := fun n => by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hn]
      refine lt_of_le_of_lt (div_le_self (by positivity) ?_) (half_lt_self hr)
      linarith [n.cast_nonneg (α := ℝ)]
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n z => (h n)⁻¹ * (μ (t₀ + h n) z - μ t₀ z))
      (fun n => ((hm _ (hsub (hin n))).sub (hm t₀ ht₀)).const_mul _) (ae_of_all _ fun z => ?_)
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (by simpa using hlim.const_mul (4 * k / r ^ 2)))
    have hne : h n ≠ 0 := norm_pos_iff.1 (by rw [hn]; positivity)
    have h2 := (hS z).2 _ (hin n)
    rw [add_sub_cancel_left] at h2
    rw [show (h n)⁻¹ * (μ (t₀ + h n) z - μ t₀ z) - D z =
      (h n)⁻¹ * (μ (t₀ + h n) z - μ t₀ z - h n * D z) by field_simp, norm_mul, norm_inv,
      inv_mul_le_iff₀ (norm_pos_iff.2 hne)]
    exact h2.trans_eq (by ring)
  have hquad : ∀ t ∈ ball t₀ r,
      ‖mulOperator (μ t) - mulOperator (μ t₀) - (t - t₀) • mulOperator D‖ ≤
        4 * k / r ^ 2 * ‖t - t₀‖ ^ 2 := fun t ht => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    simp only [sub_apply, smul_apply]
    filter_upwards [coeFn_mulOperator (hm t (hsub ht)) (hb t (hsub ht)) v,
      coeFn_mulOperator (hm t₀ ht₀) (hb t₀ ht₀) v, coeFn_mulOperator hDm hDb v,
      Lp.coeFn_sub (mulOperator (μ t) v - mulOperator (μ t₀) v) ((t - t₀) • mulOperator D v),
      Lp.coeFn_sub (mulOperator (μ t) v) (mulOperator (μ t₀) v),
      Lp.coeFn_smul (t - t₀) (mulOperator D v)] with z h1 h2 h3 h4 h5 h6
    rw [h4, Pi.sub_apply, h5, Pi.sub_apply, h6, Pi.smul_apply, h1, h2, h3, smul_eq_mul,
      ← sub_mul, ← mul_assoc, ← sub_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right ((hS z).2 t ht) (norm_nonneg _)
  refine (HasDerivAt.differentiableAt (f' := mulOperator D) ?_)
  refine hasDerivAt_iff_isLittleO.2 (Asymptotics.IsLittleO.of_bound fun c hc => ?_)
  have hev : ∀ᶠ t in 𝓝 t₀, t ∈ ball t₀ r ∧ 4 * k / r ^ 2 * ‖t - t₀‖ ≤ c := by
    refine (Eventually.and (ball_mem_nhds t₀ hr) ?_)
    exact ((continuous_const.mul (continuous_id.sub continuous_const).norm).tendsto' t₀ 0
      (by simp)).eventually (Iic_mem_nhds hc)
  filter_upwards [hev] with t ht
  refine (hquad t ht.1).trans ?_
  rw [pow_two ‖t - t₀‖, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)

/-- **The density is holomorphic in the parameter.** -/
theorem differentiableOn_beltramiDensity (hU : IsOpen U)
    (hm : ∀ t ∈ U, AEStronglyMeasurable (μ t) volume) (hb : ∀ t ∈ U, ∀ z, ‖μ t z‖ ≤ k)
    (hk : k < 1) (hs : ∀ t ∈ U, ∀ z, R < ‖z‖ → μ t z = 0)
    (hd : ∀ z, DifferentiableOn ℂ (fun t => μ t z) U) :
    DifferentiableOn ℂ (fun t => beltramiDensity (μ t)) U := by
  intro t₀ ht₀
  have hM := differentiableAt_mulOperator hU hm hb hd ht₀
  have hu : IsUnit (1 - (mulOperator (μ t₀)).comp beurlingTransform) :=
    ⟨Units.oneSub _ ((norm_mulOperator_comp_le (hm t₀ ht₀) (hb t₀ ht₀)).trans_lt hk), rfl⟩
  have h1 : DifferentiableAt ℂ
      (fun t => 1 - (mulOperator (μ t)).comp beurlingTransform) t₀ :=
    (hM.clm_comp (differentiableAt_const _)).const_sub 1
  have h : DifferentiableAt ℂ
      (fun t => Ring.inverse (1 - (mulOperator (μ t)).comp beurlingTransform)
        (mulOperator (μ t) (discLp R))) t₀ :=
    (DifferentiableAt.inverse h1 hu).clm_apply (hM.clm_apply (differentiableAt_const _))
  refine (h.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [hU.mem_nhds ht₀] with t ht
  rw [beltramiDensity, dif_pos (memLp_two_of_bound (hm t ht) (hb t ht) (hs t ht)),
    toLp_eq_mulOperator (hm t ht) (hb t ht) (hs t ht)]

/-- **Integrals of the remainder are holomorphic in the parameter.** -/
theorem differentiableOn_integral_principalRemainder (hU : IsOpen U)
    (hm : ∀ t ∈ U, AEStronglyMeasurable (μ t) volume) (hb : ∀ t ∈ U, ∀ z, ‖μ t z‖ ≤ k)
    (hk : k < 1) (hs : ∀ t ∈ U, ∀ z, R < ‖z‖ → μ t z = 0)
    (hd : ∀ z, DifferentiableOn ℂ (fun t => μ t z) U) {h : ℂ → ℂ} (hh : Measurable h)
    (hbd : ∃ c : ℝ, ∀ z, ‖h z‖ ≤ c) (hc : HasCompactSupport h) :
    DifferentiableOn ℂ (fun t => ∫ z, h z * principalRemainder (μ t) z) U := by
  obtain ⟨c, hC⟩ := hbd
  obtain ⟨r, hr⟩ := hc.isBounded.subset_closedBall (0 : ℂ)
  have hh0 : ∀ z, r < ‖z‖ → h z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport fun hm' =>
    not_lt.2 (mem_closedBall_zero_iff.1 (hr hm')) hz
  set H : ℂ → ℂ := (closedBall (0 : ℂ) R).indicator (cauchyTranspose h)
  obtain ⟨hHm, hHb⟩ := norm_cauchyTranspose_le hh.aestronglyMeasurable hC hh0
  have hH : MemLp H 2 volume :=
    memLp_two_of_bound (k := π⁻¹ * (c * kernelBound r)) (R := R)
      (hHm.indicator measurableSet_closedBall)
      (fun x => (norm_indicator_le_norm_self _ x).trans (hHb x))
      fun x hx => indicator_of_notMem (fun h' => not_lt.2 (mem_closedBall_zero_iff.1 h') hx) _
  have hH' : MemLp (fun z => conj (H z)) 2 volume := (conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' hH
  refine ((innerSL ℂ (hH'.toLp _)).differentiable.comp_differentiableOn
    (differentiableOn_beltramiDensity hU hm hb hk hs hd)).congr fun t ht => ?_
  rw [Function.comp_apply, innerSL_apply_apply, inner_toLp_conj, principalRemainder,
    integral_mul_cauchyTransform (integrable_beltramiDensity (hm t ht) (hb t ht) hk (hs t ht))
      hh.aestronglyMeasurable hC hh0]
  refine integral_congr_ae ((beltramiDensity_ae_zero (hm t ht) (hb t ht) hk (hs t ht)).mono
    fun x hx => ?_)
  by_cases h' : x ∈ closedBall (0 : ℂ) R
  · simp only [H, indicator_of_mem h']
  · simp only [hx (not_le.1 fun h'' => h' (mem_closedBall_zero_iff.2 h'')), zero_mul]

end Parameter

end MeasurableRiemann
