/-
The principal solution of the Beltrami equation with a coefficient of compact support.
-/
import Canon.Lemmas.MeasurableRiemannMapping.CauchyTransform
import Canon.Lemmas.MeasurableRiemannMapping.Weak
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Beltrami.Approximation
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.Holder
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The principal solution

For measurable `μ` supported in a disc with `|μ| ≤ k < 1` the equation `ω = μ (1 + S ω)`, `S` the
isometry of `L²` with `S ∂̄φ = ∂φ`, has the solution `ω = (1 - μ S)⁻¹ μ`.  Its Cauchy transform `u`
has the weak derivatives `∂u = S ω` and `∂̄u = ω`, so `z + u` solves the Beltrami equation.

## Main definitions

* `MeasurableRiemann.beltramiDensity`: the solution `ω`.
* `MeasurableRiemann.principalRemainder`: the function `u`.

## Main statements

* `MeasurableRiemann.exists_principal_approximants`: smooth functions which tend to `u` and nearly
  solve the equation.
-/

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real ContDiff ComplexConjugate ComplexInnerProductSpace ENNReal

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

noncomputable section

namespace MeasurableRiemann

open StableMappingClass.Moduli

variable {μ : ℂ → ℂ} {k R : ℝ}

/-- Multiplication by a bounded function on `L²`. -/
def mulOperator (μ : ℂ → ℂ) :
    Lp ℂ 2 (volume : Measure ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℂ) :=
  open Classical in
  if h : MemLp μ ∞ volume then
    (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2 (h.toLp μ)
  else 0

/-- The solution `(1 - μ S)⁻¹ μ` of `ω = μ (1 + S ω)`. -/
def beltramiDensity (μ : ℂ → ℂ) : Lp ℂ 2 (volume : Measure ℂ) :=
  open Classical in
  Ring.inverse (1 - (mulOperator μ).comp beurlingTransform)
    (if h : MemLp μ 2 volume then h.toLp μ else 0)

/-- The Cauchy transform of the density: the principal solution less the identity. -/
def principalRemainder (μ : ℂ → ℂ) : ℂ → ℂ :=
  cauchyTransform (beltramiDensity μ)

/-- Multiplication is pointwise almost everywhere. -/
theorem coeFn_mulOperator (hm : AEStronglyMeasurable μ volume) (hb : ∀ z, ‖μ z‖ ≤ k)
    (v : Lp ℂ 2 (volume : Measure ℂ)) :
    (mulOperator μ v : ℂ → ℂ) =ᵐ[volume] fun z => μ z * v z := by
  have h : MemLp μ ∞ volume := memLp_top_of_bound hm k (ae_of_all _ hb)
  rw [mulOperator, dif_pos h, ContinuousLinearMap.holderL_apply_apply]
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (h.toLp μ) v,
    h.coeFn_toLp] with z h1 h2
  rw [h1, h2]
  rfl

/-- Multiplication by `μ` has norm at most the bound of `μ`. -/
theorem norm_mulOperator_le (hm : AEStronglyMeasurable μ volume) (hb : ∀ z, ‖μ z‖ ≤ k) :
    ‖mulOperator μ‖ ≤ k := by
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hb 0)) fun v => ?_
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [coeFn_mulOperator hm hb v] with z hz
  rw [hz, norm_mul]
  exact mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _)

/-- The operator `μ S` has norm at most the bound of `μ`. -/
theorem norm_mulOperator_comp_le (hm : AEStronglyMeasurable μ volume) (hb : ∀ z, ‖μ z‖ ≤ k) :
    ‖(mulOperator μ).comp beurlingTransform‖ ≤ k :=
  ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hb 0)) fun v =>
    ((mulOperator μ).le_of_opNorm_le (norm_mulOperator_le hm hb) _).trans
      (mul_le_mul_of_nonneg_left (norm_beurlingTransform_le v) ((norm_nonneg _).trans (hb 0)))

/-- A bounded function supported in a disc is square integrable. -/
theorem memLp_two_of_bound (hm : AEStronglyMeasurable μ volume) (hb : ∀ z, ‖μ z‖ ≤ k)
    (hs : ∀ z, R < ‖z‖ → μ z = 0) : MemLp μ 2 volume := by
  have he : μ = (closedBall (0 : ℂ) R).indicator μ := (indicator_eq_self.2 fun z hz =>
    mem_closedBall_zero_iff.2 (not_lt.1 fun h => hz (hs z h))).symm
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) R)) :=
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  rw [he]
  exact (memLp_indicator_iff_restrict measurableSet_closedBall).2
    (MemLp.of_bound hm.restrict k (ae_of_all _ hb))

/-- The defining equation of the density in `L²`. -/
theorem beltramiDensity_eq (hm : AEStronglyMeasurable μ volume) (hb : ∀ z, ‖μ z‖ ≤ k)
    (hk : k < 1) (h2 : MemLp μ 2 volume) :
    beltramiDensity μ = h2.toLp μ + mulOperator μ (beurlingTransform (beltramiDensity μ)) := by
  set T := (mulOperator μ).comp beurlingTransform
  have hT : IsUnit (1 - T) :=
    ⟨Units.oneSub T ((norm_mulOperator_comp_le hm hb).trans_lt hk), rfl⟩
  have hval : beltramiDensity μ = Ring.inverse (1 - T) (h2.toLp μ) := by
    rw [beltramiDensity, dif_pos h2]
  have h := congrArg (fun A : Lp ℂ 2 (volume : Measure ℂ) →L[ℂ] _ => A (h2.toLp μ))
    (Ring.mul_inverse_cancel (1 - T) hT)
  simp only [mul_apply_eq_comp, ← hval, sub_apply, one_apply_eq_self,
    T, ContinuousLinearMap.comp_apply] at h
  exact sub_eq_iff_eq_add.1 h

/-- The density solves `ω = μ (1 + S ω)` almost everywhere. -/
theorem beltramiDensity_ae_eq (hm : AEStronglyMeasurable μ volume) (hb : ∀ z, ‖μ z‖ ≤ k)
    (hk : k < 1) (hs : ∀ z, R < ‖z‖ → μ z = 0) :
    (beltramiDensity μ : ℂ → ℂ) =ᵐ[volume]
      fun z => μ z * (1 + beurlingTransform (beltramiDensity μ) z) := by
  have h2 := memLp_two_of_bound hm hb hs
  have he := beltramiDensity_eq hm hb hk h2
  filter_upwards [Lp.coeFn_add (h2.toLp μ) (mulOperator μ (beurlingTransform (beltramiDensity μ))),
    h2.coeFn_toLp, coeFn_mulOperator hm hb (beurlingTransform (beltramiDensity μ))] with z h1 h3 h4
  conv_lhs => rw [he]
  rw [h1, Pi.add_apply, h3, h4]
  ring

/-- The bound of the density in `L²`. -/
theorem norm_beltramiDensity_le (hm : AEStronglyMeasurable μ volume) (hb : ∀ z, ‖μ z‖ ≤ k)
    (hk : k < 1) (h2 : MemLp μ 2 volume) :
    ‖beltramiDensity μ‖ ≤ ‖h2.toLp μ‖ / (1 - k) := by
  rw [le_div_iff₀ (sub_pos.2 hk)]
  have h : ‖beltramiDensity μ‖ ≤ ‖h2.toLp μ‖ + k * ‖beltramiDensity μ‖ := by
    conv_lhs => rw [beltramiDensity_eq hm hb hk h2]
    exact (norm_add_le _ _).trans (add_le_add le_rfl
      (((mulOperator μ).comp beurlingTransform).le_of_opNorm_le
        (norm_mulOperator_comp_le hm hb) _))
  linarith

/-- The density vanishes off a disc which carries `μ`. -/
theorem beltramiDensity_ae_zero (hm : AEStronglyMeasurable μ volume) (hb : ∀ z, ‖μ z‖ ≤ k)
    (hk : k < 1) (hs : ∀ z, R < ‖z‖ → μ z = 0) :
    ∀ᵐ z, R < ‖z‖ → beltramiDensity μ z = 0 :=
  (beltramiDensity_ae_eq hm hb hk hs).mono fun z hz hR => by simp [hz, hs z hR]

/-- A square integrable function vanishing off a disc is integrable. -/
theorem integrable_of_ae_zero {v : ℂ → ℂ} (hv : MemLp v 2 volume)
    (hs : ∀ᵐ z, R < ‖z‖ → v z = 0) : Integrable v := by
  have he : (closedBall (0 : ℂ) R).indicator v =ᵐ[volume] v := hs.mono fun z hz => by
    by_cases h : z ∈ closedBall (0 : ℂ) R
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, hz (not_le.1 fun h' => h (mem_closedBall_zero_iff.2 h'))]
  refine Integrable.congr ?_ he
  exact (integrable_indicator_iff measurableSet_closedBall).2
    ((hv.locallyIntegrable one_le_two).integrableOn_isCompact (isCompact_closedBall _ _))

/-- The density is integrable. -/
theorem integrable_beltramiDensity (hm : AEStronglyMeasurable μ volume) (hb : ∀ z, ‖μ z‖ ≤ k)
    (hk : k < 1) (hs : ∀ z, R < ‖z‖ → μ z = 0) : Integrable (beltramiDensity μ : ℂ → ℂ) :=
  integrable_of_ae_zero (Lp.memLp _) (beltramiDensity_ae_zero hm hb hk hs)

/-- The principal solution less the identity is locally integrable. -/
theorem locallyIntegrable_principalRemainder (hm : AEStronglyMeasurable μ volume)
    (hb : ∀ z, ‖μ z‖ ≤ k) (hk : k < 1) (hs : ∀ z, R < ‖z‖ → μ z = 0) :
    LocallyIntegrable (principalRemainder μ) :=
  locallyIntegrable_cauchyTransform (integrable_beltramiDensity hm hb hk hs)

/-- Off the support the remainder is holomorphic. -/
theorem differentiableOn_principalRemainder (hm : AEStronglyMeasurable μ volume)
    (hb : ∀ z, ‖μ z‖ ≤ k) (hk : k < 1) (hs : ∀ z, R < ‖z‖ → μ z = 0) :
    DifferentiableOn ℂ (principalRemainder μ) {z | R < ‖z‖} :=
  differentiableOn_cauchyTransform (integrable_beltramiDensity hm hb hk hs)
    (beltramiDensity_ae_zero hm hb hk hs)

/-- The remainder tends to zero at infinity. -/
theorem tendsto_principalRemainder (hm : AEStronglyMeasurable μ volume)
    (hb : ∀ z, ‖μ z‖ ≤ k) (hk : k < 1) (hs : ∀ z, R < ‖z‖ → μ z = 0) :
    Tendsto (principalRemainder μ) (cocompact ℂ) (𝓝 0) :=
  tendsto_cauchyTransform_cocompact (integrable_beltramiDensity hm hb hk hs)
    (beltramiDensity_ae_zero hm hb hk hs)

/-- Integration against a square integrable function as an inner product. -/
theorem inner_toLp_conj {ρ : ℂ → ℂ} (hρ : MemLp (fun z => conj (ρ z)) 2 volume)
    (v : Lp ℂ 2 (volume : Measure ℂ)) : ⟪hρ.toLp _, v⟫ = ∫ z, v z * ρ z := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hρ.coeFn_toLp] with z hz
  rw [RCLike.inner_apply, hz, conj_conj]

/-- Integration against a square integrable function passes to limits in `L²`. -/
theorem tendsto_integral_coe_mul {ρ : ℂ → ℂ} (hρ : MemLp ρ 2 volume)
    {v : ℕ → Lp ℂ 2 (volume : Measure ℂ)} {w : Lp ℂ 2 (volume : Measure ℂ)}
    (h : Tendsto v atTop (𝓝 w)) :
    Tendsto (fun n => ∫ z, v n z * ρ z) atTop (𝓝 (∫ z, w z * ρ z)) := by
  have hρ' : MemLp (fun z => conj (ρ z)) 2 volume := (conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' hρ
  simp only [← inner_toLp_conj hρ']
  exact ((continuous_const.inner continuous_id).tendsto w).comp h

/-- Integration by parts for the two Wirtinger derivatives. -/
theorem integral_wirtinger_mul_comm {a b : ℂ → ℂ} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b)
    (hc : HasCompactSupport b) :
    ∫ z, wirtinger a z * wirtingerBar b z = ∫ z, wirtingerBar a z * wirtinger b z := by
  have hw : ∀ {f : ℂ → ℂ}, ContDiff ℝ 1 f → Continuous (wirtinger f) ∧
      Continuous (wirtingerBar f) := fun hf => by
    simpa [continuousOn_univ] using continuousOn_wirtinger isOpen_univ hf.contDiffOn
  have h := integral_wirtinger_mul_sub_eq_zero isOpen_univ ha.contDiffOn hb hc (subset_univ _)
  have i1 : Integrable fun z => wirtinger a z * wirtingerBar b z :=
    ((hw ha).1.mul (hw hb).2).integrable_of_hasCompactSupport
      (hasCompactSupport_wirtinger hc).2.mul_left
  have i2 : Integrable fun z => wirtingerBar a z * wirtinger b z :=
    ((hw ha).2.mul (hw hb).1).integrable_of_hasCompactSupport
      (hasCompactSupport_wirtinger hc).1.mul_left
  rwa [integral_sub i1 i2, sub_eq_zero] at h

/-- The derivative `∂` of the transform of a test function is square integrable. -/
theorem memLp_wirtinger_cauchyTransform {σ : ℂ → ℂ} (hσ : ContDiff ℝ ∞ σ)
    (hc : HasCompactSupport σ) : MemLp (wirtinger (cauchyTransform σ)) 2 volume := by
  obtain ⟨R, hR, hsupp⟩ := hc.isBounded.subset_closedBall_lt 0 (0 : ℂ)
  have hi : Integrable σ := hσ.continuous.integrable_of_hasCompactSupport hc
  have hs : ∀ᵐ x, R < ‖x‖ → σ x = 0 := ae_of_all _ fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => not_lt.2 (mem_closedBall_zero_iff.1 (hsupp h)) hx
  set u := cauchyTransform σ
  set M := π⁻¹ * ∫ x, ‖σ x‖
  have hM : 0 ≤ M := mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
  have hwc : Continuous (wirtinger u) :=
    (contDiff_wirtinger (contDiff_cauchyTransform hσ hc).1).1.continuous
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) (2 * R + 1)).exists_bound_of_continuousOn
    (hwc.mul (((continuous_ofReal.comp continuous_norm).const_add 1).pow 2)).continuousOn
  have hdec : ∀ z, ‖wirtinger u z‖ * (1 + ‖z‖) ^ 2 ≤ max C (64 * M) := fun z => by
    rcases le_or_gt ‖z‖ (2 * R + 1) with hz | hz
    · refine le_trans (le_of_eq ?_) ((hC z (mem_closedBall_zero_iff.2 hz)).trans (le_max_left _ _))
      simp only [Pi.mul_apply, Pi.pow_apply, Function.comp_apply, norm_mul, norm_pow, ← ofReal_one, ← ofReal_add, norm_real,
        Real.norm_of_nonneg (show 0 ≤ 1 + ‖z‖ by positivity)]
    · refine le_trans ?_ (le_max_right C _)
      have hz0 : 0 < ‖z‖ := by linarith
      have hsub : closure (ball z (‖z‖ / 4)) ⊆ {w | R < ‖w‖} := fun w hw => by
        have := mem_closedBall.1 (closure_ball_subset_closedBall hw)
        rw [dist_eq_norm] at this
        simp only [mem_ofPred_eq]
        linarith [norm_sub_norm_le z w, norm_sub_rev z w]
      have hd : DifferentiableOn ℂ u {w | R < ‖w‖} := differentiableOn_cauchyTransform hi hs
      have hsph : ∀ w ∈ sphere z (‖z‖ / 4), ‖u w‖ ≤ M * 4 / ‖z‖ := fun w hw => by
        rw [mem_sphere, dist_eq_norm] at hw
        have h1 : ‖z‖ / 4 ≤ ‖w‖ - R := by
          linarith [norm_sub_norm_le z w, norm_sub_rev z w]
        refine (norm_cauchyTransform_le hi hs (by linarith)).trans ?_
        rw [show π⁻¹ * (∫ x, ‖σ x‖) = M from rfl, div_le_div_iff₀ (by linarith) hz0]
        linarith [mul_le_mul_of_nonneg_left h1 hM]
      have hder := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith)
        (hd.mono hsub).diffContOnCl hsph
      have hdz : DifferentiableAt ℂ u z := hd.differentiableAt
        ((isOpen_lt continuous_const continuous_norm).mem_nhds (show R < ‖z‖ by linarith))
      rw [(wirtinger_of_differentiableAt hdz).1]
      refine (mul_le_mul_of_nonneg_right hder (by positivity)).trans ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), div_mul_eq_mul_div,
        div_le_iff₀ hz0]
      have h2 : (1 + ‖z‖) ^ 2 ≤ 4 * (‖z‖ * ‖z‖) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h2 hM]
  refine (memLp_two_iff_integrable_sq_norm hwc.aestronglyMeasurable).2
    (((integrable_one_add_norm (E := ℂ) (μ := volume) (r := 4)
      (by simp [Complex.finrank_real_complex]; norm_num)).const_mul (max C (64 * M) ^ 2)).mono'
      (hwc.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun z => ?_))
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (by positivity),
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  calc ‖wirtinger u z‖ ^ 2 * (1 + ‖z‖) ^ 4 = (‖wirtinger u z‖ * (1 + ‖z‖) ^ 2) ^ 2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (hdec z) 2

/-- On test functions the isometry `S` is `∂` of the Cauchy transform. -/
theorem beurlingTransform_ae_eq {σ : ℂ → ℂ} (hσ : ContDiff ℝ ∞ σ) (hc : HasCompactSupport σ)
    (hσ2 : MemLp σ 2 volume) :
    (beurlingTransform (hσ2.toLp σ) : ℂ → ℂ) =ᵐ[volume] wirtinger (cauchyTransform σ) := by
  obtain ⟨hu, hub⟩ := contDiff_cauchyTransform hσ hc
  have hw := memLp_wirtinger_cauchyTransform hσ hc
  set u := cauchyTransform σ
  choose φ hφ using fun n : ℕ => denseRange_wirtingerBarLp.exists_dist_lt (hσ2.toLp σ)
    (show (0 : ℝ) < 1 / (n + 1) by positivity)
  have hv : Tendsto (fun n => wirtingerBarLp (φ n)) atTop (𝓝 (hσ2.toLp σ)) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => by rw [dist_comm]; exact (hφ n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have hSv : Tendsto (fun n => wirtingerLp (φ n)) atTop
      (𝓝 (beurlingTransform (hσ2.toLp σ))) := by
    simpa only [Function.comp_def, beurlingTransform_wirtingerBarLp] using
      (beurlingTransform.continuous.tendsto _).comp hv
  set h : ℂ → ℂ := fun z => beurlingTransform (hσ2.toLp σ) z - wirtinger u z
  have hh : MemLp h 2 volume := (Lp.memLp _).sub hw
  have horth : ∀ ψ : ℂ → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ univ →
      ∫ z, h z * wirtingerBar ψ z = 0 := by
    intro ψ hψ hψc _
    have hp : MemLp (wirtinger ψ) 2 volume ∧ MemLp (wirtingerBar ψ) 2 volume :=
      memLp_wirtinger ⟨ψ, hψ, hψc⟩
    have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
    have e : ∀ n, ∫ z, wirtingerLp (φ n) z * wirtingerBar ψ z =
        ∫ z, wirtingerBarLp (φ n) z * wirtinger ψ z := fun n => by
      refine Eq.trans (integral_congr_ae ?_) ((integral_wirtinger_mul_comm
        ((φ n).2.1.of_le (by simp)) hψ1 hψc).trans (integral_congr_ae ?_))
      · filter_upwards [(memLp_wirtinger (φ n)).1.coeFn_toLp] with z hz
        exact congrArg (· * wirtingerBar ψ z) hz
      · filter_upwards [(memLp_wirtinger (φ n)).2.coeFn_toLp] with z hz
        exact (congrArg (· * wirtinger ψ z) hz).symm
    have hlim := tendsto_nhds_unique ((tendsto_integral_coe_mul hp.2 hSv).congr e)
      (tendsto_integral_coe_mul hp.1 hv)
    have hu1 : ∫ z, wirtinger u z * wirtingerBar ψ z = ∫ z, σ z * wirtinger ψ z := by
      rw [integral_wirtinger_mul_comm (hu.of_le (by simp)) hψ1 hψc]
      simp only [u, hub]
    simp only [h, sub_mul]
    have i1 : Integrable fun z => beurlingTransform (hσ2.toLp σ) z * wirtingerBar ψ z :=
      (Lp.memLp _).integrable_mul hp.2
    have i2 : Integrable fun z => wirtinger u z * wirtingerBar ψ z := hw.integrable_mul hp.2
    rw [integral_sub i1 i2, hlim, hu1, sub_eq_zero]
    exact integral_congr_ae (hσ2.coeFn_toLp.mono fun z hz => by simp only [hz])
  obtain ⟨g, hg, hhg⟩ := exists_differentiableOn_ae_eq isOpen_univ
    ((hh.locallyIntegrable one_le_two).locallyIntegrableOn _) horth
  rw [Measure.restrict_univ] at hhg
  have hg0 : g = 0 := eq_zero_of_differentiable_of_integrable_sq (differentiableOn_univ.1 hg)
    (((memLp_two_iff_integrable_sq_norm hh.1).1 hh).congr
      (hhg.mono fun z hz => by simp only [hz]))
  filter_upwards [hhg] with z hz
  rw [hg0, Pi.zero_apply] at hz
  exact sub_eq_zero.1 hz

/-- The integral of the norm of an element of `L²` over a set of finite measure. -/
theorem setIntegral_norm_coe_le (v : Lp ℂ 2 (volume : Measure ℂ)) {S : Set ℂ}
    (hS : volume S ≠ ⊤) : ∫ z in S, ‖v z‖ ≤ Real.sqrt (volume.real S) * ‖v‖ := by
  simpa only [Lp.toLp_coeFn] using setIntegral_norm_le (Lp.memLp v) hS

/-- Test functions supported near the disc approximate the density in `L²`. -/
theorem exists_test_near {dens : Lp ℂ 2 (volume : Measure ℂ)} (hR : ∀ᵐ z, R < ‖z‖ → dens z = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (σ : ℂ → ℂ) (h : MemLp σ 2 volume), ContDiff ℝ ∞ σ ∧ HasCompactSupport σ ∧
      (∀ z, |R| + 2 < ‖z‖ → σ z = 0) ∧ ‖h.toLp σ - dens‖ ≤ ε := by
  obtain ⟨f, ⟨g, hfg, hgc, hgd⟩, hfω⟩ := (Lp.dense_hasCompactSupport_contDiff
    (μ := (volume : Measure ℂ)) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top).exists_dist_lt dens hε
  let b : ContDiffBump (0 : ℂ) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  have hbd : ContDiff ℝ ∞ fun z => (b z : ℂ) * g z :=
    (ofRealCLM.contDiff.comp b.contDiff).mul hgd
  have hbc : HasCompactSupport fun z => (b z : ℂ) * g z := hgc.mul_left
  refine ⟨_, hbd.continuous.memLp_of_hasCompactSupport hbc, hbd, hbc, fun z hz => ?_, ?_⟩
  · simp [b.zero_of_le_dist (show b.rOut ≤ dist z 0 by rw [dist_zero_right]; exact hz.le)]
  refine le_trans (Lp.norm_le_norm_of_ae_le ?_) ((dist_eq_norm f dens).symm.le.trans
    (le_of_lt (by rwa [dist_comm] at hfω)))
  filter_upwards [Lp.coeFn_sub ((hbd.continuous.memLp_of_hasCompactSupport (p := 2)
    (μ := (volume : Measure ℂ)) hbc).toLp _) dens, (hbd.continuous.memLp_of_hasCompactSupport
    (p := 2) (μ := (volume : Measure ℂ)) hbc).coeFn_toLp, Lp.coeFn_sub f dens, hfg, hR]
    with z h1 h2 h3 h4 h5
  rw [h1, h3, Pi.sub_apply, Pi.sub_apply, h2, h4]
  rcases le_or_gt ‖z‖ R with h | h
  · rw [b.one_of_mem_closedBall
      (mem_closedBall_zero_iff.2 (h.trans ((le_abs_self R).trans (le_add_of_nonneg_right
        zero_le_one)))), ofReal_one, one_mul]
  · rw [h5 h, sub_zero, sub_zero, norm_mul, norm_real, Real.norm_of_nonneg b.nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) b.le_one

/-- **Smooth approximants of the principal solution.**  They tend to the remainder in `L¹` of
discs, `∂̄` of them tends to the density and `∂` to its transform in `L²`. -/
theorem exists_principal_approximants (hm : AEStronglyMeasurable μ volume)
    (hb : ∀ z, ‖μ z‖ ≤ k) (hk : k < 1) (hs : ∀ z, R < ‖z‖ → μ z = 0) :
    ∃ (un : ℕ → ℂ → ℂ) (v : ℕ → Lp ℂ 2 (volume : Measure ℂ)),
      (∀ n, ContDiff ℝ ∞ (un n)) ∧
      Tendsto v atTop (𝓝 (beltramiDensity μ)) ∧
      (∀ n, (v n : ℂ → ℂ) =ᵐ[volume] wirtingerBar (un n)) ∧
      (∀ n, (beurlingTransform (v n) : ℂ → ℂ) =ᵐ[volume] wirtinger (un n)) ∧
      (∀ r, Tendsto (fun n => ∫ z in closedBall (0 : ℂ) r, ‖un n z - principalRemainder μ z‖)
        atTop (𝓝 0)) ∧
      ∀ r, Tendsto (fun n => ∫ z in closedBall (0 : ℂ) r,
        ‖wirtingerBar (un n) z - μ z * (1 + wirtinger (un n) z)‖) atTop (𝓝 0) := by
  set dens := beltramiDensity μ
  have hw00 := beltramiDensity_ae_zero hm hb hk hs
  choose σ hσ2 hσd hσc hσ0 hσω using fun n : ℕ =>
    exists_test_near hw00 (show (0 : ℝ) < 1 / (n + 1) by positivity)
  set v := fun n => (hσ2 n).toLp (σ n)
  have hlim0 : ∀ c : ℝ, Tendsto (fun n : ℕ => c * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := fun c => by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul c
  have hv : Tendsto v atTop (𝓝 dens) := tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) hσω tendsto_one_div_add_atTop_nhds_zero_nat)
  have hσi : ∀ n, Integrable (σ n) := fun n =>
    (hσd n).continuous.integrable_of_hasCompactSupport (hσc n)
  have hbar : ∀ n, wirtingerBar (cauchyTransform (σ n)) = σ n := fun n =>
    funext (contDiff_cauchyTransform (hσd n) (hσc n)).2
  refine ⟨fun n => cauchyTransform (σ n), v,
    fun n => (contDiff_cauchyTransform (hσd n) (hσc n)).1, hv,
    fun n => by rw [hbar]; exact (hσ2 n).coeFn_toLp,
    fun n => beurlingTransform_ae_eq (hσd n) (hσc n) (hσ2 n), fun r => ?_, fun r => ?_⟩
  · set A := Real.sqrt (volume.real (closedBall (0 : ℂ) (|R| + 2)))
    refine squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
      (hlim0 (π⁻¹ * kernelBound r * A))
    refine (setIntegral_norm_cauchyTransform_sub_le (hσi n)
      (integrable_beltramiDensity hm hb hk hs) r).trans ?_
    rw [mul_assoc (π⁻¹ * kernelBound r)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) (kernelBound_nonneg r))
    calc ∫ z, ‖σ n z - dens z‖ = ∫ z in closedBall (0 : ℂ) (|R| + 2), ‖σ n z - dens z‖ := by
          refine (setIntegral_eq_integral_of_ae_compl_eq_zero (hw00.mono fun z hz hm' => ?_)).symm
          have h' : |R| + 2 < ‖z‖ := not_le.1 fun h => hm' (mem_closedBall_zero_iff.2 h)
          rw [hσ0 n z h', hz (by linarith [le_abs_self R]), sub_zero, norm_zero]
      _ = ∫ z in closedBall (0 : ℂ) (|R| + 2), ‖(v n - dens : Lp ℂ 2 _) z‖ := by
          refine integral_congr_ae (ae_restrict_of_ae ?_)
          filter_upwards [Lp.coeFn_sub (v n) dens, (hσ2 n).coeFn_toLp] with z h1 h2
          rw [h1, Pi.sub_apply, h2]
      _ ≤ A * ‖v n - dens‖ := setIntegral_norm_coe_le _ measure_closedBall_lt_top.ne
      _ ≤ A * (1 / (n + 1)) := mul_le_mul_of_nonneg_left (hσω n) (Real.sqrt_nonneg _)
  · set B := Real.sqrt (volume.real (closedBall (0 : ℂ) r))
    refine squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
      (hlim0 (B * (1 + k)))
    set d := v n - dens
    calc _ = ∫ z in closedBall (0 : ℂ) r,
          ‖(d - mulOperator μ (beurlingTransform d) : Lp ℂ 2 _) z‖ := by
          refine integral_congr_ae (ae_restrict_of_ae ?_)
          filter_upwards [Lp.coeFn_sub d (mulOperator μ (beurlingTransform d)),
            coeFn_mulOperator hm hb (beurlingTransform d), Lp.coeFn_sub (v n) dens,
            Lp.coeFn_sub (beurlingTransform (v n)) (beurlingTransform dens), (hσ2 n).coeFn_toLp,
            beurlingTransform_ae_eq (hσd n) (hσc n) (hσ2 n),
            beltramiDensity_ae_eq hm hb hk hs] with z h1 h2 h3 h4 h5 h6 h7
          rw [h1, Pi.sub_apply, h2, map_sub, h4, h3, Pi.sub_apply, Pi.sub_apply, h5, h6, h7,
            hbar]
          congr 1
          ring
      _ ≤ B * ‖d - mulOperator μ (beurlingTransform d)‖ :=
          setIntegral_norm_coe_le _ measure_closedBall_lt_top.ne
      _ ≤ B * ((1 + k) * ‖d‖) := by
          refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (Real.sqrt_nonneg _)
          rw [add_mul, one_mul]
          exact add_le_add le_rfl (((mulOperator μ).comp beurlingTransform).le_of_opNorm_le
            (norm_mulOperator_comp_le hm hb) d)
      _ ≤ B * (1 + k) * (1 / (n + 1)) := by
          rw [mul_assoc]
          have hk0 : 0 ≤ k := (norm_nonneg _).trans (hb 0)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hσω n) (by linarith))
            (Real.sqrt_nonneg _)

end MeasurableRiemann
