/-
Green's identity for two functions on the plane with one continuous derivative.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Wirtinger
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Green's identity

For `a` of class `C¹` on an open set `U` and `b` of class `C¹` with compact support in `U`,
`∫ (aₓ bᵧ - aᵧ bₓ) = 0`: the form `da ∧ db` is exact.  Only one continuous derivative is
available for either function, so `b` is smoothed by convolution.

## Main statements

* `StableMappingClass.Moduli.integral_fderiv_mul_fderiv_comm`: Green's identity.
* `StableMappingClass.Moduli.integral_wirtinger_mul_sub_eq_zero`: the same in Wirtinger
  derivatives.
-/

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Convolution Pointwise

noncomputable section

namespace StableMappingClass.Moduli

variable {a b p q : ℂ → ℂ} {U : Set ℂ}

/-- The product of a function continuous on `U` and a continuous function with compact support
in `U` is continuous. -/
theorem continuous_mul_of_tsupport_subset (hU : IsOpen U) (hp : ContinuousOn p U)
    (hq : Continuous q) (hsU : tsupport q ⊆ U) : Continuous fun z => p z * q z := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z ∈ tsupport q
  · exact (hp.continuousAt (hU.mem_nhds (hsU hz))).mul hq.continuousAt
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with w hw
    simp [hw]

/-- The product of a function continuous on `U` and a continuous function with compact support
in `U` is integrable. -/
theorem integrable_mul_of_tsupport_subset (hU : IsOpen U) (hp : ContinuousOn p U)
    (hq : Continuous q) (hc : HasCompactSupport q) (hsU : tsupport q ⊆ U) :
    Integrable fun z => p z * q z :=
  (continuous_mul_of_tsupport_subset hU hp hq hsU).integrable_of_hasCompactSupport hc.mul_left

/-- The closed support of a partial derivative lies in that of the function. -/
theorem tsupport_fderiv_apply_subset_tsupport (b : ℂ → ℂ) (v : ℂ) :
    tsupport (fun z => fderiv ℝ b z v) ⊆ tsupport b := by
  refine closure_minimal (fun z hz => ?_) (isClosed_tsupport b)
  by_contra h
  exact hz (by simp [fderiv_of_notMem_tsupport ℝ h])

/-- Green's identity when the second function has two continuous derivatives. -/
theorem integral_fderiv_mul_fderiv_comm_of_contDiff_two (hU : IsOpen U)
    (ha : ContDiffOn ℝ 1 a U) (hb : ContDiff ℝ 2 b) (hc : HasCompactSupport b)
    (hbU : tsupport b ⊆ U) :
    ∫ z, fderiv ℝ a z 1 * fderiv ℝ b z I = ∫ z, fderiv ℝ a z I * fderiv ℝ b z 1 := by
  have hda : ∀ v, ContinuousOn (fun z => fderiv ℝ a z v) U := fun v =>
    (ha.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hD : ∀ v, ContDiff ℝ 1 fun z => fderiv ℝ b z v := fun v =>
    (hb.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hsymm : ∀ z v w,
      fderiv ℝ (fun y => fderiv ℝ b y v) z w = fderiv ℝ (fun y => fderiv ℝ b y w) z v := by
    intro z v w
    have h : DifferentiableAt ℝ (fderiv ℝ b) z :=
      (hb.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z
    have hs : IsSymmSndFDerivAt ℝ b z :=
      hb.contDiffAt.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
    rw [fderiv_clm_apply h (differentiableAt_const v),
      fderiv_clm_apply h (differentiableAt_const w)]
    simpa using hs.eq w v
  have key : ∀ v w : ℂ, ∫ z, fderiv ℝ a z w * fderiv ℝ b z v =
      - ∫ z, a z * fderiv ℝ (fun y => fderiv ℝ b y v) z w := by
    intro v w
    have hs : tsupport (fun z => fderiv ℝ b z v) ⊆ U :=
      (tsupport_fderiv_apply_subset_tsupport b v).trans hbU
    rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (integrable_mul_of_tsupport_subset hU (hda w) (hD v).continuous (hc.fderiv_apply ℝ v) hs)
      (integrable_mul_of_tsupport_subset hU ha.continuousOn
        (((hD v).continuous_fderiv one_ne_zero).clm_apply continuous_const)
        ((hc.fderiv_apply ℝ v).fderiv_apply ℝ w)
        ((tsupport_fderiv_apply_subset_tsupport _ w).trans hs))
      (integrable_mul_of_tsupport_subset hU ha.continuousOn (hD v).continuous
        (hc.fderiv_apply ℝ v) hs)
      (fun z hz => (ha.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hs hz)))
      (fun z _ => (hD v).differentiable one_ne_zero z), neg_neg]
  rw [key I 1, key 1 I]
  simp only [hsymm _ I 1]

/-- **Green's identity.**  If `a` is `C¹` on the open set `U` and `b` is `C¹` with compact
support in `U`, then `∫ aₓ bᵧ = ∫ aᵧ bₓ`. -/
theorem integral_fderiv_mul_fderiv_comm (hU : IsOpen U) (ha : ContDiffOn ℝ 1 a U)
    (hb : ContDiff ℝ 1 b) (hc : HasCompactSupport b) (hbU : tsupport b ⊆ U) :
    ∫ z, fderiv ℝ a z 1 * fderiv ℝ b z I = ∫ z, fderiv ℝ a z I * fderiv ℝ b z 1 := by
  obtain ⟨η, hη, hηU⟩ := hc.isCompact.exists_cthickening_subset_open hU hbU
  set K := cthickening η (tsupport b) with hK
  have hKc : IsCompact K := hc.isCompact.cthickening
  let φ : ℕ → ContDiffBump (0 : ℂ) := fun n =>
    ⟨η / (n + 2) / 2, η / (n + 2), by positivity, half_lt_self (by positivity)⟩
  have hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop)
  set L := ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)
  set B : ℕ → ℂ → ℂ := fun n => ((φ n).normed volume ⋆[L, volume] b) with hB
  have hloc : ∀ n, LocallyIntegrable ((φ n).normed volume) :=
    fun n => (φ n).continuous_normed.locallyIntegrable
  have hBs : ∀ n, ContDiff ℝ 2 (B n) := fun n =>
    (φ n).hasCompactSupport_normed.contDiff_convolution_left L (φ n).contDiff_normed
      hb.continuous.locallyIntegrable
  have hBK : ∀ n, tsupport (B n) ⊆ K := by
    refine fun n => closure_minimal ((support_convolution_subset L).trans ?_) isClosed_cthickening
    rintro _ ⟨s, hs, t, ht, rfl⟩
    rw [(φ n).support_normed_eq, mem_ball, dist_zero_right] at hs
    refine mem_cthickening_of_dist_le _ t _ _ (subset_tsupport b ht) ?_
    rw [dist_eq_norm, add_sub_cancel_right]
    exact hs.le.trans (div_le_self hη.le (by linarith [n.cast_nonneg (α := ℝ)]))
  have hBc : ∀ n, HasCompactSupport (B n) := fun n => hKc.of_isClosed_subset
    (isClosed_tsupport _) (hBK n)
  have hdB : ∀ n z v, fderiv ℝ (B n) z v =
      ((φ n).normed volume ⋆[L, volume] fun y => fderiv ℝ b y v) z := fun n z v => by
    rw [(hc.hasFDerivAt_convolution_right L (hloc n) hb z).fderiv]
    exact convolution_precompR_apply L (hloc n) (hc.fderiv ℝ)
      (hb.continuous_fderiv one_ne_zero) z v
  have hcd : ∀ v, Continuous fun y => fderiv ℝ b y v := fun v =>
    (hb.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hlim : ∀ v w : ℂ, Tendsto (fun n => ∫ z, fderiv ℝ a z w * fderiv ℝ (B n) z v) atTop
      (𝓝 (∫ z, fderiv ℝ a z w * fderiv ℝ b z v)) := by
    intro v w
    obtain ⟨M, hM⟩ := (hcd v).bounded_above_of_compact_support (hc.fderiv_apply ℝ v)
    obtain ⟨A, hA⟩ := hKc.exists_bound_of_continuousOn
      (((ha.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply
        (continuousOn_const (c := w))).mono hηU)
    have hdom : Integrable (K.indicator fun _ => A * (3 * M) : ℂ → ℝ) :=
      (integrable_indicator_iff hKc.measurableSet).2 (integrableOn_const hKc.measure_ne_top)
    have hvan : ∀ n z, z ∉ K → fderiv ℝ (B n) z v = 0 := fun n z hz => by
      simp [fderiv_of_notMem_tsupport ℝ fun h => hz (hBK n h)]
    refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) hdom (fun n => ?_) ?_
    · exact (continuous_mul_of_tsupport_subset hU
        ((ha.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const)
        (((hBs n).continuous_fderiv two_ne_zero).clm_apply continuous_const)
        (((tsupport_fderiv_apply_subset_tsupport _ v).trans (hBK n)).trans hηU))
        |>.aestronglyMeasurable
    · refine Eventually.of_forall fun z => ?_
      by_cases hz : z ∈ K
      · rw [indicator_of_mem hz, norm_mul]
        refine mul_le_mul (hA z hz) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hA z hz))
        have hd : dist (((φ n).normed volume ⋆[L, volume] fun y => fderiv ℝ b y v) z)
            (fderiv ℝ b z v) ≤ 2 * M :=
          (φ n).dist_normed_convolution_le (hcd v).aestronglyMeasurable fun y _ => by
            rw [dist_eq_norm]
            linarith [norm_sub_le (fderiv ℝ b y v) (fderiv ℝ b z v), hM y, hM z]
        rw [hdB n z v]
        rw [dist_eq_norm] at hd
        linarith [norm_le_norm_sub_add
          (((φ n).normed volume ⋆[L, volume] fun y => fderiv ℝ b y v) z) (fderiv ℝ b z v), hM z]
      · simp [indicator_of_notMem hz, hvan n z hz]
    · refine Eventually.of_forall fun z => tendsto_const_nhds.mul ?_
      simp only [hdB]
      exact ContDiffBump.convolution_tendsto_right_of_continuous hφ (hcd v) z
  refine tendsto_nhds_unique (hlim I 1) ((hlim 1 I).congr fun n => ?_)
  exact (integral_fderiv_mul_fderiv_comm_of_contDiff_two hU ha (hBs n) (hBc n)
    ((hBK n).trans hηU)).symm

/-- Green's identity in Wirtinger derivatives. -/
theorem integral_wirtinger_mul_sub_eq_zero (hU : IsOpen U) (ha : ContDiffOn ℝ 1 a U)
    (hb : ContDiff ℝ 1 b) (hc : HasCompactSupport b) (hbU : tsupport b ⊆ U) :
    ∫ z, (wirtinger a z * wirtingerBar b z - wirtingerBar a z * wirtinger b z) = 0 := by
  have hi : ∀ v w, Integrable fun z => fderiv ℝ a z w * fderiv ℝ b z v := fun v w =>
    integrable_mul_of_tsupport_subset hU
      ((ha.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const)
      ((hb.continuous_fderiv one_ne_zero).clm_apply continuous_const) (hc.fderiv_apply ℝ v)
      ((tsupport_fderiv_apply_subset_tsupport b v).trans hbU)
  have h : ∀ z, wirtinger a z * wirtingerBar b z - wirtingerBar a z * wirtinger b z =
      (I / 2) * (fderiv ℝ a z 1 * fderiv ℝ b z I - fderiv ℝ a z I * fderiv ℝ b z 1) := fun z => by
    rw [wirtinger, wirtingerBar, wirtinger, wirtingerBar]
    ring
  simp only [h]
  rw [integral_const_mul, integral_sub (hi I 1) (hi 1 I),
    integral_fderiv_mul_fderiv_comm hU ha hb hc hbU, sub_self, mul_zero]

end StableMappingClass.Moduli
