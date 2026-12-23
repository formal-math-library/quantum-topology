/-
The energy of a form on a compact Riemann surface, and forms supported in a chart.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Forms
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Beltrami.Approximation

/-!
# The energy of a form

The energy of a form is the integral of the squared norm of its coefficients. It bounds the
integrals of the coefficients over compact parts of the charts. A test function on the target of a
chart gives a smooth form of type `(0, 1)` supported in the chart, with the energy of the function.

## Main definitions

* `formEnergy`, `chartForm`.

## Main results

* `setIntegral_norm_le_sqrt_formEnergy`.
* `chartForm_mem`, `chartForm_eq`, `formEnergy_chartForm`, `dbar_indicator_eq`.
-/

namespace StableMappingClass.Moduli

open Complex MeasureTheory Set Filter RiemannSurface
open scoped Topology ContDiff ComplexConjugate Manifold

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

omit [RiemannSurface X] in
/-- A smooth function times a smooth form of type `(0, 1)`. -/
theorem mul_mem_zeroOneForms {u : X → ℂ} (hu : IsSmoothFunction u) {τ : atlas ℂ X → ℂ → ℂ}
    (hτ : τ ∈ zeroOneForms X) : (fun e z => u (e.1.symm z) * τ e z) ∈ zeroOneForms X :=
  fun e e' => ⟨(hu e).mul (hτ e e').1, fun z hz => by simp [(hτ e e').2.1 hz], fun z hz => by
    simp only [symm_transition e e' hz, (hτ e e').2.2 z hz, mul_assoc]⟩

/-- The chain rule for three charts. -/
theorem deriv_transition_comp (e e' e'' : atlas ℂ X) {z : ℂ}
    (hz : z ∈ (e'.1.symm.trans e''.1).source) (hz' : z ∈ (e'.1.symm.trans e.1).source) :
    (e''.1.symm.trans e.1) ((e'.1.symm.trans e''.1) z) = (e'.1.symm.trans e.1) z ∧
      (e'.1.symm.trans e''.1) z ∈ (e''.1.symm.trans e.1).source ∧
      deriv (e'.1.symm.trans e.1) z =
        deriv (e''.1.symm.trans e.1) ((e'.1.symm.trans e''.1) z) *
          deriv (e'.1.symm.trans e''.1) z := by
  have hmem : ∀ y ∈ (e'.1.symm.trans e''.1).source, y ∈ (e'.1.symm.trans e.1).source →
      (e'.1.symm.trans e''.1) y ∈ (e''.1.symm.trans e.1).source ∧
        (e''.1.symm.trans e.1) ((e'.1.symm.trans e''.1) y) = (e'.1.symm.trans e.1) y := by
    intro y hy hy'
    simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage] at hy hy'
    simp [e''.1.map_source hy.2, e''.1.left_inv hy.2, hy'.2]
  obtain ⟨h1, h2⟩ := hmem z hz hz'
  have hev : (e'.1.symm.trans e.1) =ᶠ[𝓝 z]
      (e''.1.symm.trans e.1) ∘ (e'.1.symm.trans e''.1) := by
    filter_upwards [(e'.1.symm.trans e''.1).open_source.mem_nhds hz,
      (e'.1.symm.trans e.1).open_source.mem_nhds hz'] with y hy hy'
    exact (hmem y hy hy').2.symm
  refine ⟨h2, h1, ?_⟩
  rw [hev.deriv_eq, deriv_comp z (differentiableAt_transition e e'' h1)
    (differentiableAt_transition e'' e' hz)]

omit [RiemannSurface X] in
/-- A chart changes to itself by the identity. -/
theorem transition_self (e : atlas ℂ X) {z : ℂ} (hz : z ∈ e.1.target) :
    z ∈ (e.1.symm.trans e.1).source ∧ (e.1.symm.trans e.1) z = z ∧
      deriv (e.1.symm.trans e.1) z = 1 := by
  refine ⟨by simp [hz], by simp [e.1.right_inv hz], ?_⟩
  have h : (e.1.symm.trans e.1) =ᶠ[𝓝 z] id := by
    filter_upwards [e.1.open_target.mem_nhds hz] with y hy
    simp [e.1.right_inv hy]
  rw [h.deriv_eq, deriv_id]

/-- The coefficients of the form which in the chart `e` is `φ` and vanishes outside it. -/
def chartForm (e : atlas ℂ X) (φ : ℂ → ℂ) (e' : atlas ℂ X) : ℂ → ℂ :=
  (e'.1.symm.trans e.1).source.indicator fun z =>
    φ ((e'.1.symm.trans e.1) z) * conj (deriv (e'.1.symm.trans e.1) z)

omit [RiemannSurface X] in
/-- In its chart the form of a test function is the function. -/
theorem chartForm_self (e : atlas ℂ X) {φ : ℂ → ℂ} (hφ : tsupport φ ⊆ e.1.target) :
    chartForm e φ e = φ := by
  funext z
  by_cases hz : z ∈ e.1.target
  · obtain ⟨h1, h2, h3⟩ := transition_self e hz
    rw [chartForm, indicator_of_mem h1, h2, h3, map_one, mul_one]
  · rw [chartForm, indicator_of_notMem fun h => hz h.1,
      image_eq_zero_of_notMem_tsupport fun h => hz (hφ h)]

omit [RiemannSurface X] in
/-- The form of a test function is linear in the function. -/
theorem chartForm_add (e : atlas ℂ X) (φ ψ : ℂ → ℂ) :
    chartForm e (φ + ψ) = chartForm e φ + chartForm e ψ := by
  funext e' z
  by_cases hz : z ∈ (e'.1.symm.trans e.1).source <;>
    simp only [chartForm, Pi.add_apply, indicator_of_mem, indicator_of_notMem, hz,
      not_false_eq_true, add_zero, add_mul]

omit [RiemannSurface X] in
/-- The form of a test function is homogeneous in the function. -/
theorem chartForm_smul (e : atlas ℂ X) (a : ℂ) (φ : ℂ → ℂ) :
    chartForm e (a • φ) = a • chartForm e φ := by
  funext e' z
  by_cases hz : z ∈ (e'.1.symm.trans e.1).source <;>
    simp only [chartForm, Pi.smul_apply, smul_eq_mul, indicator_of_mem, indicator_of_notMem, hz,
      not_false_eq_true, mul_zero, mul_assoc]

omit [RiemannSurface X] in
/-- The form of a test function vanishes outside the support of the function. -/
theorem chartForm_eq_zero_of_notMem (e e' : atlas ℂ X) {φ : ℂ → ℂ} {z : ℂ}
    (hz : e'.1.symm z ∉ e.1.symm '' tsupport φ) : chartForm e φ e' z = 0 := by
  refine indicator_apply_eq_zero.2 fun h => ?_
  rw [image_eq_zero_of_notMem_tsupport (f := φ) fun h' => hz ⟨_, h', symm_transition e e' h⟩,
    zero_mul]

/-- The form of a test function is smooth. -/
theorem chartForm_mem (e : atlas ℂ X) {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hsub : tsupport φ ⊆ e.1.target) :
    chartForm e φ ∈ zeroOneForms X := by
  intro e' e''
  have hK : IsClosed (e.1.symm '' tsupport φ) :=
    (hc.isCompact.image_of_continuousOn (e.1.continuousOn_symm.mono hsub)).isClosed
  have hKs : ∀ x ∈ e.1.symm '' tsupport φ, x ∈ e.1.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact e.1.map_target (hsub hy)
  refine ⟨fun z hz => ContDiffAt.contDiffWithinAt ?_,
    fun z hz => indicator_of_notMem (fun h => hz h.1) _, fun z hz => ?_⟩
  · by_cases h : e'.1.symm z ∈ e.1.source
    · set w := e'.1.symm.trans e.1
      have hz' : z ∈ w.source := by simp [w, hz, h]
      have hw : ContDiffOn ℂ ∞ w w.source :=
        (differentiableOn_transition e e').contDiffOn w.open_source
      have hd : ContDiffAt ℝ ∞ (deriv w) z :=
        ((hw.deriv_of_isOpen w.open_source le_rfl).contDiffAt
          (w.open_source.mem_nhds hz')).restrict_scalars ℝ
      refine ((hφ.contDiffAt.comp z
        ((hw.contDiffAt (w.open_source.mem_nhds hz')).restrict_scalars ℝ)).mul
        (conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp z hd)).congr_of_eventuallyEq ?_
      filter_upwards [w.open_source.mem_nhds hz'] with y hy
      exact indicator_of_mem hy _
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(e'.1.continuousAt_symm hz).preimage_mem_nhds
        (hK.isOpen_compl.mem_nhds fun hm => h (hKs _ hm))] with y hy
      exact chartForm_eq_zero_of_notMem e e' hy
  · by_cases h : e''.1.symm z ∈ e.1.source
    · have hz2 : z ∈ (e''.1.symm.trans e.1).source := ⟨hz.1, h⟩
      obtain ⟨h1, h2, h3⟩ := deriv_transition_comp e e'' e' hz hz2
      simp only [chartForm, indicator_of_mem hz2, indicator_of_mem h2, h1, h3, map_mul]
      ring
    · rw [chartForm_eq_zero_of_notMem e e'' fun hm => h (hKs _ hm),
        chartForm_eq_zero_of_notMem e e' fun hm => h (hKs _ ?_), zero_mul]
      rwa [symm_transition e' e'' hz] at hm

omit [RiemannSurface X] in
/-- A form vanishing outside a compact part of a chart is the form of its coefficient there. -/
theorem chartForm_eq (e : atlas ℂ X) {τ : atlas ℂ X → ℂ → ℂ}
    (hτ : τ ∈ zeroOneForms X) {K : Set X} (hK : IsCompact K) (hKe : K ⊆ e.1.source)
    (hzero : ∀ (e' : atlas ℂ X), ∀ z ∈ e'.1.target, e'.1.symm z ∉ K → τ e' z = 0) :
    (ContDiff ℝ ∞ (τ e) ∧ HasCompactSupport (τ e) ∧ tsupport (τ e) ⊆ e.1.target) ∧
      chartForm e (τ e) = τ := by
  have hK' : IsCompact (e.1 '' K) := hK.image_of_continuousOn (e.1.continuousOn.mono hKe)
  have hKt : e.1 '' K ⊆ e.1.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.1.map_source (hKe hx)
  have h0 : ∀ z ∉ e.1 '' K, τ e z = 0 := fun z hz => by
    by_cases ht : z ∈ e.1.target
    · exact hzero e z ht fun h => hz ⟨_, h, e.1.right_inv ht⟩
    · exact (hτ e e).2.1 ht
  have hts : tsupport (τ e) ⊆ e.1 '' K :=
    closure_minimal (fun z hz => by_contra fun h => hz (h0 z h)) hK'.isClosed
  refine ⟨⟨contDiff_iff_contDiffAt.2 fun z => ?_,
    hK'.of_isClosed_subset (isClosed_tsupport _) hts, hts.trans hKt⟩, ?_⟩
  · by_cases hz : z ∈ e.1.target
    · exact (hτ e e).1.contDiffAt (e.1.open_target.mem_nhds hz)
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hK'.isClosed.isOpen_compl.mem_nhds fun h => hz (hKt h)] with y hy
      exact h0 y hy
  funext e' z
  by_cases hz : z ∈ (e'.1.symm.trans e.1).source
  · rw [chartForm, indicator_of_mem hz, (hτ e e').2.2 z hz]
  · rw [chartForm, indicator_of_notMem hz]
    by_cases ht : z ∈ e'.1.target
    · exact (hzero e' z ht fun h => hz ⟨ht, hKe h⟩).symm
    · exact ((hτ e' e').2.1 ht).symm

/-- The `∂̄` of a test function of a chart is the form of its `∂̄`. -/
theorem dbar_indicator_eq (e : atlas ℂ X) {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hsub : tsupport φ ⊆ e.1.target) :
    dbar (e.1.source.indicator (φ ∘ e.1)) = chartForm e (wirtingerBar φ) := by
  obtain ⟨hs, hts⟩ := isSmoothFunction_indicator e hφ hc hsub
  have hKe : e.1.symm '' tsupport φ ⊆ e.1.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact e.1.map_target (hsub hy)
  rw [← (chartForm_eq e (dbar_mem hs)
    (hc.isCompact.image_of_continuousOn (e.1.continuousOn_symm.mono hsub)) hKe fun e' z _ hz =>
      (dbar_eq_zero_of_notMem e' fun h => hz (hts h)).2).2]
  congr 1
  funext z
  by_cases hz : z ∈ e.1.target
  · rw [dbar, indicator_of_mem hz]
    refine (wirtinger_congr ?_).2
    filter_upwards [e.1.open_target.mem_nhds hz] with y hy
    simp [indicator_of_mem (e.1.map_target hy), e.1.right_inv hy]
  · rw [dbar, indicator_of_notMem hz, (wirtinger_of_notMem_tsupport fun h => hz (hsub h)).2]

omit [RiemannSurface X] in
/-- The squared norm of a smooth form of type `(0, 1)` is a density. -/
theorem isDensity_normSq_of_mem {τ : atlas ℂ X → ℂ → ℂ}
    (hτ : τ ∈ zeroOneForms X) : IsDensity fun e z => (normSq (τ e z) : ℂ) := fun e e' =>
  ⟨((continuous_ofReal.comp continuous_normSq).comp_continuousOn (hτ e e').1.continuousOn)
    |>.locallyIntegrableOn e.1.open_target.measurableSet,
    fun z hz => by simp only [(hτ e e').2.2 z hz, normSq_mul, normSq_conj, ofReal_mul]⟩

variable [CompactSpace X]

/-- The energy of a family of coefficients. -/
def formEnergy (τ : atlas ℂ X → ℂ → ℂ) : ℝ :=
  (integralForm fun e z => (normSq (τ e z) : ℂ)).re

/-- The integral of real densities is monotone. -/
theorem integralForm_re_mono {d d' : atlas ℂ X → ℂ → ℝ}
    (hd : IsDensity fun e z => (d e z : ℂ)) (hd' : IsDensity fun e z => (d' e z : ℂ))
    (h : ∀ e : atlas ℂ X, ∀ z ∈ e.1.target, d e z ≤ d' e z) :
    (integralForm fun e z => (d e z : ℂ)).re ≤ (integralForm fun e z => (d' e z : ℂ)).re := by
  obtain ⟨C, hC⟩ : ∃ C : Cutoffs X, ∀ D, integralForm D = C.integral D := ⟨_, fun _ => rfl⟩
  simp only [hC, Cutoffs.integral, re_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hi := integrableOn_mul_density hd (C.smooth j).continuous (C.chart j) (C.tsupport_subset j)
  have hi' := integrableOn_mul_density hd' (C.smooth j).continuous (C.chart j) (C.tsupport_subset j)
  rw [← reCLM_apply, ← reCLM.integral_comp_comm hi, ← reCLM_apply,
    ← reCLM.integral_comp_comm hi']
  refine setIntegral_mono_on hi.re hi'.re (C.chart j).1.open_target.measurableSet fun z hz => ?_
  obtain ⟨t, ht, hteq⟩ := C.nonneg j ((C.chart j).1.symm z)
  simp only [reCLM_apply, hteq, re_ofReal_mul, ofReal_re]
  exact mul_le_mul_of_nonneg_left (h _ z hz) ht

/-- The energy of a difference. -/
theorem formEnergy_sub_le {σ τ : atlas ℂ X → ℂ → ℂ} (hσ : σ ∈ zeroOneForms X)
    (hτ : τ ∈ zeroOneForms X) : formEnergy (σ - τ) ≤ 2 * formEnergy σ + 2 * formEnergy τ := by
  have hd : IsDensity fun e z => ((2 * (normSq (σ e z) + normSq (τ e z)) : ℝ) : ℂ) := fun e e' => by
    have h1 := isDensity_normSq_of_mem hσ e e'
    have h2 := isDensity_normSq_of_mem hτ e e'
    refine ⟨(continuous_ofReal.comp_continuousOn (continuousOn_const.mul
      ((continuous_normSq.comp_continuousOn (hσ e e').1.continuousOn).add
        (continuous_normSq.comp_continuousOn (hτ e e').1.continuousOn)))).locallyIntegrableOn
          e.1.open_target.measurableSet, fun z hz => ?_⟩
    simp only [ofReal_mul, ofReal_add, h1.2 z hz, h2.2 z hz]
    ring
  refine (integralForm_re_mono (d := fun e z => normSq ((σ - τ) e z))
    (d' := fun e z => 2 * (normSq (σ e z) + normSq (τ e z)))
    (isDensity_normSq_of_mem (sub_mem hσ hτ)) hd fun e z _ => ?_).trans_eq ?_
  · simp only [Pi.sub_apply, normSq_apply, sub_re, sub_im]
    nlinarith [sq_nonneg ((σ e z).re + (τ e z).re), sq_nonneg ((σ e z).im + (τ e z).im)]
  · have he : (fun e z => ((2 * (normSq (σ e z) + normSq (τ e z)) : ℝ) : ℂ)) =
        (2 : ℂ) • ((fun e z => (normSq (σ e z) : ℂ)) + fun e z => (normSq (τ e z) : ℂ)) := by
      funext e z
      simp
    rw [he, integralForm_smul, integralForm_add (isDensity_normSq_of_mem hσ)
      (isDensity_normSq_of_mem hτ)]
    simp [formEnergy, mul_add]

/-- The integral of a positive density over a compact part of a chart is at most its integral over
the surface. -/
theorem setIntegral_le_integralForm {d : atlas ℂ X → ℂ → ℝ}
    (hd : IsDensity fun e z => (d e z : ℂ)) (h0 : ∀ e z, 0 ≤ d e z) (e : atlas ℂ X) {S : Set ℂ}
    (hS : IsCompact S) (hSt : S ⊆ e.1.target) :
    ∫ z in S, d e z ≤ (integralForm fun e z => (d e z : ℂ)).re := by
  classical
  set K := e.1.symm '' S with hK
  have hKc : IsCompact K := hS.image_of_continuousOn (e.1.continuousOn_symm.mono hSt)
  have hKe : K ⊆ e.1.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact e.1.map_target (hSt hy)
  set d' : atlas ℂ X → ℂ → ℝ := fun e' z => if e'.1.symm z ∈ K then d e' z else 0 with hd'
  have hd'D : IsDensity fun e z => (d' e z : ℂ) := fun e' e'' => by
    refine ⟨?_, fun z hz => ?_⟩
    · rw [locallyIntegrableOn_iff e'.1.open_target.isLocallyClosed]
      intro k hk hkc
      have hmeas : MeasurableSet (k ∩ e'.1.symm ⁻¹' K) :=
        ((e'.1.continuousOn_symm.mono hk).preimage_isClosed_of_isClosed hkc.isClosed
          hKc.isClosed).measurableSet
      refine (((hd e' e').1.integrableOn_compact_subset hk hkc).indicator hmeas).congr_fun
        (fun z hz => ?_) hkc.measurableSet
      by_cases h : e'.1.symm z ∈ K <;> simp [hd', indicator, hz, h]
    · simp only [hd', symm_transition e' e'' hz]
      split
      · exact (hd e' e'').2 z hz
      · simp
  refine le_trans (le_of_eq ?_) (integralForm_re_mono hd'D hd fun e z _ => ?_)
  · rw [integralForm_eq_setIntegral hd'D e hKc hKe fun e' z _ hz => by simp [hd', hz],
      integral_complex_ofReal, ofReal_re]
    refine (Eq.trans (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      e.1.open_target.measurableSet hSt fun z hz => ?_)
      (setIntegral_congr_fun hS.measurableSet fun z hz => ?_)).symm
    · refine if_neg ?_
      rintro ⟨y, hy, hyz⟩
      exact hz.2 (e.1.symm.injOn (hSt hy) hz.1 hyz ▸ hy)
    · simp only [hd']
      exact if_pos (mem_image_of_mem e.1.symm hz)
  · simp only [hd']
    split
    · exact le_rfl
    · exact h0 e z

/-- The energy bounds the integral of a coefficient over a compact part of its chart. -/
theorem setIntegral_norm_le_sqrt_formEnergy {τ : atlas ℂ X → ℂ → ℂ}
    (hd : IsDensity fun e z => (normSq (τ e z) : ℂ)) (e : atlas ℂ X)
    (hτ : ContinuousOn (τ e) e.1.target) {S : Set ℂ} (hS : IsCompact S) (hSt : S ⊆ e.1.target) :
    ∫ z in S, ‖τ e z‖ ≤ Real.sqrt (volume.real S) * Real.sqrt (formEnergy τ) := by
  have hf : MemLp (S.indicator (τ e)) 2 volume := by
    rw [memLp_indicator_iff_restrict hS.measurableSet,
      memLp_two_iff_integrable_sq_norm ((hτ.mono hSt).aestronglyMeasurable hS.measurableSet)]
    exact ((hτ.mono hSt).norm.pow 2).integrableOn_compact hS
  have hsq : ‖hf.toLp _‖ ^ 2 = ∫ z in S, normSq (τ e z) := by
    rw [← integral_indicator hS.measurableSet, ← @inner_self_eq_norm_sq ℂ, L2.inner_def,
      RCLike.re_to_complex, ← reCLM_apply, ← reCLM.integral_comp_comm (L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with z hz
    by_cases h : z ∈ S <;>
      simp [hz, indicator, h, ← ofReal_pow, normSq_eq_norm_sq]
  calc ∫ z in S, ‖τ e z‖ = ∫ z in S, ‖S.indicator (τ e) z‖ :=
        setIntegral_congr_fun hS.measurableSet fun z hz => by simp [indicator_of_mem hz]
    _ ≤ Real.sqrt (volume.real S) * ‖hf.toLp _‖ := setIntegral_norm_le hf hS.measure_ne_top
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le
        (hsq ▸ setIntegral_le_integralForm hd (fun e z => normSq_nonneg _) e hS hSt))
        (Real.sqrt_nonneg _)

/-- The form of a test function has the energy of the function. -/
theorem formEnergy_chartForm (e : atlas ℂ X) {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hsub : tsupport φ ⊆ e.1.target) :
    formEnergy (chartForm e φ) = ∫ z, normSq (φ z) := by
  rw [formEnergy, integralForm_eq_setIntegral (isDensity_normSq_of_mem (chartForm_mem e hφ hc hsub))
    e (hc.isCompact.image_of_continuousOn (e.1.continuousOn_symm.mono hsub))
    (by rintro _ ⟨y, hy, rfl⟩; exact e.1.map_target (hsub hy))
    fun e' z _ hz => by simp [chartForm_eq_zero_of_notMem e e' hz],
    chartForm_self e hsub, integral_complex_ofReal, ofReal_re]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
    simp [image_eq_zero_of_notMem_tsupport fun h => hz (hsub h)]

end

end StableMappingClass.Moduli
