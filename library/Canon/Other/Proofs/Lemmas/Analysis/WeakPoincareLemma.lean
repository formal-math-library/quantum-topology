import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The Poincaré lemma for locally integrable forms on convex sets

A locally integrable form of degree one on a convex open set of a finite-dimensional space, closed
in the weak sense, has a locally integrable potential. The potential is the integral of the form
along segments, averaged over the starting point in a ball.

## Main results

* `Canon.exists_weakPotential`
-/

noncomputable section

open Set Function MeasureTheory Metric Module Filter Topology
open scoped ContDiff ENNReal

namespace Canon

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace WeakPoincare

/-- The point at the fraction `p.1` of the segment from `p.2` to `x`. -/
def segmentPoint (p : ℝ × V) (x : V) : V := p.2 + p.1 • (x - p.2)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The point of a segment depends continuously on the data. -/
theorem continuous_segmentPoint : Continuous fun q : (ℝ × V) × V => segmentPoint q.1 q.2 := by
  unfold segmentPoint
  fun_prop

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Segments of a convex set stay in it. -/
theorem segmentPoint_mem {U : Set V} (hc : Convex ℝ U) {p : ℝ × V} {x : V}
    (ht : p.1 ∈ Icc (0 : ℝ) 1) (hy : p.2 ∈ U) (hx : x ∈ U) : segmentPoint p x ∈ U :=
  hc.add_smul_sub_mem hy hx ht

/-- Integrals of a non-negative function along a dilation followed by a translation. -/
theorem lintegral_affine {g : V → ℝ≥0∞} (hg : Measurable g) (c : V) {s : ℝ} (hs : s ≠ 0) :
    ∫⁻ x, g (c + s • x) ∂μ = ENNReal.ofReal |(s ^ finrank ℝ V)⁻¹| * ∫⁻ x, g x ∂μ := by
  rw [← lintegral_map (f := fun x => g (c + x)) (hg.comp (measurable_const_add c))
    (measurable_const_smul s), Measure.map_addHaar_smul μ hs, lintegral_smul_measure,
    lintegral_add_left_eq_self g c, smul_eq_mul]

/-- Integrals along a dilation followed by a translation. -/
theorem integral_segmentPoint (f : V → E) {p : ℝ × V} (ht : 0 < p.1) :
    ∫ x, f (segmentPoint p x) ∂μ = (p.1⁻¹) ^ finrank ℝ V • ∫ z, f z ∂μ := by
  have h : ∀ x, segmentPoint p x = (p.2 - p.1 • p.2) + p.1 • x := fun x => by
    simp only [segmentPoint, smul_sub]
    abel
  simp only [h]
  rw [Measure.integral_comp_smul μ (fun x => f ((p.2 - p.1 • p.2) + x)),
    integral_add_left_eq_self f, abs_of_pos (by positivity), inv_pow]

/-- A dilation multiplies an integral by a bounded factor when its ratio is at least `1 / 2`. -/
theorem lintegral_affine_le {g : V → ℝ≥0∞} (hg : Measurable g) (c : V) {s : ℝ}
    (hs : 1 / 2 ≤ s) :
    ∫⁻ x, g (c + s • x) ∂μ ≤ 2 ^ finrank ℝ V * ∫⁻ x, g x ∂μ := by
  rw [lintegral_affine hg c (by linarith : s ≠ 0)]
  gcongr
  refine (ENNReal.ofReal_le_ofReal (q := (2 : ℝ) ^ finrank ℝ V) ?_).trans_eq ?_
  · rw [abs_of_pos (by positivity), ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (inv_le_of_inv_le₀ two_pos (by linarith)) _
  · rw [ENNReal.ofReal_pow two_pos.le, ENNReal.ofReal_ofNat]

variable {U B K : Set V}

omit [NormedSpace ℝ E] in
/-- A locally integrable function, composed with the segments between two compact sets, is
integrable. -/
theorem integrableOn_comp_segmentPoint (hc : Convex ℝ U) (hB : IsCompact B) (hBU : B ⊆ U)
    (hK : IsCompact K) (hKU : K ⊆ U) {f : V → E} (hf : StronglyMeasurable f)
    (hfU : LocallyIntegrableOn f U μ) :
    Integrable (fun q : (ℝ × V) × V => f (segmentPoint q.1 q.2))
      (((volume.restrict (Ioc 0 1)).prod (μ.restrict B)).prod (μ.restrict K)) := by
  refine ⟨(hf.comp_measurable continuous_segmentPoint.measurable).aestronglyMeasurable, ?_⟩
  set C := (fun q : (ℝ × V) × V => segmentPoint q.1 q.2) '' ((Icc 0 1 ×ˢ B) ×ˢ K) with hC
  have hCc : IsCompact C := ((isCompact_Icc.prod hB).prod hK).image continuous_segmentPoint
  have hCU : C ⊆ U := by
    rintro _ ⟨q, ⟨⟨ht, hy⟩, hx⟩, rfl⟩
    exact segmentPoint_mem hc ht (hBU hy) (hKU hx)
  set g := C.indicator fun z => ‖f z‖ₑ
  have hg : Measurable g := hf.enorm.indicator hCc.measurableSet
  have hfin : ∫⁻ z, g z ∂μ < ⊤ := by
    rw [lintegral_indicator hCc.measurableSet]
    exact (hfU.integrableOn_compact_subset hCU hCc).2
  have hgm : Measurable fun q : (ℝ × V) × V => g (segmentPoint q.1 q.2) :=
    hg.comp continuous_segmentPoint.measurable
  -- the two halves of the segments
  have hbound : ∀ t ∈ Ioc (0 : ℝ) 1, ∫⁻ y in B, ∫⁻ x in K, g (segmentPoint (t, y) x) ∂μ ∂μ ≤
      (μ B + μ K) * (2 ^ finrank ℝ V * ∫⁻ z, g z ∂μ) := by
    intro t ht
    rw [add_mul]
    rcases le_total (1 / 2) t with h | h
    · refine le_add_right ((setLIntegral_mono measurable_const fun y _ => ?_).trans_eq
        ((setLIntegral_const _ _).trans (mul_comm _ _)))
      refine (setLIntegral_le_lintegral _ _).trans (le_of_eq_of_le ?_
        (lintegral_affine_le hg (y - t • y) h))
      exact lintegral_congr fun x => congrArg g (by simp only [segmentPoint, smul_sub]; abel)
    · refine le_add_left ?_
      rw [lintegral_lintegral_swap (f := fun y x => g (segmentPoint (t, y) x))
        ((hgm.comp (Measurable.prodMk
          (measurable_const.prodMk measurable_fst) measurable_snd)).aemeasurable)]
      refine ((setLIntegral_mono measurable_const fun x _ => ?_).trans_eq
        ((setLIntegral_const _ _).trans (mul_comm _ _)))
      refine (setLIntegral_le_lintegral _ _).trans (le_of_eq_of_le ?_
        (lintegral_affine_le hg (t • x) (by linarith : 1 / 2 ≤ 1 - t)))
      exact lintegral_congr fun y => congrArg g (by
        simp only [segmentPoint, smul_sub, sub_smul, one_smul]; abel)
  rw [hasFiniteIntegral_iff_enorm]
  calc _ ≤ ∫⁻ q, g (segmentPoint q.1 q.2)
        ∂(((volume.restrict (Ioc 0 1)).prod (μ.restrict B)).prod (μ.restrict K)) := by
        refine lintegral_mono_ae ?_
        rw [Measure.prod_restrict, Measure.prod_restrict]
        filter_upwards [ae_restrict_mem ((measurableSet_Ioc.prod hB.measurableSet).prod
          hK.measurableSet)] with q hq
        simp only [g]
        rw [indicator_of_mem]
        exact ⟨q, ⟨⟨Ioc_subset_Icc_self hq.1.1, hq.1.2⟩, hq.2⟩, rfl⟩
    _ = ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ y in B, ∫⁻ x in K, g (segmentPoint (t, y) x) ∂μ ∂μ := by
        rw [lintegral_prod _ hgm.aemeasurable,
          lintegral_prod _ hgm.lintegral_prod_right'.aemeasurable]
    _ ≤ (μ B + μ K) * (2 ^ finrank ℝ V * ∫⁻ z, g z ∂μ) := by
        refine (setLIntegral_mono measurable_const hbound).trans_eq ?_
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.add_lt_top.2 ⟨hB.measure_lt_top, hK.measure_lt_top⟩)
        (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofNat_lt_top) hfin)

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] in
/-- A continuous function with compact support times a locally integrable one. -/
theorem integrable_smul_of_support {α : Type*} [TopologicalSpace α] [T2Space α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [SecondCountableTopology α] {ν : Measure α}
    {W S : Set α} (hS : IsCompact S) (hSW : S ⊆ W) {c : α → ℝ} (hc : Continuous c)
    (h0 : ∀ z ∉ S, c z = 0) {f : α → E} (hf : LocallyIntegrableOn f W ν) :
    Integrable (fun z => c z • f z) ν :=
  ((hf.integrableOn_compact_subset hSW hS).continuousOn_smul hc.continuousOn hS
    ).integrable_of_forall_notMem_eq_zero fun z hz => by rw [h0 z hz, zero_smul]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] in
/-- An integrable family of linear maps at a bounded continuous argument is integrable. -/
theorem integrable_apply {α W : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [SecondCountableTopology α] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ν : Measure α} {S : Set α} (hS : IsCompact S) (hmem : ∀ᵐ q ∂ν, q ∈ S) {f : α → W →L[ℝ] E}
    (hf : Integrable f ν) {c : α → W} (hc : Continuous c) :
    Integrable (fun q => f q (c q)) ν := by
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hc.continuousOn
  refine (hf.norm.mul_const M).mono'
    (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
    (hf.1.prodMk hc.aestronglyMeasurable)) ?_
  filter_upwards [hmem] with q hq
  exact ((f q).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM q hq) (norm_nonneg _))

/-- The density that the change of variables along the segments produces. -/
def rayKernel (m : ℕ) (φ : V → ℝ) (p : ℝ × V) (z : V) : ℝ :=
  (p.1⁻¹) ^ (m + 1) * (fderiv ℝ φ (p.2 + p.1⁻¹ • (z - p.2)) (p.1⁻¹ • (z - p.2)) +
    m * φ (p.2 + p.1⁻¹ • (z - p.2)))

variable {φ : V → ℝ}

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The inverse of the map to a point of a segment. -/
theorem add_inv_smul_segmentPoint {p : ℝ × V} (ht : p.1 ≠ 0) (x : V) :
    p.2 + p.1⁻¹ • (segmentPoint p x - p.2) = x := by
  rw [segmentPoint, add_sub_cancel_left, inv_smul_smul₀ ht, add_sub_cancel]

/-- The change of variables along a segment. -/
theorem integral_rayKernel_smul {m : ℕ} (hm : finrank ℝ V = m + 1) (f : V → E) {p : ℝ × V}
    (ht : 0 < p.1) :
    ∫ z, rayKernel m φ p z • f z ∂μ =
      ∫ x, (fderiv ℝ φ x (x - p.2) + m * φ x) • f (segmentPoint p x) ∂μ := by
  calc ∫ z, rayKernel m φ p z • f z ∂μ
      = (p.1⁻¹) ^ finrank ℝ V • ∫ z, (fderiv ℝ φ (p.2 + p.1⁻¹ • (z - p.2)) (p.1⁻¹ • (z - p.2)) +
          m * φ (p.2 + p.1⁻¹ • (z - p.2))) • f z ∂μ := by
        rw [← integral_smul, hm]
        exact integral_congr_ae (ae_of_all _ fun z => by simp only [rayKernel, mul_smul])
    _ = _ := by
        rw [← integral_segmentPoint (μ := μ) _ ht]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [add_inv_smul_segmentPoint ht.ne']
        rw [segmentPoint, add_sub_cancel_left, inv_smul_smul₀ ht.ne']

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Where the test function vanishes, so does the density. -/
theorem rayKernel_eq_zero {m : ℕ} {p : ℝ × V} {z : V}
    (h : p.2 + p.1⁻¹ • (z - p.2) ∉ tsupport φ) : rayKernel m φ p z = 0 := by
  simp [rayKernel, image_eq_zero_of_notMem_tsupport h, fderiv_of_notMem_tsupport ℝ h]

/-- The density is measurable in all variables. -/
theorem measurable_rayKernel (hφ : ContDiff ℝ ∞ φ) (m : ℕ) :
    StronglyMeasurable fun q : (ℝ × V) × V => rayKernel m φ q.1 q.2 := by
  have := hφ.continuous
  have := hφ.continuous_fderiv (by simp)
  have h : Continuous fun q : ℝ × V × V => q.1 ^ (m + 1) *
      (fderiv ℝ φ (q.2.1 + q.1 • (q.2.2 - q.2.1)) (q.1 • (q.2.2 - q.2.1)) +
        m * φ (q.2.1 + q.1 • (q.2.2 - q.2.1))) := by fun_prop
  exact h.stronglyMeasurable.comp_measurable
    ((measurable_inv.comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Along a ray the density integrates to minus the test function. -/
theorem integral_rayKernel (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (m : ℕ) {y z : V}
    (hzy : z ≠ y) : ∫ t in Ioc (0 : ℝ) 1, rayKernel m φ (t, y) z = -φ z := by
  obtain ⟨R, hR, hsR⟩ := hs.isCompact.isBounded.subset_closedBall_lt 0 y
  set δ := min 1 (‖z - y‖ / (R + 1))
  have hδ : 0 < δ := lt_min one_pos (div_pos (norm_pos_iff.2 (sub_ne_zero.2 hzy)) (by linarith))
  have hzero : ∀ t : ℝ, 0 < t → t ≤ δ → y + t⁻¹ • (z - y) ∉ tsupport φ := by
    intro t ht htδ hmem
    have h₁ := mem_closedBall_iff_norm.1 (hsR hmem)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_pos.2 ht).le,
      inv_mul_le_iff₀ ht] at h₁
    have h₂ := htδ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith)] at h₂
    nlinarith
  set G : ℝ → ℝ := fun t => (t⁻¹) ^ m * φ (y + t⁻¹ • (z - y))
  have hderiv : ∀ t ∈ Icc δ (1 : ℝ), HasDerivAt G (-rayKernel m φ (t, y) z) t := by
    intro t ht
    have ht0 : t ≠ 0 := (hδ.trans_le ht.1).ne'
    have h₂ := ((hφ.differentiable (by simp)) (y + t⁻¹ • (z - y))).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_inv ht0).smul_const (z - y)).const_add y)
    refine (((hasDerivAt_inv ht0).pow m).mul h₂).congr_deriv ?_
    simp only [rayKernel, map_smul, smul_eq_mul, Function.comp_apply]
    rcases m with _ | j
    · simp
      ring
    · simp only [Pi.pow_apply]
      push_cast
      ring
  have hcont : ContinuousOn (fun t => rayKernel m φ (t, y) z) (Icc δ 1) := by
    have hinv : ContinuousOn (fun t : ℝ => t⁻¹) (Icc δ 1) :=
      continuousOn_id.inv₀ fun t ht => (hδ.trans_le ht.1).ne'
    have := hφ.continuous
    have := hφ.continuous_fderiv (by simp)
    have h : Continuous fun s : ℝ => s ^ (m + 1) *
        (fderiv ℝ φ (y + s • (z - y)) (s • (z - y)) + m * φ (y + s • (z - y))) := by fun_prop
    exact h.comp_continuousOn hinv
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := G) (f' := fun t => -rayKernel m φ (t, y) z)
    (fun t ht => hderiv t (uIcc_of_le hδ1 ▸ ht))
    (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hδ1]; exact hcont.neg))
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_of_le hδ1] at key
  have hG : G δ = 0 := by
    simp [G, image_eq_zero_of_notMem_tsupport (hzero δ hδ le_rfl)]
  have hG1 : G 1 = φ z := by simp [G]
  rw [hG, hG1, sub_zero] at key
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
    (Ioc_subset_Ioc_left hδ.le) fun t ht => rayKernel_eq_zero (hzero t ht.1.1
      (not_lt.1 fun h => ht.2 ⟨h, ht.1.2⟩))]
  linarith

/-- Weak closedness, tested on dilates of a test function times linear functions. -/
theorem integral_apply_segmentPoint (hc : Convex ℝ U) {L : V → V →L[ℝ] E}
    (hL : LocallyIntegrableOn L U μ)
    (hclosed : ∀ ψ : V → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∀ a b, ∫ v, fderiv ℝ ψ v a • L v b ∂μ = ∫ v, fderiv ℝ ψ v b • L v a ∂μ)
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (hsU : tsupport φ ⊆ U) {m : ℕ}
    (hm : finrank ℝ V = m + 1) {p : ℝ × V} (ht : p.1 ∈ Ioc (0 : ℝ) 1) (hy : p.2 ∈ U) (a : V) :
    ∫ x, fderiv ℝ φ x a • L (segmentPoint p x) (x - p.2) ∂μ =
      ∫ x, (fderiv ℝ φ x (x - p.2) + m * φ x) • L (segmentPoint p x) a ∂μ := by
  obtain ⟨t, y⟩ := p
  have ht0 : t ≠ 0 := ht.1.ne'
  set w : V → V := fun z => y + t⁻¹ • (z - y) with hw
  have hwc : Continuous w := by fun_prop
  set S := segmentPoint (t, y) '' tsupport φ
  have hS : IsCompact S :=
    hs.isCompact.image (continuous_segmentPoint.comp (Continuous.prodMk_right (t, y)))
  have hSU : S ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact segmentPoint_mem hc ⟨ht.1.le, ht.2⟩ hy (hsU hx)
  have hmem : ∀ z, w z ∈ tsupport φ → z ∈ S := fun z hz => ⟨w z, hz, by
    simp only [segmentPoint, hw, add_sub_cancel_left, smul_inv_smul₀ ht0, add_sub_cancel]⟩
  have hφ0 : ∀ z ∉ S, φ (w z) = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz (hmem z h)
  have hD0 : ∀ z ∉ S, fderiv ℝ φ (w z) = 0 := fun z hz =>
    fderiv_of_notMem_tsupport ℝ fun h => hz (hmem z h)
  have hφc := hφ.continuous
  have hDc := hφ.continuous_fderiv (by simp)
  have hLb : ∀ b, LocallyIntegrableOn (fun z => L z b) U μ := fun b x hx =>
    let ⟨N, hN, hi⟩ := hL x hx
    ⟨N, hN, (ContinuousLinearMap.apply ℝ E b).integrable_comp hi⟩
  let bas := Module.finBasis ℝ V
  let coo : Fin (finrank ℝ V) → V →L[ℝ] ℝ := fun i => (bas.coord i).toContinuousLinearMap
  have hsum : ∀ v, ∑ i, coo i v • bas i = v := bas.sum_repr
  set ψ : Fin (finrank ℝ V) → V → ℝ := fun i z => φ (w z) * coo i (z - y)
  have hder : ∀ i z v, fderiv ℝ (ψ i) z v =
      t⁻¹ * fderiv ℝ φ (w z) v * coo i (z - y) + φ (w z) * coo i v := by
    intro i z v
    have h₁ := ((hφ.differentiable (by simp)) (w z)).hasFDerivAt.comp z
      ((((hasFDerivAt_id z).sub_const y).const_smul t⁻¹).const_add y)
    have h₂ := (coo i).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const y)
    rw [show fderiv ℝ (ψ i) z = _ from (h₁.mul h₂).fderiv]
    simp
    ring
  have hψ0 : ∀ i, ∀ z ∉ S, ψ i z = 0 := fun i z hz => by simp [ψ, hφ0 z hz]
  have hψs : ∀ i, tsupport (ψ i) ⊆ S := fun i => closure_minimal
    (fun z hz => by_contra fun h => hz (hψ0 i z h)) hS.isClosed
  have hψsmooth : ∀ i, ContDiff ℝ ∞ (ψ i) := fun i => (hφ.comp (contDiff_const.add
    ((contDiff_id.sub contDiff_const).const_smul t⁻¹))).mul
      ((coo i).contDiff.comp (contDiff_id.sub contDiff_const))
  have hint : ∀ {c : V → ℝ}, Continuous c → (∀ z ∉ S, c z = 0) → ∀ b,
      Integrable (fun z => c z • L z b) μ := fun hc' h0 b =>
    integrable_smul_of_support hS hSU hc' h0 (hLb b)
  have hDint : ∀ i v b, Integrable (fun z => fderiv ℝ (ψ i) z v • L z b) μ := fun i v b =>
    hint (((hψsmooth i).continuous_fderiv (by simp)).clm_apply continuous_const)
      (fun z hz => by rw [fderiv_of_notMem_tsupport ℝ fun h => hz (hψs i h)]; rfl) b
  have key := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hclosed (ψ i) (hψsmooth i)
    (HasCompactSupport.intro hS (hψ0 i)) ((hψs i).trans hSU) a (bas i)
  rw [← integral_finsetSum _ fun i _ => hDint i _ _,
    ← integral_finsetSum _ fun i _ => hDint i _ _] at key
  have hl : ∀ z, ∑ i, fderiv ℝ (ψ i) z a • L z (bas i) =
      L z ((t⁻¹ * fderiv ℝ φ (w z) a) • (z - y)) + φ (w z) • L z a := by
    intro z
    simp only [hder, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, ← map_smul,
      ← map_sum, hsum]
    rw [map_add]
  have hr : ∀ z, ∑ i, fderiv ℝ (ψ i) z (bas i) • L z a =
      (t⁻¹ * fderiv ℝ φ (w z) (z - y) + (m + 1) * φ (w z)) • L z a := by
    intro z
    rw [← Finset.sum_smul]
    congr 1
    simp only [hder, Finset.sum_add_distrib]
    congr 1
    · conv_rhs => rw [← hsum (z - y), map_sum]
      simp only [map_smul, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    · simp [coo, Finset.sum_const, hm]
  simp only [hl, hr] at key
  have hI : ∀ {c : V → V}, Continuous c → (∀ z ∉ S, c z = 0) →
      Integrable (fun z => L z (c z)) μ := fun hc' h0 =>
    IntegrableOn.integrable_of_forall_notMem_eq_zero (s := S)
      (integrable_apply hS (ae_restrict_mem hS.measurableSet)
        (hL.integrableOn_compact_subset hSU hS) hc') fun z hz => by rw [h0 z hz, map_zero]
  have hA : Integrable (fun z => L z ((t⁻¹ * fderiv ℝ φ (w z) a) • (z - y))) μ :=
    hI (by fun_prop) fun z hz => by simp [hD0 z hz]
  have hB : Integrable (fun z => φ (w z) • L z a) μ := hint (by fun_prop) hφ0 a
  have hR : Integrable (fun z => (fderiv ℝ φ (w z) (t⁻¹ • (z - y)) + m * φ (w z)) • L z a) μ :=
    hint (by fun_prop) (fun z hz => by simp [hD0 z hz, hφ0 z hz]) a
  have hsplit : ∀ z, (t⁻¹ * fderiv ℝ φ (w z) (z - y) + (m + 1) * φ (w z)) • L z a =
      (fderiv ℝ φ (w z) (t⁻¹ • (z - y)) + m * φ (w z)) • L z a + φ (w z) • L z a := fun z => by
    rw [← add_smul, map_smul, smul_eq_mul]
    ring_nf
  simp only [hsplit] at key
  rw [integral_add hA hB, integral_add hR hB] at key
  have key' := congrArg (fun e : E => (t⁻¹) ^ finrank ℝ V • e) (add_right_cancel key)
  simp only [← integral_segmentPoint (μ := μ) (p := (t, y)) _ ht.1] at key'
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) (key'.trans
    (integral_congr_ae (ae_of_all _ fun x => ?_)))
  · have hwx : w (segmentPoint (t, y) x) = x := add_inv_smul_segmentPoint (p := (t, y)) ht0 x
    simp only [hwx]
    rw [mul_comm t⁻¹, mul_smul, map_smul, segmentPoint, add_sub_cancel_left, inv_smul_smul₀ ht0]
  · have hwx : w (segmentPoint (t, y) x) = x := add_inv_smul_segmentPoint (p := (t, y)) ht0 x
    simp only [hwx]
    rw [segmentPoint, add_sub_cancel_left, inv_smul_smul₀ ht0]

/-- The changed variables give an integrable function. -/
theorem integrable_rayKernel_smul (hc : Convex ℝ U) (hB : IsCompact B) (hBU : B ⊆ U)
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (hsU : tsupport φ ⊆ U) {m : ℕ}
    (hm : finrank ℝ V = m + 1) {f : V → E} (hf : StronglyMeasurable f)
    (hfU : LocallyIntegrableOn f U μ) :
    Integrable (fun q : (ℝ × V) × V => rayKernel m φ q.1 q.2 • f q.2)
      (((volume.restrict (Ioc 0 1)).prod (μ.restrict B)).prod μ) := by
  have hmeas : AEStronglyMeasurable (fun q : (ℝ × V) × V => rayKernel m φ q.1 q.2 • f q.2)
      (((volume.restrict (Ioc 0 1)).prod (μ.restrict B)).prod μ) :=
    ((measurable_rayKernel hφ m).smul (hf.comp_measurable measurable_snd)).aestronglyMeasurable
  have hmem : ∀ᵐ p ∂(volume.restrict (Ioc (0 : ℝ) 1)).prod (μ.restrict B),
      p.1 ∈ Ioc (0 : ℝ) 1 ∧ p.2 ∈ B := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod hB.measurableSet)
  refine (integrable_prod_iff hmeas).2 ⟨?_, ?_⟩
  · filter_upwards [hmem] with p hp
    refine integrable_smul_of_support (hs.isCompact.image (continuous_segmentPoint.comp
      (Continuous.prodMk_right p))) (W := U) ?_ ?_ (fun z hz => rayKernel_eq_zero fun h =>
        hz ⟨_, h, ?_⟩) hfU
    · rintro _ ⟨x, hx, rfl⟩
      exact segmentPoint_mem hc (Ioc_subset_Icc_self hp.1) (hBU hp.2) (hsU hx)
    · have := hφ.continuous
      have := hφ.continuous_fderiv (by simp)
      unfold rayKernel
      fun_prop
    · show segmentPoint p (p.2 + p.1⁻¹ • (z - p.2)) = z
      rw [segmentPoint, add_sub_cancel_left, smul_inv_smul₀ hp.1.1.ne', add_sub_cancel]
  · have hcont : Continuous fun q : (ℝ × V) × V =>
        fderiv ℝ φ q.2 (q.2 - q.1.2) + m * φ q.2 := by
      have := hφ.continuous
      have := hφ.continuous_fderiv (by simp)
      fun_prop
    have hK := integrableOn_comp_segmentPoint hc hB hBU hs.isCompact hsU hf hfU
    have hI := ((hK.norm.bdd_mul (f := fun q => |fderiv ℝ φ q.2 (q.2 - q.1.2) + m * φ q.2|)
      hcont.abs.aestronglyMeasurable (c := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hB).prod
        hs.isCompact |>.exists_bound_of_continuousOn hcont.abs.continuousOn |>.choose) ?_))
    · refine hI.integral_prod_left.congr ?_
      filter_upwards [hmem] with p hp
      have hpos : 0 < p.1⁻¹ := inv_pos.2 hp.1.1
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        simp [image_eq_zero_of_notMem_tsupport hx, fderiv_of_notMem_tsupport ℝ hx]]
      simp only [rayKernel, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_pos (pow_pos hpos (m + 1)), mul_assoc]
      rw [integral_const_mul, ← hm, ← smul_eq_mul, ← integral_segmentPoint (μ := μ) _ hp.1.1]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [add_inv_smul_segmentPoint hp.1.1.ne']
      rw [segmentPoint, add_sub_cancel_left, inv_smul_smul₀ hp.1.1.ne']
    · rw [Measure.prod_restrict, Measure.prod_restrict]
      filter_upwards [ae_restrict_mem ((measurableSet_Ioc.prod hB.measurableSet).prod
        hs.isCompact.measurableSet)] with q hq
      exact (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hB).prod hs.isCompact
        |>.exists_bound_of_continuousOn hcont.abs.continuousOn).choose_spec q
          ⟨⟨Ioc_subset_Icc_self hq.1.1, hq.1.2⟩, hq.2⟩

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
/-- A sum of images under linear maps of integrable functions is integrable. -/
theorem integrable_sum_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    {ν : Measure V} (T : Fin n → E →L[ℝ] F) {g : Fin n → V → E}
    (hg : ∀ i, Integrable (g i) ν) : Integrable (fun v => ∑ i, T i (g i v)) ν :=
  integrable_finsetSum _ fun i _ => (T i).integrable_comp (hg i)

omit [BorelSpace V] [μ.IsAddHaarMeasure] in
/-- A family of linear maps is locally integrable when it is so at each vector. -/
theorem locallyIntegrableOn_of_apply (hU : IsOpen U) {L : V → V →L[ℝ] E}
    (hL : ∀ b, LocallyIntegrableOn (fun v => L v b) U μ) : LocallyIntegrableOn L U μ := by
  refine (locallyIntegrableOn_iff hU.isLocallyClosed).2 fun K hKU hK => ?_
  let bas := Module.finBasis ℝ V
  have hsum : ∀ v, (∑ i, ContinuousLinearMap.smulRightL ℝ V E
      (bas.coord i).toContinuousLinearMap (L v (bas i))) = L v := fun v => by
    refine ContinuousLinearMap.ext fun X => ?_
    calc _ = ∑ i, bas.repr X i • L v (bas i) := by simp
      _ = L v (∑ i, bas.repr X i • bas i) := by simp only [map_sum, map_smul]
      _ = L v X := by rw [bas.sum_repr]
  have hi := integrable_sum_comp (ν := μ.restrict K)
    (fun i => ContinuousLinearMap.smulRightL ℝ V E (bas.coord i).toContinuousLinearMap)
    fun i => (hL (bas i)).integrableOn_compact_subset hKU hK
  simp only [hsum] at hi
  exact hi

end WeakPoincare

open WeakPoincare

variable [CompleteSpace E]

/-- The Poincaré lemma for locally integrable forms of degree one on an open convex set. -/
theorem exists_weakPotential [Nontrivial V] {U : Set V} (hU : IsOpen U) (hc : Convex ℝ U)
    {L : V → V →L[ℝ] E} (hLb : ∀ b, LocallyIntegrableOn (fun v => L v b) U μ)
    (hclosed : ∀ φ : V → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∀ a b, ∫ v, fderiv ℝ φ v a • L v b ∂μ = ∫ v, fderiv ℝ φ v b • L v a ∂μ) :
    ∃ F : V → E, LocallyIntegrableOn F U μ ∧
      ∀ φ : V → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
        ∀ a, ∫ v, φ v • L v a ∂μ = -∫ v, fderiv ℝ φ v a • F v ∂μ := by
  have hL := locallyIntegrableOn_of_apply hU hLb
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · refine ⟨0, fun x hx => hx.elim, fun φ _ _ hsU a => ?_⟩
    have : φ = 0 := tsupport_eq_empty_iff.1 (subset_empty_iff.1 hsU)
    simp [this]
  obtain ⟨r, hr, hB⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx₀)
  set B := closedBall x₀ r
  have hBc : IsCompact B := isCompact_closedBall _ _
  have hμB : μ.real B ≠ 0 :=
    (ENNReal.toReal_pos (measure_closedBall_pos μ x₀ hr).ne' hBc.measure_lt_top.ne).ne'
  -- a strongly measurable representative
  have hmk := hL.aestronglyMeasurable
  set L₀ := U.indicator (hmk.mk L) with hL₀
  have hL₀m : StronglyMeasurable L₀ := hmk.stronglyMeasurable_mk.indicator hU.measurableSet
  have hae : L₀ =ᵐ[μ.restrict U] L := by
    filter_upwards [hmk.ae_eq_mk, ae_restrict_mem hU.measurableSet] with x hx hxU
    simp [hL₀, indicator_of_mem hxU, hx]
  have hL₀U : LocallyIntegrableOn L₀ U μ := fun x hx => by
    obtain ⟨N, hN, hi⟩ := hL x hx
    refine ⟨N ∩ U, inter_mem hN self_mem_nhdsWithin, (hi.mono_set inter_subset_left).congr ?_⟩
    exact ae_mono (Measure.restrict_mono inter_subset_right le_rfl) hae.symm
  have hswap : ∀ {g : V → ℝ} {b : V}, (∀ x ∉ U, g x = 0) →
      ∫ v, g v • L v b ∂μ = ∫ v, g v • L₀ v b ∂μ := fun {g b} hg => by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (f := fun v => g v • L v b)
        fun x hx => by rw [hg x hx, zero_smul],
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (f := fun v => g v • L₀ v b)
        fun x hx => by rw [hg x hx, zero_smul]]
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx]
  have hclosed₀ : ∀ φ : V → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∀ a b, ∫ v, fderiv ℝ φ v a • L₀ v b ∂μ = ∫ v, fderiv ℝ φ v b • L₀ v a ∂μ := by
    intro φ hφ hs hsU a b
    have h0 : ∀ c, ∀ x ∉ U, fderiv ℝ φ x c = 0 := fun c x hx => by
      rw [fderiv_of_notMem_tsupport ℝ fun h => hx (hsU h)]; rfl
    rw [← hswap (h0 a), ← hswap (h0 b)]
    exact hclosed φ hφ hs hsU a b
  set ν : Measure (ℝ × V) := (volume.restrict (Ioc (0 : ℝ) 1)).prod (μ.restrict B)
  have hν : ∀ᵐ p ∂ν, p.1 ∈ Ioc (0 : ℝ) 1 ∧ p.2 ∈ B := by
    simp only [ν, Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod hBc.measurableSet)
  set G : (ℝ × V) × V → E := fun q => L₀ (segmentPoint q.1 q.2) (q.2 - q.1.2)
  have hG : ∀ {K : Set V}, IsCompact K → K ⊆ U → Integrable G (ν.prod (μ.restrict K)) := by
    intro K hK hKU
    refine integrable_apply (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hBc).prod hK) ?_
      (integrableOn_comp_segmentPoint hc hBc hB hK hKU hL₀m hL₀U) (by fun_prop)
    simp only [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem ((measurableSet_Ioc.prod hBc.measurableSet).prod
      hK.measurableSet)] with q hq
    exact ⟨⟨Ioc_subset_Icc_self hq.1.1, hq.1.2⟩, hq.2⟩
  set F : V → E := fun x => (μ.real B)⁻¹ • ∫ p, G (p, x) ∂ν with hF
  refine ⟨F, (locallyIntegrableOn_iff hU.isLocallyClosed).2 fun K hKU hK =>
    (hG hK hKU).integral_prod_right.smul _, fun φ hφ hs hsU a => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, finrank ℝ V = m + 1 :=
    Nat.exists_eq_add_one.2 Module.finrank_pos
  have hφc := hφ.continuous
  have hDc := hφ.continuous_fderiv (by simp)
  set K := tsupport φ
  have hK : IsCompact K := hs.isCompact
  have hK0 : ∀ x ∉ K, φ x = 0 ∧ fderiv ℝ φ x = 0 := fun x hx =>
    ⟨image_eq_zero_of_notMem_tsupport hx, fderiv_of_notMem_tsupport ℝ hx⟩
  have hDG : Integrable (fun q : (ℝ × V) × V => fderiv ℝ φ q.2 a • G q)
      (ν.prod (μ.restrict K)) := by
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
      (hDc.clm_apply continuous_const (g := fun _ => a)).continuousOn
    refine (hG hK hsU).bdd_smul M ((hDc.clm_apply continuous_const).comp
      continuous_snd).aestronglyMeasurable ?_
    exact (Measure.quasiMeasurePreserving_snd).ae ((ae_restrict_iff' hK.measurableSet).2
      (ae_of_all _ hM))
  have hLa : StronglyMeasurable fun z => L₀ z a :=
    (ContinuousLinearMap.apply ℝ E a).continuous.comp_stronglyMeasurable hL₀m
  have hLaU : LocallyIntegrableOn (fun z => L₀ z a) U μ := fun x hx =>
    let ⟨N, hN, hi⟩ := hL₀U x hx
    ⟨N, hN, (ContinuousLinearMap.apply ℝ E a).integrable_comp hi⟩
  have hk := integrable_rayKernel_smul (μ := μ) hc hBc hB hφ hs hsU hm hLa hLaU
  have hk1 := integrable_rayKernel_smul (μ := μ) (E := ℝ) hc hBc hB hφ hs hsU hm
    (f := fun _ => (1 : ℝ)) stronglyMeasurable_const
    ((locallyIntegrable_const (1 : ℝ)).locallyIntegrableOn U)
  simp only [smul_eq_mul, mul_one] at hk1
  have hray : ∀ᵐ z ∂μ, ∫ p, rayKernel m φ p z ∂ν = -(μ.real B * φ z) := by
    filter_upwards [hk1.prod_left_ae] with z hz
    rw [integral_prod_symm _ hz]
    refine (integral_congr_ae (g := fun _ => -φ z) ?_).trans ?_
    · filter_upwards [ae_restrict_of_ae
        (compl_mem_ae_iff.2 (measure_singleton z) :
          ∀ᵐ y ∂μ, y ≠ z)] with y hy
      exact integral_rayKernel hφ hs m (Ne.symm hy)
    · rw [setIntegral_const, smul_eq_mul, mul_neg]
  symm
  calc -∫ x, fderiv ℝ φ x a • F x ∂μ
      = -((μ.real B)⁻¹ • ∫ x in K, ∫ p, fderiv ℝ φ x a • G (p, x) ∂ν ∂μ) := by
        rw [← integral_smul, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          simp [(hK0 x hx).2]]
        simp only [hF, integral_smul, smul_comm (μ.real B)⁻¹]
    _ = -((μ.real B)⁻¹ • ∫ p, ∫ x, fderiv ℝ φ x a • G (p, x) ∂μ ∂ν) := by
        rw [← integral_integral_swap hDG]
        congr 2
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [(hK0 x hx).2]
    _ = -((μ.real B)⁻¹ • ∫ p, ∫ z, rayKernel m φ p z • L₀ z a ∂μ ∂ν) := by
        congr 2
        refine integral_congr_ae ?_
        filter_upwards [hν] with p hp
        rw [integral_rayKernel_smul hm _ hp.1.1]
        exact integral_apply_segmentPoint hc hL₀U hclosed₀ hφ hs hsU hm hp.1 (hB hp.2) a
    _ = -((μ.real B)⁻¹ • ∫ z, (-(μ.real B * φ z)) • L₀ z a ∂μ) := by
        rw [integral_integral_swap hk]
        congr 2
        refine integral_congr_ae ?_
        filter_upwards [hray] with z hz
        rw [integral_smul_const, hz]
    _ = ∫ v, φ v • L v a ∂μ := by
        simp only [neg_smul, mul_smul, integral_neg, integral_smul, smul_neg, neg_neg]
        rw [inv_smul_smul₀ hμB, hswap fun x hx => (hK0 x fun h => hx (hsU h)).1]

end Canon

end
