import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.MollifierKernel
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Mollification for left-invariant operators on the upper half-space

The average of a function over left translations near the unit is smooth, commutes with every
frame operator, also on weak images, and converges in square mean. Hence a square integrable
function with compact support and its weak image are approximated at once by test functions.

## Main results

* `Canon.EquivariantForm.apply_mollify`
* `Canon.EquivariantForm.exists_test_tendsto`
-/

noncomputable section

open Set Topology MeasureTheory Metric Filter InnerProductSpace
open scoped ContDiff RealInnerProductSpace ENNReal

namespace Canon.EquivariantForm

section

variable {b : ContDiffBump unitPoint} {K : Set Space}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Space → E}

/-- The average of a function over the left translations near the unit. -/
def mollify (b : ContDiffBump unitPoint) (f : Space → E) (v : Space) : E :=
  (kernelMass b)⁻¹ • ∫ y, kernel b v y • f y

/-- The set swept out from `K` by the left translations near the unit. -/
def thicken (K : Set Space) : Set Space :=
  (fun p : Space × Space ↦ p.1 + p.1 2 • (p.2 - unitPoint)) ''
    (closedBall unitPoint (1 / 2) ×ˢ K)

/-- The set swept out from a compact set is compact. -/
theorem isCompact_thicken (hK : IsCompact K) : IsCompact (thicken K) :=
  ((isCompact_closedBall _ _).prod hK).image (by fun_prop)

/-- The set swept out from a part of the upper half-space stays in it. -/
theorem thicken_subset_upperHalf (hKU : K ⊆ upperHalf) : thicken K ⊆ upperHalf := by
  rintro _ ⟨⟨q, y⟩, ⟨hq, hy⟩, rfl⟩
  have h := (abs_le.1 ((abs_two_sub_one_le q).trans (mem_closedBall.1 hq))).1
  have : (q + q 2 • (y - unitPoint)) 2 = q 2 * y 2 := by simp [unitPoint_two]; ring
  show 0 < (q + q 2 • (y - unitPoint)) 2
  rw [this]
  exact mul_pos (by linarith) (hKU hy)

/-- A set lies in the set swept out from it. -/
theorem subset_thicken : K ⊆ thicken K := fun y hy ↦
  ⟨(unitPoint, y), ⟨mem_closedBall_self (by norm_num), hy⟩, by simp [unitPoint_two]⟩

/-- A point joined by the kernel to a point of `K` lies in the set swept out from `K`. -/
theorem mem_thicken_of_kernel_ne_zero (hb : b.rOut ≤ 1 / 2) {v y : Space} (hy : y ∈ K)
    (h : kernel b v y ≠ 0) : v ∈ thicken K := by
  obtain ⟨hy0, hθ⟩ := kernel_ne_zero h
  exact ⟨(quotPoint v y, y),
    ⟨closedBall_subset_closedBall hb (ball_subset_closedBall (mem_ball_of_symmBump_ne_zero b hθ)),
      hy⟩, (sub_eq_of_quotPoint hy0.ne').symm⟩

/-- The average vanishes outside the set swept out from the support. -/
theorem mollify_eq_zero (hb : b.rOut ≤ 1 / 2) (hf0 : ∀ y ∉ K, f y = 0) {v : Space}
    (hv : v ∉ thicken K) : mollify b f v = 0 := by
  have h : ∀ y, kernel b v y • f y = 0 := fun y ↦ by
    by_cases hy : y ∈ K
    · rw [show kernel b v y = 0 from by_contra fun h ↦ hv (mem_thicken_of_kernel_ne_zero hb hy h),
        zero_smul]
    · rw [hf0 y hy, smul_zero]
  simp [mollify, h]

/-- The kernel is smooth in the second point. -/
theorem contDiff_kernel_right (hb : b.rOut ≤ 1 / 2) {v : Space} (hv : v ∈ upperHalf) :
    ContDiff ℝ ∞ (kernel b v) :=
  contDiffOn_univ.1 ((contDiffOn_kernel hb).comp (contDiff_const.prodMk contDiff_id).contDiffOn
    fun y _ ↦ ⟨hv, mem_univ y⟩)

/-- For a fixed point the kernel lives on a compact part of the upper half-space. -/
theorem exists_isCompact_kernel_support (hb : b.rOut ≤ 1 / 2) {v : Space} (hv : v ∈ upperHalf) :
    ∃ S : Set Space, IsCompact S ∧ S ⊆ upperHalf ∧ ∀ y ∉ S, kernel b v y = 0 := by
  have hq : ∀ q ∈ closedBall unitPoint (1 / 2 : ℝ), (1 / 2 : ℝ) ≤ q 2 := fun q hq ↦ by
    linarith [(abs_le.1 ((abs_two_sub_one_le q).trans (mem_closedBall.1 hq))).1]
  refine ⟨(fun q : Space ↦ unitPoint + (q 2)⁻¹ • (v - q)) '' closedBall unitPoint (1 / 2),
    (isCompact_closedBall _ _).image_of_continuousOn ?_, ?_, fun y hy ↦ by_contra fun h ↦ hy ?_⟩
  · exact continuousOn_const.add (((by fun_prop : Continuous fun q : Space ↦ q 2).continuousOn.inv₀
      fun q h ↦ by linarith [hq q h]).smul (by fun_prop))
  · rintro _ ⟨q, h, rfl⟩
    have h2 : 0 < q 2 := by linarith [hq q h]
    show 0 < (unitPoint + (q 2)⁻¹ • (v - q)) 2
    rw [show (unitPoint + (q 2)⁻¹ • (v - q)) 2 = v 2 / q 2 by
      simp [unitPoint_two]; field_simp; ring]
    exact div_pos hv h2
  · obtain ⟨hy0, hθ⟩ := kernel_ne_zero h
    refine ⟨quotPoint v y,
      closedBall_subset_closedBall hb (ball_subset_closedBall (mem_ball_of_symmBump_ne_zero b hθ)),
      ?_⟩
    have hv' : 0 < v 2 := hv
    dsimp only
    rw [quotPoint_two hy0.ne', quotPoint]
    match_scalars <;> field_simp
    all_goals ring

/-- The kernel is integrable in the second point. -/
theorem integrable_kernel (hb : b.rOut ≤ 1 / 2) {v : Space} (hv : v ∈ upperHalf) :
    Integrable (kernel b v) := by
  obtain ⟨S, hS, -, hS0⟩ := exists_isCompact_kernel_support hb hv
  exact (contDiff_kernel_right hb hv).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.intro hS hS0)

/-- A continuous multiple of an integrable function with compact support is integrable. -/
theorem integrable_smul_of_continuousOn {φ : Space → ℝ} (hφ : ContinuousOn φ K)
    (hK : IsCompact K) (hf : Integrable f) (hf0 : ∀ y ∉ K, f y = 0) :
    Integrable fun y ↦ φ y • f y :=
  (hf.integrableOn.continuousOn_smul hφ hK).integrable_of_forall_notMem_eq_zero
    fun y hy ↦ by simp [hf0 y hy]

/-- The average is smooth on the upper half-space. -/
theorem contDiffOn_mollify [CompleteSpace E] (hb : b.rOut ≤ 1 / 2) (hK : IsCompact K)
    (hf : Integrable f) (hf0 : ∀ y ∉ K, f y = 0) : ContDiffOn ℝ ∞ (mollify b f) upperHalf := by
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_closedBall_lt 0 0
  let χ : ContDiffBump (0 : Space) := ⟨R, R + 1, hR, lt_add_one R⟩
  have h := contDiffOn_convolution_right_with_param (μ := volume) (n := (⊤ : ℕ∞))
    (ContinuousLinearMap.lsmul ℝ ℝ).flip (g := fun v z ↦ χ z * kernel b v (-z)) isOpen_upperHalf
    (isCompact_closedBall (0 : Space) (R + 1))
    (fun v z _ hz ↦ by
      rw [χ.zero_of_le_dist (not_le.1 fun h ↦ hz (mem_closedBall.2 h)).le, zero_mul])
    hf.locallyIntegrable
    ((χ.contDiff.comp contDiff_snd).contDiffOn.mul ((contDiffOn_kernel hb).comp
      (contDiff_fst.prodMk contDiff_snd.neg).contDiffOn fun p hp ↦ ⟨hp.1, mem_univ _⟩))
  refine ((h.comp (contDiff_id.prodMk (contDiff_const (c := (0 : Space)))).contDiffOn
    fun v hv ↦ ⟨hv, mem_univ _⟩).const_smul (kernelMass b)⁻¹).congr fun v _ ↦ ?_
  simp only [mollify, Function.comp_apply, id, convolution_def, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.lsmul_apply, zero_sub, neg_neg]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  by_cases hy : y ∈ K
  · dsimp only
    rw [χ.one_of_mem_closedBall (by simpa using hKR hy), one_mul]
  · simp [hf0 y hy]

/-- The derivative of the kernel in the first variable is continuous. -/
theorem continuousOn_fderiv_kernel_left (hb : b.rOut ≤ 1 / 2) :
    ContinuousOn (fun p : Space × Space ↦ fderiv ℝ (fun v ↦ kernel b v p.2) p.1)
      (upperHalf ×ˢ univ) := by
  refine (((contDiffOn_kernel hb).continuousOn_fderiv_of_isOpen
    (isOpen_upperHalf.prod isOpen_univ) (by simp)).clm_comp
    (continuousOn_const (c := ContinuousLinearMap.inl ℝ Space Space))).congr fun p hp ↦ ?_
  exact (((differentiableAt_kernel hb hp.1 p.2).hasFDerivAt).comp (f := fun v ↦ (v, p.2)) p.1
    ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1))).fderiv

/-- The derivative of the average falls on the kernel. -/
theorem fderiv_mollify (hb : b.rOut ≤ 1 / 2) (hK : IsCompact K) (hf : Integrable f)
    (hf0 : ∀ y ∉ K, f y = 0) [CompleteSpace E] {v : Space} (hv : v ∈ upperHalf) (u : Space) :
    fderiv ℝ (mollify b f) v u =
      (kernelMass b)⁻¹ • ∫ y, fderiv ℝ (fun x ↦ kernel b x y) v u • f y := by
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 (isOpen_upperHalf.mem_nhds hv)
  obtain ⟨M, hM⟩ := ((isCompact_closedBall v r).prod hK).exists_bound_of_continuousOn
    ((continuousOn_fderiv_kernel_left hb).mono (prod_mono hrU (subset_univ K)))
  set F' : Space → Space → Space →L[ℝ] E :=
    fun x y ↦ (fderiv ℝ (fun x' ↦ kernel b x' y) x).smulRight (f y)
  have hD : Continuous fun y ↦ fderiv ℝ (fun x' ↦ kernel b x' y) v :=
    (continuousOn_fderiv_kernel_left hb).comp_continuous (Continuous.prodMk_right v)
      fun y ↦ ⟨hv, mem_univ y⟩
  have hmeas : AEStronglyMeasurable (F' v) volume :=
    (by fun_prop : Continuous fun p : (Space →L[ℝ] ℝ) × E ↦ p.1.smulRight p.2)
      |>.comp_aestronglyMeasurable (hD.aestronglyMeasurable.prodMk hf.aestronglyMeasurable)
  have hbound : ∀ y, ∀ x ∈ closedBall v r, ‖F' x y‖ ≤ max M 0 * ‖f y‖ := fun y x hx ↦ by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    by_cases hy : y ∈ K
    · exact mul_le_mul_of_nonneg_right ((hM (x, y) ⟨hx, hy⟩).trans (le_max_left _ _))
        (norm_nonneg _)
    · simp [hf0 y hy]
  have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume)
    (F := fun x y ↦ kernel b x y • f y) (F' := F') (x₀ := v) (bound := fun y ↦ max M 0 * ‖f y‖)
    (closedBall_mem_nhds v hr)
    (by
      filter_upwards [isOpen_upperHalf.mem_nhds hv] with x hx
      exact (contDiff_kernel_right hb hx).continuous.aestronglyMeasurable.smul
        hf.aestronglyMeasurable)
    (integrable_smul_of_continuousOn (contDiff_kernel_right hb hv).continuous.continuousOn hK hf
      hf0)
    hmeas (ae_of_all _ hbound) (hf.norm.const_mul _)
    (ae_of_all _ fun y x hx ↦ (((differentiableAt_kernel hb (hrU hx) y).comp (f := fun x' ↦ (x', y))
      x (differentiableAt_id.prodMk (differentiableAt_const y))).hasFDerivAt).smul_const (f y))
  have hint : Integrable (F' v) :=
    Integrable.mono' (hf.norm.const_mul (max M 0)) hmeas
      (ae_of_all _ fun y ↦ hbound y v (mem_closedBall_self hr.le))
  rw [show fderiv ℝ (mollify b f) v = _ from (hd.const_smul (kernelMass b)⁻¹).fderiv,
    smul_apply, ContinuousLinearMap.integral_apply hint]
  rfl

/-- The average is measurable. -/
theorem aestronglyMeasurable_mollify [CompleteSpace E] (hb : b.rOut ≤ 1 / 2) (hK : IsCompact K)
    (hf : Integrable f) (hf0 : ∀ y ∉ K, f y = 0) :
    AEStronglyMeasurable (mollify b f) halfMeasure :=
  ((contDiffOn_mollify hb hK hf hf0).continuousOn.aestronglyMeasurable
    isOpen_upperHalf.measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)

/-- The kernel is integrable in the first point for the invariant measure. -/
theorem integrable_kernel_div_cube (hb : b.rOut ≤ 1 / 2) {y : Space} (hy : y ∈ upperHalf) :
    Integrable fun v ↦ kernel b v y / v 2 ^ 3 := by
  have hS := isCompact_thicken (isCompact_singleton (x := y))
  have hSU := thicken_subset_upperHalf (singleton_subset_iff.2 hy)
  have hc : ContinuousOn (fun v ↦ kernel b v y / v 2 ^ 3) (thicken {y}) :=
    ((((contDiffOn_kernel hb).continuousOn).comp (by fun_prop : Continuous fun v : Space ↦
      (v, y)).continuousOn fun v hv ↦ ⟨hv, mem_univ y⟩).div (by fun_prop)
      fun v (hv : 0 < v 2) ↦ pow_ne_zero _ hv.ne').mono hSU
  refine (hc.integrableOn_compact hS).integrable_of_forall_notMem_eq_zero fun v hv ↦ ?_
  rw [show kernel b v y = 0 from
    by_contra fun h ↦ hv (mem_thicken_of_kernel_ne_zero hb (mem_singleton y) h), zero_div]

/-- Jensen's inequality for the average. -/
theorem sq_norm_mollify_le (hb : b.rOut ≤ 1 / 2) (hK : IsCompact K) (hf : Integrable f)
    (hf2 : Integrable fun y ↦ ‖f y‖ ^ 2) (hf0 : ∀ y ∉ K, f y = 0) {v : Space}
    (hv : v ∈ upperHalf) :
    ‖mollify b f v‖ ^ 2 ≤ (kernelMass b)⁻¹ * ∫ y, kernel b v y * ‖f y‖ ^ 2 := by
  have hC := kernelMass_pos hb
  have hcont := (contDiff_kernel_right hb hv).continuous.continuousOn (s := K)
  set a := (kernelMass b)⁻¹ * ∫ y, kernel b v y * ‖f y‖ with ha
  have hle : ‖mollify b f v‖ ≤ a := by
    rw [mollify, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hC), ha]
    refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (ae_of_all _ fun y ↦ ?_))) (inv_pos.2 hC).le
    simp [norm_smul, abs_of_nonneg (kernel_nonneg v y)]
  have i1 : Integrable fun y ↦ kernel b v y * ‖f y‖ :=
    integrable_smul_of_continuousOn hcont hK hf.norm fun y hy ↦ by simp [hf0 y hy]
  have i2 : Integrable fun y ↦ kernel b v y * ‖f y‖ ^ 2 :=
    integrable_smul_of_continuousOn hcont hK hf2 fun y hy ↦ by simp [hf0 y hy]
  have hvar : 0 ≤ ∫ y, kernel b v y * (‖f y‖ - a) ^ 2 :=
    integral_nonneg fun y ↦ mul_nonneg (kernel_nonneg v y) (sq_nonneg _)
  have hexp : (fun y ↦ kernel b v y * (‖f y‖ - a) ^ 2) = fun y ↦
      kernel b v y * ‖f y‖ ^ 2 - 2 * a * (kernel b v y * ‖f y‖) + a ^ 2 * kernel b v y := by
    funext y
    ring
  have i12 : Integrable fun y ↦ kernel b v y * ‖f y‖ ^ 2 - 2 * a * (kernel b v y * ‖f y‖) :=
    i2.sub (i1.const_mul _)
  rw [hexp, integral_add i12 ((integrable_kernel hb hv).const_mul _),
    integral_sub i2 (i1.const_mul _), integral_const_mul, integral_const_mul,
    integral_kernel hb hv] at hvar
  have hint : ∫ y, kernel b v y * ‖f y‖ = kernelMass b * a := by
    rw [ha]
    field_simp
  rw [hint] at hvar
  calc ‖mollify b f v‖ ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ ≤ _ := by
      rw [inv_mul_eq_div, le_div_iff₀ hC]
      linarith

/-- The kernel, integrated in the first variable for the invariant measure, moves the density to
the second. -/
private theorem setLIntegral_kernel_le (hb : b.rOut ≤ 1 / 2) {y : Space} (hy : y ∈ upperHalf)
    {F : ℝ≥0∞} (hF : F ≠ ⊤) :
    ∫⁻ v in upperHalf, ENNReal.ofReal (v 2 ^ 3)⁻¹ * (ENNReal.ofReal (kernel b v y) * F) ≤
      ENNReal.ofReal (4 * kernelMass b) * (ENNReal.ofReal (y 2 ^ 3)⁻¹ * F) := by
  have hy0 : 0 < y 2 := hy
  have := kernelMass_pos hb
  have hnn : ∀ v, 0 ≤ kernel b v y / v 2 ^ 3 := fun v ↦ by
    rcases eq_or_ne (kernel b v y) 0 with h | h
    · simp [h]
    · have := (kernel_heights hb h).1
      exact div_nonneg (kernel_nonneg v y) (pow_nonneg (by linarith) 3)
  calc ∫⁻ v in upperHalf, ENNReal.ofReal (v 2 ^ 3)⁻¹ * (ENNReal.ofReal (kernel b v y) * F)
      = ∫⁻ v in upperHalf, ENNReal.ofReal (kernel b v y / v 2 ^ 3) * F := by
        refine lintegral_congr fun v ↦ ?_
        rw [div_eq_mul_inv, ENNReal.ofReal_mul (kernel_nonneg v y)]
        ring
    _ ≤ ∫⁻ v, ENNReal.ofReal (kernel b v y / v 2 ^ 3) * F := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (∫ v, kernel b v y / v 2 ^ 3) * F := by
        rw [lintegral_mul_const' _ _ hF, ← ofReal_integral_eq_lintegral_ofReal
          (integrable_kernel_div_cube hb hy) (ae_of_all _ hnn)]
    _ ≤ _ := by
        rw [integral_kernel_left hy, div_eq_mul_inv, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity)]
        gcongr
        exact integral_symmBump_div_cube_le hb

/-- The mollifier is bounded in square mean for the invariant measure. -/
theorem eLpNorm_mollify_le (hb : b.rOut ≤ 1 / 2) (hK : IsCompact K) (hKU : K ⊆ upperHalf)
    (hf : MemLp f 2 halfMeasure) (hf0 : ∀ y ∉ K, f y = 0) :
    eLpNorm (mollify b f) 2 halfMeasure ≤ 2 * eLpNorm f 2 halfMeasure := by
  have hf' := integrable_of_memLp_halfMeasure hK hKU hf hf0
  have hv2 := memLp_volume_of_memLp_halfMeasure hK hKU hf hf0
  have hf2 : Integrable fun y ↦ ‖f y‖ ^ 2 := hv2.integrable_norm_pow two_ne_zero
  have hC := kernelMass_pos hb
  have e : ∀ u : Space → E, eLpNorm u 2 halfMeasure ^ 2 = ∫⁻ v, ‖u v‖ₑ ^ 2 ∂halfMeasure :=
    fun u ↦ by
      have := eLpNorm_nnreal_pow_eq_lintegral (f := u) (μ := halfMeasure)
        (two_ne_zero (α := NNReal))
      simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_ofNat] using this
  have hρ : Measurable fun v : Space ↦ ENNReal.ofReal (v 2 ^ 3)⁻¹ := by fun_prop
  have hhalf : ∀ g : Space → ℝ≥0∞, ∫⁻ v, g v ∂halfMeasure =
      ∫⁻ v in upperHalf, ENNReal.ofReal (v 2 ^ 3)⁻¹ * g v := fun g ↦
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ hρ
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) g
  set F : Space → ℝ≥0∞ := fun y ↦ ‖f y‖ₑ ^ 2
  have hpt : ∀ v ∈ upperHalf, ‖mollify b f v‖ₑ ^ 2 ≤
      ENNReal.ofReal (kernelMass b)⁻¹ * ∫⁻ y, ENNReal.ofReal (kernel b v y) * F y := by
    intro v hv
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    refine (ENNReal.ofReal_le_ofReal (sq_norm_mollify_le hb hK hf' hf2 hf0 hv)).trans_eq ?_
    have hi : Integrable fun y ↦ kernel b v y * ‖f y‖ ^ 2 :=
      integrable_smul_of_continuousOn (contDiff_kernel_right hb hv).continuous.continuousOn hK
        hf2 fun y hy ↦ by simp [hf0 y hy]
    rw [ENNReal.ofReal_mul (inv_pos.2 hC).le, ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun y ↦ mul_nonneg (kernel_nonneg v y) (sq_nonneg _))]
    congr 1
    refine lintegral_congr fun y ↦ ?_
    rw [ENNReal.ofReal_mul (kernel_nonneg v y), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hcol : ∀ y, ∫⁻ v in upperHalf,
      ENNReal.ofReal (v 2 ^ 3)⁻¹ * (ENNReal.ofReal (kernel b v y) * F y) ≤
        ENNReal.ofReal (4 * kernelMass b) * (ENNReal.ofReal (y 2 ^ 3)⁻¹ * F y) := by
    intro y
    by_cases hy : y ∈ K
    · exact setLIntegral_kernel_le hb (hKU hy) (by simp [F])
    · simp [F, hf0 y hy]
  have hkm : Measurable fun p : Space × Space ↦ kernel b p.1 p.2 := by
    have hs : Measurable (symmBump b) := (contDiff_symmBump hb).continuous.measurable
    unfold kernel
    exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
      ((hs.comp (by unfold quotPoint; fun_prop)).div (by fun_prop)) measurable_const
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow, e, e, hhalf, hhalf]
  calc ∫⁻ v in upperHalf, ENNReal.ofReal (v 2 ^ 3)⁻¹ * ‖mollify b f v‖ₑ ^ 2
      ≤ ∫⁻ v in upperHalf, ENNReal.ofReal (v 2 ^ 3)⁻¹ * (ENNReal.ofReal (kernelMass b)⁻¹ *
          ∫⁻ y, ENNReal.ofReal (kernel b v y) * F y) :=
        setLIntegral_mono' isOpen_upperHalf.measurableSet fun v hv ↦
          mul_le_mul_right (hpt v hv) _
    _ = ENNReal.ofReal (kernelMass b)⁻¹ * ∫⁻ v in upperHalf, ∫⁻ y,
          ENNReal.ofReal (v 2 ^ 3)⁻¹ * (ENNReal.ofReal (kernel b v y) * F y) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun v ↦ ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        ring
    _ = ENNReal.ofReal (kernelMass b)⁻¹ * ∫⁻ y, ∫⁻ v in upperHalf,
          ENNReal.ofReal (v 2 ^ 3)⁻¹ * (ENNReal.ofReal (kernel b v y) * F y) := by
        congr 1
        refine lintegral_lintegral_swap ?_
        exact (hρ.comp measurable_fst).aemeasurable.mul (hkm.ennreal_ofReal.aemeasurable.mul
          ((hf'.aestronglyMeasurable.comp_snd).enorm.pow_const 2))
    _ ≤ ENNReal.ofReal (kernelMass b)⁻¹ *
          ∫⁻ y, ENNReal.ofReal (4 * kernelMass b) * (ENNReal.ofReal (y 2 ^ 3)⁻¹ * F y) :=
        mul_le_mul_right (lintegral_mono hcol) _
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          ← ENNReal.ofReal_mul (inv_pos.2 hC).le, setLIntegral_eq_of_support_subset fun y hy ↦
            hKU (by_contra fun h ↦ hy (by simp [hf0 y h]))]
        congr 1
        field_simp
        norm_num

/-- The kernel only joins points that are close, uniformly on bounded sets. -/
theorem dist_le_of_kernel_ne_zero (hb : b.rOut ≤ 1 / 2) {v y : Space} (h : kernel b v y ≠ 0) :
    dist y v ≤ 4 * b.rOut * (‖v‖ + 1) := by
  obtain ⟨hy, hθ⟩ := kernel_ne_zero h
  obtain ⟨q, hqdef⟩ : ∃ q, q = quotPoint v y := ⟨_, rfl⟩
  rw [← hqdef] at hθ
  have hq : dist q unitPoint ≤ b.rOut := (mem_ball_of_symmBump_ne_zero b hθ).le
  have hq2 := (two_mem_Ioo_of_symmBump_ne_zero hb hθ).1
  have hq0 : 0 < q 2 := by linarith
  have h1 : |q 2 - 1| ≤ b.rOut := (abs_two_sub_one_le q).trans hq
  have hv : v = q + q 2 • (y - unitPoint) := hqdef ▸ sub_eq_of_quotPoint hy.ne'
  have heq : y - v = ((q 2)⁻¹ - 1) • v + (q 2)⁻¹ • (q 2 • unitPoint - q) := by
    rw [hv]
    match_scalars <;> field_simp
    all_goals ring
  have hinv : (q 2)⁻¹ ≤ 2 := (inv_le_comm₀ hq0 two_pos).2 (by linarith)
  have ha : |(q 2)⁻¹ - 1| ≤ 2 * b.rOut := by
    rw [show (q 2)⁻¹ - 1 = (q 2)⁻¹ * (1 - q 2) by field_simp, abs_mul, abs_of_pos (inv_pos.2 hq0),
      abs_sub_comm]
    exact mul_le_mul hinv h1 (abs_nonneg _) two_pos.le
  have hw : ‖q 2 • unitPoint - q‖ ≤ 2 * b.rOut := by
    rw [show q 2 • unitPoint - q = (q 2 - 1) • unitPoint - (q - unitPoint) by module]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, ← dist_eq_norm,
      show ‖unitPoint‖ = 1 by simp [unitPoint, PiLp.norm_single]]
    linarith
  rw [dist_eq_norm, heq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hq0)]
  have := mul_le_mul_of_nonneg_right ha (norm_nonneg v)
  have := mul_le_mul hinv hw (norm_nonneg _) two_pos.le
  nlinarith [b.rOut_pos, norm_nonneg v]

/-- The mollifiers converge to the identity on continuous functions with compact support. -/
theorem tendsto_eLpNorm_mollify_sub_of_continuous [CompleteSpace E]
    {b : ℕ → ContDiffBump unitPoint} (hb : ∀ n, (b n).rOut ≤ 1 / 2)
    (hb0 : Tendsto (fun n ↦ (b n).rOut) atTop (𝓝 0)) {c : Space → E} (hc : Continuous c)
    (hcs : HasCompactSupport c) (hcU : tsupport c ⊆ upperHalf) :
    Tendsto (fun n ↦ eLpNorm (mollify (b n) c - c) 2 halfMeasure) atTop (𝓝 0) := by
  set S := thicken (tsupport c) with hS
  have hSc : IsCompact S := isCompact_thicken hcs
  have hSU : S ⊆ upperHalf := thicken_subset_upperHalf hcU
  have hμ : halfMeasure S ^ (1 / (2 : ℝ≥0∞).toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by simp) (halfMeasure_lt_top_of_isCompact hSc hSU).ne
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨η, hη, hηε⟩ : ∃ η : ℝ, 0 < η ∧
      ENNReal.ofReal η * halfMeasure S ^ (1 / (2 : ℝ≥0∞).toReal) ≤ ε := by
    have h := ENNReal.Tendsto.mul_const (b := halfMeasure S ^ (1 / (2 : ℝ≥0∞).toReal))
      ((ENNReal.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
      (Or.inr hμ)
    rw [ENNReal.ofReal_zero, zero_mul] at h
    exact (eventually_mem_nhdsWithin.and (h.eventually_le_const hε)).exists
  obtain ⟨δ, hδ, hcδ⟩ := Metric.uniformContinuous_iff.1
    (hcs.uniformContinuous_of_continuous hc) η hη
  obtain ⟨R, hR⟩ := hSc.isBounded.exists_norm_le
  have hsmall : ∀ᶠ n in atTop, 4 * (b n).rOut * (max R 0 + 1) < δ := by
    have h : Tendsto (fun n ↦ 4 * (b n).rOut * (max R 0 + 1)) atTop (𝓝 0) := by
      simpa using (hb0.const_mul 4).mul_const (max R 0 + 1)
    exact h.eventually_lt_const hδ
  filter_upwards [hsmall] with n hn
  have hc0 : ∀ y ∉ tsupport c, c y = 0 := fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
  have hci : Integrable c := hc.integrable_of_hasCompactSupport hcs
  have hbound : ∀ v, ‖(mollify (b n) c - c) v‖ ≤ ‖S.indicator (fun _ ↦ η) v‖ := fun v ↦ by
    by_cases hv : v ∈ S
    · have hvU := hSU hv
      have hC := kernelMass_pos (hb n)
      have hk := (contDiff_kernel_right (hb n) hvU).continuous.continuousOn (s := tsupport c)
      have i1 : Integrable fun y ↦ kernel (b n) v y • c y :=
        integrable_smul_of_continuousOn hk hcs hci hc0
      have i2 : Integrable fun y ↦ kernel (b n) v y • c v :=
        (integrable_kernel (hb n) hvU).smul_const _
      have he : mollify (b n) c v - c v =
          (kernelMass (b n))⁻¹ • ∫ y, kernel (b n) v y • (c y - c v) := by
        simp only [smul_sub, integral_sub i1 i2, integral_smul_const, integral_kernel (hb n) hvU]
        rw [mollify, inv_smul_smul₀ hC.ne']
      rw [indicator_of_mem hv, Real.norm_eq_abs, abs_of_pos hη, Pi.sub_apply, he, norm_smul,
        Real.norm_eq_abs, abs_of_pos (inv_pos.2 hC), inv_mul_le_iff₀ hC]
      refine (norm_integral_le_of_norm_le ((integrable_kernel (hb n) hvU).mul_const η)
        (ae_of_all _ fun y ↦ ?_)).trans_eq ?_
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg v y)]
        rcases eq_or_ne (kernel (b n) v y) 0 with h | h
        · simp [h]
        refine mul_le_mul_of_nonneg_left (le_of_lt ?_) (kernel_nonneg v y)
        rw [← dist_eq_norm]
        refine hcδ ((dist_le_of_kernel_ne_zero (hb n) h).trans_lt (lt_of_le_of_lt ?_ hn))
        have := (b n).rOut_pos
        gcongr
        exact (hR v hv).trans (le_max_left _ _)
      · rw [integral_mul_const, integral_kernel (hb n) hvU]
    · rw [Pi.sub_apply, mollify_eq_zero (hb n) hc0 hv,
        hc0 v fun h ↦ hv (subset_thicken h), sub_zero, norm_zero]
      exact norm_nonneg _
  refine ((eLpNorm_mono hbound).trans (eLpNorm_indicator_const_le _ _)).trans ?_
  rwa [Real.enorm_eq_ofReal hη.le]

/-- In square mean, compactly supported continuous functions are dense among the functions that
vanish off a compact part of the upper half-space. -/
theorem exists_continuous_eLpNorm_sub_le (hK : IsCompact K) (hKU : K ⊆ upperHalf)
    (hf : MemLp f 2 halfMeasure) (hf0 : ∀ y ∉ K, f y = 0) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ c : Space → E, Continuous c ∧ HasCompactSupport c ∧ tsupport c ⊆ upperHalf ∧
      MemLp c 2 halfMeasure ∧ eLpNorm (f - c) 2 halfMeasure ≤ ε := by
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK isOpen_upperHalf hKU
  have : IsFiniteMeasure (halfMeasure.restrict L) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact halfMeasure_lt_top_of_isCompact hL hLU⟩
  obtain ⟨g, -, hg, hgc, hgm⟩ :=
    (hf.restrict L).exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofNat_ne_top hε
  obtain ⟨χ, hχ1, hχ0, -, hχ⟩ := exists_continuous_one_zero_of_isCompact hK
    isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.2 hKL)
  have hsupp : ∀ v ∉ L, χ v = 0 := fun v hv ↦ hχ0 fun h ↦ hv (interior_subset h)
  have hts : tsupport (fun v ↦ χ v • g v) ⊆ L := closure_minimal
    (fun v hv ↦ by_contra fun h ↦ hv (by simp [hsupp v h])) hL.isClosed
  have heq : f - (fun v ↦ χ v • g v) = L.indicator fun v ↦ χ v • (f - g) v := by
    funext v
    by_cases hv : v ∈ K
    · rw [indicator_of_mem (interior_subset (hKL hv))]
      simp [hχ1 hv]
    · by_cases hvL : v ∈ L
      · simp [indicator_of_mem hvL, hf0 v hv]
      · simp [indicator_of_notMem hvL, hf0 v hv, hsupp v hvL]
  have hle : eLpNorm (f - fun v ↦ χ v • g v) 2 halfMeasure ≤ ε := by
    rw [heq, eLpNorm_indicator_eq_eLpNorm_restrict hL.measurableSet]
    refine (eLpNorm_mono fun v ↦ ?_).trans hg
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ v).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ v).2
  refine ⟨fun v ↦ χ v • g v, χ.continuous.smul hgc,
    hL.of_isClosed_subset (isClosed_tsupport _) hts, hts.trans hLU, ?_, hle⟩
  have hmem : MemLp (f - fun v ↦ χ v • g v) 2 halfMeasure := by
    rw [heq, memLp_indicator_iff_restrict hL.measurableSet]
    refine ((hf.restrict L).sub hgm).of_le
      (χ.continuous.aestronglyMeasurable.smul ((hf.restrict L).sub hgm).aestronglyMeasurable)
      (ae_of_all _ fun v ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ v).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ v).2
  simpa using hf.sub hmem

/-- The mollifiers converge to the identity in square mean. -/
theorem tendsto_eLpNorm_mollify_sub [CompleteSpace E] {b : ℕ → ContDiffBump unitPoint}
    (hb : ∀ n, (b n).rOut ≤ 1 / 2) (hb0 : Tendsto (fun n ↦ (b n).rOut) atTop (𝓝 0))
    (hK : IsCompact K) (hKU : K ⊆ upperHalf) (hf : MemLp f 2 halfMeasure)
    (hf0 : ∀ y ∉ K, f y = 0) :
    Tendsto (fun n ↦ eLpNorm (mollify (b n) f - f) 2 halfMeasure) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ 4 * δ = ε :=
    ⟨ε / 4, by simp [hε.ne'], ENNReal.mul_div_cancel (by norm_num) (by norm_num)⟩
  obtain ⟨c, hc, hcs, hcU, hcm, hfc⟩ := exists_continuous_eLpNorm_sub_le hK hKU hf hf0 hδ
  filter_upwards [ENNReal.tendsto_nhds_zero.1
    (tendsto_eLpNorm_mollify_sub_of_continuous hb hb0 hc hcs hcU) δ (pos_iff_ne_zero.2 hδ)]
    with n hn
  have hK₁ : IsCompact (K ∪ tsupport c) := hK.union hcs
  have hK₁U : K ∪ tsupport c ⊆ upperHalf := union_subset hKU hcU
  have hf1 : ∀ y ∉ K ∪ tsupport c, f y = 0 := fun y hy ↦ hf0 y fun h ↦ hy (Or.inl h)
  have hc1 : ∀ y ∉ K ∪ tsupport c, c y = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hy (Or.inr h)
  have hd1 : ∀ y ∉ K ∪ tsupport c, (f - c) y = 0 := fun y hy ↦ by
    rw [Pi.sub_apply, hf1 y hy, hc1 y hy, sub_zero]
  have hfi := integrable_of_memLp_halfMeasure hK hKU hf hf0
  have hci : Integrable c := hc.integrable_of_hasCompactSupport hcs
  have hd := hf.sub hcm
  have hsplit : mollify (b n) f - f =ᵐ[halfMeasure]
      mollify (b n) (f - c) + (mollify (b n) c - c) + (c - f) := by
    filter_upwards [ae_mem_upperHalf] with v hv
    have hk := (contDiff_kernel_right (hb n) hv).continuous.continuousOn (s := K ∪ tsupport c)
    simp only [Pi.add_apply, Pi.sub_apply, mollify, smul_sub,
      integral_sub (integrable_smul_of_continuousOn hk hK₁ hfi hf1)
        (integrable_smul_of_continuousOn hk hK₁ hci hc1)]
    abel
  have m1 := aestronglyMeasurable_mollify (hb n) hK₁ (hfi.sub hci) hd1
  have m2 := (aestronglyMeasurable_mollify (hb n) hK₁ hci hc1).sub hcm.aestronglyMeasurable
  calc eLpNorm (mollify (b n) f - f) 2 halfMeasure
      ≤ eLpNorm (mollify (b n) (f - c)) 2 halfMeasure +
          eLpNorm (mollify (b n) c - c) 2 halfMeasure + eLpNorm (c - f) 2 halfMeasure := by
        rw [eLpNorm_congr_ae hsplit]
        refine (eLpNorm_add_le (m1.add m2) (hcm.sub hf).aestronglyMeasurable one_le_two).trans ?_
        gcongr
        exact eLpNorm_add_le m1 m2 one_le_two
    _ ≤ 2 * δ + δ + δ := by
        gcongr
        · exact (eLpNorm_mollify_le (hb n) hK₁ hK₁U hd hd1).trans (by gcongr)
        · rwa [eLpNorm_sub_comm]
    _ = ε := by rw [← hδε]; ring

end

variable {b : ContDiffBump unitPoint} {K : Set Space} {E F : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The frame derivative of a cube times a scalar field. -/
private theorem frameDeriv_cube_smul {k : Space → ℝ} (hk : ContDiff ℝ ∞ k) (η : F) (j : Fin 3)
    (y : Space) : frameDeriv j (fun z ↦ (z 2 ^ 3 * k z) • η) y =
      ((if j = 2 then 3 * y 2 ^ 3 * k y else 0) +
        y 2 ^ 4 * fderiv ℝ k y (EuclideanSpace.single j 1)) • η := by
  have h1 : HasFDerivAt (fun z : Space ↦ z 2) (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
  have h2 := ((h1.pow 3).mul (hk.differentiable (by simp) y).hasFDerivAt).smul_const η
  rw [frameDeriv, show fderiv ℝ (fun z : Space ↦ (z 2 ^ 3 * k z) • η) y = _ from h2.fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, add_apply, smul_apply, smul_eq_mul, smul_smul,
    nsmul_eq_mul]
  congr 1
  rcases eq_or_ne j 2 with rfl | hj
  · simp
    ring
  · simp [hj, Ne.symm hj]
    ring

/-- The formal adjoint on the kernel paired with a vector, written with derivatives in the first
variable. -/
private theorem inner_formalAdjoint_kernel (hb : b.rOut ≤ 1 / 2) (T : FrameOperator E F)
    {v : Space} (hv : v ∈ upperHalf) {y : Space} (hy : y 2 ≠ 0) (x : E) (η : F) :
    (y 2 ^ 3)⁻¹ • ⟪x, T.formalAdjoint.apply (fun z ↦ (z 2 ^ 3 * kernel b v z) • η) y⟫ =
      ∑ j, v 2 * fderiv ℝ (fun x' ↦ kernel b x' y) v (EuclideanSpace.single j 1) * ⟪T.lead j x, η⟫
        + kernel b v y * ⟪T.zeroth x, η⟫ := by
  have hfr := fun j : Fin 3 ↦ kernel_fderiv_frame hb hv y (EuclideanSpace.single j 1)
  simp only [FrameOperator.apply, FrameOperator.formalAdjoint,
    frameDeriv_cube_smul (contDiff_kernel_right hb hv)]
  simp only [inner_add_right, neg_apply, add_apply, smul_apply, map_smul, inner_neg_right,
    real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right, smul_eq_mul,
    Fin.sum_univ_three, Fin.reduceEq, if_true, if_false]
  have h0 := hfr 0
  have h1 := hfr 1
  have h2 := hfr 2
  simp at h0 h1 h2
  field_simp
  linear_combination -(y 2 ^ 3 * ⟪T.lead 0 x, η⟫) * h0 -
    y 2 ^ 3 * ⟪T.lead 1 x, η⟫ * h1 - y 2 ^ 3 * ⟪T.lead 2 x, η⟫ * h2

/-- A frame operator takes the mollification of a function to that of its weak image. -/
theorem apply_mollify (hb : b.rOut ≤ 1 / 2) (hK : IsCompact K) (hKU : K ⊆ upperHalf)
    {f : Space → E} (hf : Integrable f) (hf0 : ∀ y ∉ K, f y = 0) {g : Space → F}
    (hg : Integrable g) (hg0 : ∀ y ∉ K, g y = 0) {T : FrameOperator E F}
    (h : T.IsWeakImage f g) {v : Space} (hv : v ∈ upperHalf) :
    T.apply (mollify b f) v = mollify b g v := by
  refine ext_inner_right ℝ fun η ↦ ?_
  set e : Fin 3 → Space := fun j ↦ EuclideanSpace.single j 1 with he
  set k : Space → ℝ := kernel b v with hkdef
  have hkd : ContDiff ℝ ∞ k := contDiff_kernel_right hb hv
  set D : Fin 3 → Space → ℝ := fun j y ↦ fderiv ℝ (fun x ↦ kernel b x y) v (e j) with hDdef
  have hDc : ∀ j, ContinuousOn (D j) K := fun j ↦
    (((continuousOn_fderiv_kernel_left hb).comp_continuous (Continuous.prodMk_right v)
      fun y ↦ ⟨hv, mem_univ y⟩).clm_apply continuous_const).continuousOn
  have pair : ∀ {φ : Space → ℝ} (A : E →L[ℝ] F), ContinuousOn φ K →
      ⟪A ((kernelMass b)⁻¹ • ∫ y, φ y • f y), η⟫ =
        (kernelMass b)⁻¹ * ∫ y, φ y * ⟪A (f y), η⟫ := by
    intro φ A hφ
    have := ((innerSL ℝ η).comp A).integral_comp_comm
      (integrable_smul_of_continuousOn hφ hK hf hf0)
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, map_smul] at this
    rw [map_smul, real_inner_smul_left, real_inner_comm, ← this]
    simp only [real_inner_comm η, smul_eq_mul]
  obtain ⟨S, hS, hSU, hS0⟩ := exists_isCompact_kernel_support hb hv
  set ξ : Space → F := fun y ↦ (y 2 ^ 3 * k y) • η with hξdef
  have hts : tsupport ξ ⊆ S := closure_minimal
    (fun y hy ↦ by_contra fun h ↦ hy (by simp [hξdef, hkdef, hS0 y h])) hS.isClosed
  have hp : ContDiff ℝ ∞ fun y : Space ↦ y 2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  have hξ : IsTest ξ := ⟨((hp.pow 3).mul hkd).smul contDiff_const,
    hS.of_isClosed_subset (isClosed_tsupport _) hts, hts.trans hSU⟩
  have key := h ξ hξ
  rw [integral_halfMeasure fun y hy ↦ by simp [hg0 y fun h ↦ hy (hKU h)],
    integral_halfMeasure fun y hy ↦ by simp [hf0 y fun h ↦ hy (hKU h)]] at key
  have hl : ∀ y, (y 2 ^ 3)⁻¹ • ⟪g y, ξ y⟫ = k y * ⟪g y, η⟫ := fun y ↦ by
    by_cases hy : y ∈ K
    · have : y 2 ≠ 0 := ne_of_gt (hKU hy)
      simp only [hξdef, real_inner_smul_right, smul_eq_mul]
      field_simp
    · simp [hg0 y hy]
  have hr : ∀ y, (y 2 ^ 3)⁻¹ • ⟪f y, T.formalAdjoint.apply ξ y⟫ =
      ∑ j, v 2 * D j y * ⟪T.lead j (f y), η⟫ + k y * ⟪T.zeroth (f y), η⟫ := fun y ↦ by
    by_cases hy : y ∈ K
    · exact inner_formalAdjoint_kernel hb T hv (ne_of_gt (hKU hy)) (f y) η
    · simp [hf0 y hy]
  rw [integral_congr_ae (ae_of_all _ hl), integral_congr_ae (ae_of_all _ hr)] at key
  have hi : ∀ {φ : Space → ℝ} (A : E →L[ℝ] F), ContinuousOn φ K →
      Integrable fun y ↦ φ y * ⟪A (f y), η⟫ := fun A hφ ↦
    integrable_smul_of_continuousOn hφ hK (((innerSL ℝ).flip η).comp A |>.integrable_comp hf)
      fun y hy ↦ by simp [hf0 y hy]
  have hj : ∀ j, Integrable fun y ↦ v 2 * D j y * ⟪T.lead j (f y), η⟫ := fun j ↦
    hi (φ := fun y ↦ v 2 * D j y) _ (continuousOn_const.mul (hDc j))
  rw [integral_add (integrable_finsetSum _ fun j _ ↦ hj j) (hi _ hkd.continuous.continuousOn),
    integral_finsetSum _ fun j _ ↦ hj j] at key
  have hrhs : ⟪mollify b g v, η⟫ = (kernelMass b)⁻¹ * ∫ y, k y * ⟪g y, η⟫ := by
    have := (innerSL ℝ η).integral_comp_comm
      (integrable_smul_of_continuousOn hkd.continuous.continuousOn hK hg hg0)
    simp only [innerSL_apply_apply, real_inner_smul_right] at this
    rw [mollify, real_inner_smul_left, real_inner_comm, ← this]
    simp only [real_inner_comm η, hkdef]
  have hlead : ∀ j, ⟪T.lead j (frameDeriv j (mollify b f) v), η⟫ =
      (kernelMass b)⁻¹ * ∫ y, v 2 * D j y * ⟪T.lead j (f y), η⟫ := fun j ↦ by
    rw [frameDeriv, fderiv_mollify hb hK hf hf0 hv, map_smul, real_inner_smul_left,
      pair _ (hDc j)]
    simp only [mul_assoc, integral_const_mul]
    ring
  rw [hrhs, key, FrameOperator.apply, inner_add_left, sum_inner, Finset.sum_congr rfl
    fun j _ ↦ hlead j, mollify, pair _ hkd.continuous.continuousOn, mul_add, Finset.mul_sum]

/-- A square integrable function with compact support in the upper half-space is the limit of
test functions with a common compact support whose images tend to each of its weak images. -/
theorem exists_test_tendsto {f : Space → E} (hf : MemLp f 2 halfMeasure) (hK : IsCompact K)
    (hKU : K ⊆ upperHalf) (hf0 : ∀ v ∉ K, f v = 0) :
    ∃ (K' : Set Space) (w : ℕ → Space → E), IsCompact K' ∧ K' ⊆ upperHalf ∧
      (∀ n, IsTest (w n) ∧ tsupport (w n) ⊆ K') ∧
      Tendsto (fun n ↦ eLpNorm (w n - f) 2 halfMeasure) atTop (𝓝 0) ∧
      ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
        (T : FrameOperator E F) (g : Space → F), MemLp g 2 halfMeasure → (∀ v ∉ K, g v = 0) →
          T.IsWeakImage f g →
          Tendsto (fun n ↦ eLpNorm (T.apply (w n) - g) 2 halfMeasure) atTop (𝓝 0) := by
  let b : ℕ → ContDiffBump unitPoint := fun n ↦
    ⟨1 / (2 * (n + 2 : ℝ)), 1 / (n + 2 : ℝ), by positivity, by
      rw [one_div_lt_one_div (by positivity) (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩
  have hb : ∀ n, (b n).rOut ≤ 1 / 2 := fun n ↦
    one_div_le_one_div_of_le two_pos (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hb0 : Tendsto (fun n ↦ (b n).rOut) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hfi := integrable_of_memLp_halfMeasure hK hKU hf hf0
  have hts : ∀ n, tsupport (mollify (b n) f) ⊆ thicken K := fun n ↦ closure_minimal
    (fun v hv ↦ by_contra fun h ↦ hv (mollify_eq_zero (hb n) hf0 h))
    (isCompact_thicken hK).isClosed
  refine ⟨thicken K, fun n ↦ mollify (b n) f, isCompact_thicken hK, thicken_subset_upperHalf hKU,
    fun n ↦ ⟨⟨contDiff_of_tsupport_subset_upperHalf (contDiffOn_mollify (hb n) hK hfi hf0)
      ((hts n).trans (thicken_subset_upperHalf hKU)),
      (isCompact_thicken hK).of_isClosed_subset (isClosed_tsupport _) (hts n),
      (hts n).trans (thicken_subset_upperHalf hKU)⟩, hts n⟩,
    tendsto_eLpNorm_mollify_sub hb hb0 hK hKU hf hf0, ?_⟩
  intro F _ _ _ T g hg hg0 hT
  refine (tendsto_eLpNorm_mollify_sub hb hb0 hK hKU hg hg0).congr fun n ↦ eLpNorm_congr_ae ?_
  filter_upwards [ae_mem_upperHalf] with v hv
  rw [Pi.sub_apply, Pi.sub_apply, apply_mollify (hb n) hK hKU hfi hf0
    (integrable_of_memLp_halfMeasure hK hKU hg hg0) hg0 hT hv]

end Canon.EquivariantForm

end
