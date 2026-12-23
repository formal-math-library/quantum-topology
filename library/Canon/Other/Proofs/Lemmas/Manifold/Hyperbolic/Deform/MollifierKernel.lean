import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.FrameOperator
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The kernel of the group mollifier on the upper half-space

The upper half-space is the group of horizontal translations and dilations, with `v * a⁻¹` written
`quotPoint v a`. Averaging over left translations near the unit is an integral operator whose
kernel is carried into a multiple of itself when both variables move along an invariant vector
field, so it commutes with invariant differential operators.

## Main results

* `Canon.EquivariantForm.kernel_fderiv_frame`
* `Canon.EquivariantForm.integral_kernel`
-/

noncomputable section

open Set Topology MeasureTheory Metric Filter
open scoped ContDiff

namespace Canon.EquivariantForm

/-- The unit of the group, the base point. -/
def unitPoint : Space := EuclideanSpace.single 2 1

/-- The quotient `v * a⁻¹` in the group of translations and dilations. -/
def quotPoint (v a : Space) : Space := v + (v 2 / a 2) • (unitPoint - a)

/-- The unit has height one. -/
theorem unitPoint_two : unitPoint 2 = 1 := by simp [unitPoint]

/-- The height of the quotient is the quotient of the heights. -/
theorem quotPoint_two {v a : Space} (ha : a 2 ≠ 0) : quotPoint v a 2 = v 2 / a 2 := by
  simp [quotPoint, unitPoint_two]
  field_simp
  ring

/-- Exchanging the points inverts the quotient. -/
theorem quotPoint_unitPoint {v a : Space} (ha : a 2 ≠ 0) (hv : v 2 ≠ 0) :
    quotPoint unitPoint (quotPoint v a) = quotPoint a v := by
  simp only [quotPoint, unitPoint_two]
  rw [show (v + (v 2 / a 2) • (unitPoint - a)) 2 = v 2 / a 2 by
    simpa [quotPoint] using quotPoint_two (v := v) ha]
  match_scalars <;> field_simp
  all_goals ring

/-- The quotient determines the second point from the first. -/
theorem sub_eq_of_quotPoint {v a : Space} (ha : a 2 ≠ 0) :
    v = quotPoint v a + quotPoint v a 2 • (a - unitPoint) := by
  rw [quotPoint_two ha, quotPoint]
  module

variable (b : ContDiffBump unitPoint)

/-- A symmetric bump on the group at the unit. -/
def symmBump (q : Space) : ℝ := b q * b (quotPoint unitPoint q)

/-- The symmetric bump is non-negative. -/
theorem symmBump_nonneg (q : Space) : 0 ≤ symmBump b q := mul_nonneg b.nonneg b.nonneg

/-- The bump takes the same value at a quotient and at the reversed one. -/
theorem symmBump_quotPoint_comm {v a : Space} (ha : a 2 ≠ 0) (hv : v 2 ≠ 0) :
    symmBump b (quotPoint v a) = symmBump b (quotPoint a v) := by
  rw [symmBump, symmBump, quotPoint_unitPoint ha hv, quotPoint_unitPoint hv ha, mul_comm]

/-- The bump is supported near the unit. -/
theorem mem_ball_of_symmBump_ne_zero {q : Space} (h : symmBump b q ≠ 0) :
    q ∈ ball unitPoint b.rOut :=
  b.support_eq ▸ Function.mem_support.2 (left_ne_zero_of_mul h)

/-- The height of a point differs from one by at most the distance from the unit. -/
theorem abs_two_sub_one_le (q : Space) : |q 2 - 1| ≤ dist q unitPoint := by
  have h := PiLp.norm_apply_le (q - unitPoint) 2
  rwa [PiLp.sub_apply, unitPoint_two, Real.norm_eq_abs, ← dist_eq_norm] at h

variable {b}

/-- Where a small bump does not vanish the height is between a half and three halves. -/
theorem two_mem_Ioo_of_symmBump_ne_zero (hb : b.rOut ≤ 1 / 2) {q : Space}
    (h : symmBump b q ≠ 0) : q 2 ∈ Ioo (1 / 2 : ℝ) (3 / 2) := by
  have h1 := abs_two_sub_one_le q
  have h2 : dist q unitPoint < b.rOut := mem_ball_of_symmBump_ne_zero b h
  rw [abs_le] at h1
  constructor <;> linarith [h1.1, h1.2]

/-- The symmetric bump is smooth. -/
theorem contDiff_symmBump (hb : b.rOut ≤ 1 / 2) : ContDiff ℝ ∞ (symmBump b) := by
  refine contDiff_iff_contDiffAt.2 fun q ↦ ?_
  by_cases hq : q 2 = 0
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (by fun_prop : Continuous fun q : Space ↦ q 2)
      continuous_const).mem_nhds (show q 2 < 1 / 2 by norm_num [hq])] with p (hp : p 2 < 1 / 2)
    by_contra h
    linarith [(two_mem_Ioo_of_symmBump_ne_zero hb h).1]
  · refine b.contDiffAt.mul (b.contDiffAt.comp q ?_)
    unfold quotPoint
    simp only [unitPoint_two]
    fun_prop (disch := exact hq)

/-- The kernel of the mollifier before normalisation. -/
def kernel (b : ContDiffBump unitPoint) (v y : Space) : ℝ :=
  if 0 < y 2 then symmBump b (quotPoint v y) / y 2 else 0

/-- The kernel is non-negative. -/
theorem kernel_nonneg (v y : Space) : 0 ≤ kernel b v y := by
  unfold kernel
  split_ifs with h
  · exact div_nonneg (symmBump_nonneg b _) h.le
  · rfl

/-- A point where the kernel does not vanish comes from a point near the unit. -/
theorem kernel_ne_zero {v y : Space} (h : kernel b v y ≠ 0) :
    0 < y 2 ∧ symmBump b (quotPoint v y) ≠ 0 := by
  unfold kernel at h
  split_ifs at h with hy
  · exact ⟨hy, left_ne_zero_of_mul (by rwa [div_eq_mul_inv] at h)⟩
  · exact absurd rfl h

/-- The heights of two points joined by the kernel are comparable. -/
theorem kernel_heights (hb : b.rOut ≤ 1 / 2) {v y : Space} (h : kernel b v y ≠ 0) :
    y 2 / 2 < v 2 ∧ v 2 < 3 * y 2 / 2 := by
  obtain ⟨hy, hθ⟩ := kernel_ne_zero h
  have h2 := two_mem_Ioo_of_symmBump_ne_zero hb hθ
  rw [quotPoint_two hy.ne', mem_Ioo, lt_div_iff₀ hy, div_lt_iff₀ hy] at h2
  constructor <;> linarith [h2.1, h2.2]

/-- The kernel vanishes when the first point is much higher than the second. -/
theorem kernel_eq_zero_of_lt (hb : b.rOut ≤ 1 / 2) {v y : Space} (hv : 0 < v 2)
    (h : 2 * y 2 < v 2) : kernel b v y = 0 := by
  by_contra hne
  linarith [(kernel_heights hb hne).2]

/-- The kernel is smooth where the first point is in the upper half-space. -/
theorem contDiffOn_kernel (hb : b.rOut ≤ 1 / 2) :
    ContDiffOn ℝ ∞ (fun p : Space × Space ↦ kernel b p.1 p.2) (upperHalf ×ˢ univ) := by
  rintro ⟨v, y⟩ ⟨hv : 0 < v 2, -⟩
  refine ContDiffAt.contDiffWithinAt ?_
  rcases le_or_gt (y 2) 0 with hy | hy
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have hopen : IsOpen {p : Space × Space | 0 < p.1 2 ∧ 2 * p.2 2 < p.1 2} :=
      (isOpen_lt continuous_const (by fun_prop : Continuous fun p : Space × Space ↦ p.1 2)).inter
        (isOpen_lt (by fun_prop : Continuous fun p : Space × Space ↦ 2 * p.2 2)
          (by fun_prop : Continuous fun p : Space × Space ↦ p.1 2))
    filter_upwards [hopen.mem_nhds ⟨hv, by linarith⟩] with p hp
    exact kernel_eq_zero_of_lt hb hp.1 hp.2
  · refine ContDiffAt.congr_of_eventuallyEq
      (f := fun p : Space × Space ↦ symmBump b (quotPoint p.1 p.2) / p.2 2) ?_ ?_
    · refine ((contDiff_symmBump hb).contDiffAt.comp (v, y) ?_).div (by fun_prop) hy.ne'
      simp only [quotPoint]
      fun_prop (disch := exact hy.ne')
    · filter_upwards [(isOpen_lt continuous_const
        (by fun_prop : Continuous fun p : Space × Space ↦ p.2 2)).mem_nhds hy] with p hp
      exact if_pos hp

/-- The kernel is differentiable in both points jointly. -/
theorem differentiableAt_kernel (hb : b.rOut ≤ 1 / 2) {v : Space} (hv : v ∈ upperHalf)
    (y : Space) : DifferentiableAt ℝ (fun p : Space × Space ↦ kernel b p.1 p.2) (v, y) :=
  ((contDiffOn_kernel hb).contDiffAt
    ((isOpen_upperHalf.prod isOpen_univ).mem_nhds ⟨hv, mem_univ y⟩)).differentiableAt (by simp)

/-- Moving both points along an invariant vector field multiplies the kernel by a factor. -/
theorem kernel_fderiv_frame (hb : b.rOut ≤ 1 / 2) {v : Space} (hv : v ∈ upperHalf) (y u : Space) :
    v 2 * fderiv ℝ (fun v' ↦ kernel b v' y) v u + y 2 * fderiv ℝ (kernel b v) y u =
      -(u 2 * kernel b v y) := by
  have hd := (differentiableAt_kernel hb hv y).hasFDerivAt
  set D := fderiv ℝ (fun p : Space × Space ↦ kernel b p.1 p.2) (v, y)
  have hv' : fderiv ℝ (fun v' ↦ kernel b v' y) v = D.comp (ContinuousLinearMap.inl ℝ Space Space) :=
    (hd.comp (f := fun v' ↦ (v', y)) v
      ((hasFDerivAt_id v).prodMk (hasFDerivAt_const y v))).fderiv
  have hy' : fderiv ℝ (kernel b v) y = D.comp (ContinuousLinearMap.inr ℝ Space Space) :=
    (hd.comp (f := fun y' ↦ (v, y')) y
      ((hasFDerivAt_const v y).prodMk (hasFDerivAt_id y))).fderiv
  rw [hv', hy', ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  simp only [← smul_eq_mul (a := v 2), ← smul_eq_mul (a := y 2)]
  rw [← map_smul D, ← map_smul D, ← map_add D]
  simp only [ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, Prod.smul_mk, smul_zero,
    Prod.mk_add_mk, add_zero, zero_add]
  have hpath : HasDerivAt (fun s : ℝ ↦ kernel b (v + s • v 2 • u) (y + s • y 2 • u))
      (D (v 2 • u, y 2 • u)) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (v + s • v 2 • u, y + s • y 2 • u)) (v 2 • u, y 2 • u) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (v 2 • u)).const_add v).prodMk
        (((hasDerivAt_id (0 : ℝ)).smul_const (y 2 • u)).const_add y)
    exact hd.comp_hasDerivAt_of_eq 0 h1 (by simp)
  have hscale : (fun s : ℝ ↦ kernel b (v + s • v 2 • u) (y + s • y 2 • u)) =ᶠ[𝓝 0]
      fun s ↦ (1 + s * u 2)⁻¹ * kernel b v y := by
    filter_upwards [(isOpen_lt continuous_const (by fun_prop : Continuous fun s : ℝ ↦
      1 + s * u 2)).mem_nhds (show (0 : ℝ) < 1 + 0 * u 2 by norm_num)] with s (hs : 0 < 1 + s * u 2)
    have e : ∀ w : Space, (w + s • w 2 • u) 2 = w 2 * (1 + s * u 2) := fun w ↦ by
      simp
      ring
    unfold kernel
    rw [e y]
    simp only [mul_pos_iff_of_pos_right hs]
    split_ifs with hy0
    · have hq : quotPoint (v + s • v 2 • u) (y + s • y 2 • u) = quotPoint v y := by
        simp only [quotPoint, e, mul_div_mul_right _ _ hs.ne']
        match_scalars <;> field_simp
        all_goals ring
      rw [hq]
      field_simp
    · simp
  have hrhs : HasDerivAt (fun s : ℝ ↦ (1 + s * u 2)⁻¹ * kernel b v y)
      (-(u 2 * kernel b v y)) 0 := by
    have := ((((hasDerivAt_id (0 : ℝ)).mul_const (u 2)).const_add 1).inv (by simp)).mul_const
      (kernel b v y)
    simpa [neg_mul] using this
  simpa using (hpath.congr_of_eventuallyEq hscale.symm).unique hrhs

/-- The mass of the kernel. -/
def kernelMass (b : ContDiffBump unitPoint) : ℝ := ∫ q : Space, symmBump b q / q 2

/-- The linear substitution `v ↦ v * a⁻¹`. -/
private theorem integral_comp_quotPoint {a : Space} (ha : 0 < a 2) (F : Space → ℝ) :
    ∫ v, F (quotPoint v a) = a 2 * ∫ q, F q := by
  let L : Space →ₗ[ℝ] Space := LinearMap.id +
    (EuclideanSpace.projₗ (𝕜 := ℝ) (2 : Fin 3)).smulRight ((a 2)⁻¹ • (unitPoint - a))
  have hL : ∀ v, L v = quotPoint v a := fun v ↦ by
    simp [L, quotPoint, smul_smul, div_eq_mul_inv]
  have hdet : LinearMap.det L = (a 2)⁻¹ := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, L, unitPoint]
    field_simp
    ring
  have hne : LinearMap.det L ≠ 0 := by rw [hdet]; exact inv_ne_zero ha.ne'
  let e : Space ≃L[ℝ] Space :=
    (LinearEquiv.ofIsUnitDet (f := L) (v := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)
      (v' := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)
      (by rw [LinearMap.det_toMatrix]; exact isUnit_iff_ne_zero.2 hne)).toContinuousLinearEquiv
  have hcoe : (e : Space → Space) = L := rfl
  calc ∫ v, F (quotPoint v a) = ∫ v, F (e v) := by simp only [hcoe, hL]
    _ = ∫ q, F q ∂(Measure.map e volume) :=
      (MeasureTheory.integral_map_equiv e.toHomeomorph.toMeasurableEquiv F).symm
    _ = a 2 * ∫ q, F q := by
      rw [hcoe, Measure.map_linearMap_addHaar_eq_smul_addHaar volume hne, hdet,
        integral_smul_measure, inv_inv, abs_of_pos ha, ENNReal.toReal_ofReal ha.le, smul_eq_mul]

/-- The kernel has the same mass at every point of the half-space. -/
theorem integral_kernel (hb : b.rOut ≤ 1 / 2) {v : Space} (hv : v ∈ upperHalf) :
    ∫ y, kernel b v y = kernelMass b := by
  have hv : 0 < v 2 := hv
  have h : ∀ y, kernel b v y =
      (v 2)⁻¹ * (symmBump b (quotPoint y v) / quotPoint y v 2) := fun y ↦ by
    rw [quotPoint_two hv.ne']
    unfold kernel
    split_ifs with hy
    · rw [symmBump_quotPoint_comm b hy.ne' hv.ne']
      field_simp
    · by_cases h0 : symmBump b (quotPoint y v) = 0
      · simp [h0]
      · have := (two_mem_Ioo_of_symmBump_ne_zero hb h0).1
        rw [quotPoint_two hv.ne', lt_div_iff₀ hv] at this
        linarith
  simp only [h, integral_const_mul, kernelMass,
    integral_comp_quotPoint hv fun q ↦ symmBump b q / q 2]
  field_simp

/-- The kernel has a known mass in the first variable for the invariant measure. -/
theorem integral_kernel_left {y : Space} (hy : y ∈ upperHalf) :
    ∫ v, kernel b v y / v 2 ^ 3 = (∫ q : Space, symmBump b q / q 2 ^ 3) / y 2 ^ 3 := by
  have hy : 0 < y 2 := hy
  have h : ∀ v, kernel b v y / v 2 ^ 3 =
      (y 2 ^ 4)⁻¹ * (symmBump b (quotPoint v y) / quotPoint v y 2 ^ 3) := fun v ↦ by
    rw [quotPoint_two hy.ne', kernel, if_pos hy]
    field_simp
  simp only [h, integral_const_mul, integral_comp_quotPoint hy fun q ↦ symmBump b q / q 2 ^ 3]
  field_simp

/-- The symmetric bump has compact support. -/
theorem hasCompactSupport_symmBump : HasCompactSupport (symmBump b) :=
  HasCompactSupport.mul_right b.hasCompactSupport

/-- The bump is integrable against negative powers of the height. -/
theorem integrable_symmBump_div (hb : b.rOut ≤ 1 / 2) (n : ℕ) :
    Integrable fun q : Space ↦ symmBump b q / q 2 ^ n := by
  refine Continuous.integrable_of_hasCompactSupport ?_
    (hasCompactSupport_symmBump.mono fun q hq ↦ left_ne_zero_of_mul
      (by rwa [← div_eq_mul_inv] : symmBump b q * (q 2 ^ n)⁻¹ ≠ 0))
  refine continuous_iff_continuousAt.2 fun q ↦ ?_
  by_cases hq : q 2 = 0
  · refine continuousAt_const (y := (0 : ℝ)) |>.congr ?_
    filter_upwards [(isOpen_lt (by fun_prop : Continuous fun q : Space ↦ q 2)
      continuous_const).mem_nhds (show q 2 < 1 / 2 by norm_num [hq])] with p (hp : p 2 < 1 / 2)
    have : symmBump b p = 0 := by
      by_contra h
      linarith [(two_mem_Ioo_of_symmBump_ne_zero hb h).1]
    simp [this]
  · exact (contDiff_symmBump hb).continuous.continuousAt.div (by fun_prop) (pow_ne_zero _ hq)

/-- The mass of the kernel is positive. -/
theorem kernelMass_pos (hb : b.rOut ≤ 1 / 2) : 0 < kernelMass b := by
  have hint : Integrable fun q : Space ↦ symmBump b q / q 2 := by
    simpa using integrable_symmBump_div hb 1
  have hcont : 0 < symmBump b unitPoint / unitPoint 2 := by
    simp [symmBump, quotPoint, unitPoint_two, b.one_of_mem_closedBall, b.rIn_pos.le]
  refine (integral_pos_iff_support_of_nonneg (fun q ↦ ?_) hint).2 ?_
  · rcases eq_or_ne (symmBump b q) 0 with h | h
    · simp [h]
    · exact div_nonneg (symmBump_nonneg b q)
        (by linarith [(two_mem_Ioo_of_symmBump_ne_zero hb h).1])
  refine lt_of_lt_of_le ?_ (measure_mono (s := (symmBump b) ⁻¹' {0}ᶜ ∩ {q | 0 < q 2})
    fun q hq ↦ div_ne_zero hq.1 (ne_of_gt hq.2))
  refine IsOpen.measure_pos volume ((isOpen_compl_singleton.preimage
    (contDiff_symmBump hb).continuous).inter (isOpen_lt continuous_const (by fun_prop)))
    ⟨unitPoint, ?_, by simp [unitPoint_two]⟩
  simpa [unitPoint_two] using hcont.ne'

/-- The two masses of the kernel are comparable. -/
theorem integral_symmBump_div_cube_le (hb : b.rOut ≤ 1 / 2) :
    ∫ q : Space, symmBump b q / q 2 ^ 3 ≤ 4 * kernelMass b := by
  rw [kernelMass, ← integral_const_mul]
  refine integral_mono (integrable_symmBump_div hb 3)
    ((by simpa using integrable_symmBump_div hb 1 :
      Integrable fun q : Space ↦ symmBump b q / q 2).const_mul 4) fun q ↦ ?_
  rcases eq_or_ne (symmBump b q) 0 with h | h
  · simp [h]
  have h2 := (two_mem_Ioo_of_symmBump_ne_zero hb h).1
  have : 0 < q 2 := by linarith
  rw [div_le_iff₀ (by positivity),
    show 4 * (symmBump b q / q 2) * q 2 ^ 3 = symmBump b q * (4 * q 2 ^ 2) by field_simp]
  exact le_mul_of_one_le_right (symmBump_nonneg b q) (by nlinarith [sq_nonneg (2 * q 2 - 1)])

end Canon.EquivariantForm

end
