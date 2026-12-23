/-
The mass of the averaging kernel and of balls of the same radius.
-/
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.Bochner

/-!
# The mass of the kernel

Balls of one radius have one volume.  The mass of the averaging kernel is a positive constant
that does not depend on the point, so the gradient of the kernel has total integral zero in the
centre.

## Main results

* `SpineCalculus.InfinitesimalRigidity.volume_closedBall_eq`
* `SpineCalculus.InfinitesimalRigidity.integral_fderiv_pairKernel_eq_zero`
-/

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff

namespace SpineCalculus.InfinitesimalRigidity

open Hyperbolic Hyperbolic.UpperHalfSpace

/-- Balls of the same radius have the same volume. -/
theorem volume_closedBall_eq (p q : UpperHalfSpace) (r : ℝ) :
    volume (closedBall p r) = volume (closedBall q r) := by
  obtain ⟨s, hs, b, h⟩ := exists_similarity_apply_eq p q
  set g := similarity (LinearIsometryEquiv.refl ℝ ℂ) s hs b
  have hpre : (fun x => g x) ⁻¹' closedBall q r = closedBall p r := by
    ext x
    simp only [mem_preimage, mem_closedBall]
    rw [← h, g.dist_eq]
  have hmp := (measurePreserving_similarity (LinearIsometryEquiv.refl ℝ ℂ) s hs b).measure_preimage
    (measurableSet_closedBall (x := q) (ε := r)).nullMeasurableSet
  exact (congrArg volume hpre).symm.trans hmp

/-- A point of the box of the kernel is at bounded distance from the centre. -/
theorem dist_le_of_mem_kernelBox {p x : UpperHalfSpace}
    (h : coords x ∈ kernelBox (coords p)) : dist x p ≤ 10 := by
  obtain ⟨hz, hlo, hup⟩ := h
  rw [mem_closedBall, dist_eq_norm] at hz
  simp only [coords_fst, coords_snd] at hz hlo hup
  have hp := p.t_pos
  have hx := x.t_pos
  by_contra hd
  rw [not_le] at hd
  have hcosh : 51 < Real.cosh (dist x p) :=
    by
      have h5 : (18 : ℝ) ≤ Real.exp 5 :=
        le_trans (by norm_num) (Real.quadratic_le_exp_of_nonneg (x := 5) (by norm_num))
      have h10 : Real.exp 10 = Real.exp 5 * Real.exp 5 := by rw [← Real.exp_add]; norm_num
      have := Real.exp_le_exp.2 hd.le
      rw [Real.cosh_eq]
      nlinarith [Real.exp_pos (-dist x p)]
  rw [cosh_dist] at hcosh
  have hn := norm_nonneg (x.z - p.z)
  simp only [Complex.normSq_eq_norm_sq] at hcosh
  rw [← mul_lt_mul_iff_of_pos_right (show 0 < 2 * x.t * p.t by positivity)] at hcosh
  field_simp at hcosh
  nlinarith [mul_le_mul_of_nonneg_left hlo hp.le]

/-- The kernel vanishes at distance more than ten. -/
theorem pairKernel_eq_zero_of_dist {p x : UpperHalfSpace} (h : 10 < dist x p) :
    pairKernel (coords p) (coords x) = 0 :=
  pairKernel_eq_zero_of_notMem fun hm => not_le.2 h (dist_le_of_mem_kernelBox hm)

/-- The kernel is flat at distance more than ten. -/
theorem fderiv_pairKernel_eq_zero_of_dist {p x : UpperHalfSpace} (h : 10 < dist x p) :
    fderiv ℝ (pairKernel (coords p)) (coords x) = 0 :=
  fderiv_pairKernel_eq_zero fun hm => not_le.2 h (dist_le_of_mem_kernelBox hm)

/-- The gradient in the second variable is continuous in both variables. -/
theorem continuousOn_fderiv_pairKernel :
    ContinuousOn (fun u : (ℂ × ℝ) × (ℂ × ℝ) => fderiv ℝ (pairKernel u.1) u.2)
      {u | 0 < u.1.2 ∧ 0 < u.2.2} := by
  have hU : IsOpen {u : (ℂ × ℝ) × (ℂ × ℝ) | 0 < u.1.2 ∧ 0 < u.2.2} :=
    (isOpen_lt continuous_const (continuous_snd.comp continuous_fst)).inter
      (isOpen_lt continuous_const (continuous_snd.comp continuous_snd))
  have hd := contDiffOn_pairKernel.continuousOn_fderiv_of_isOpen hU (by simp)
  refine (hd.clm_comp (continuousOn_const
    (c := ContinuousLinearMap.inr ℝ (ℂ × ℝ) (ℂ × ℝ)))).congr fun u hu => ?_
  have h1 := ((contDiffOn_pairKernel.contDiffAt (hU.mem_nhds hu)).differentiableAt
    (by simp)).hasFDerivAt.comp u.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) u.1 u.2)
  exact h1.fderiv

/-- The kernel is continuous on pairs of points of the space. -/
theorem continuous_pairKernel_coords :
    Continuous fun u : UpperHalfSpace × UpperHalfSpace =>
      pairKernel (coords u.1) (coords u.2) :=
  contDiffOn_pairKernel.continuousOn.comp_continuous
    ((continuous_coords.comp continuous_fst).prodMk (continuous_coords.comp continuous_snd))
    fun u => ⟨u.1.t_pos, u.2.t_pos⟩

/-- The differential of the kernel is continuous on pairs of points of the space. -/
theorem continuous_fderiv_pairKernel_coords :
    Continuous fun u : UpperHalfSpace × UpperHalfSpace =>
      fderiv ℝ (pairKernel (coords u.1)) (coords u.2) :=
  continuousOn_fderiv_pairKernel.comp_continuous
    ((continuous_coords.comp continuous_fst).prodMk (continuous_coords.comp continuous_snd))
    fun u => ⟨u.1.t_pos, u.2.t_pos⟩

/-- The kernel has positive mass. -/
theorem integral_pairKernel_pos (x : UpperHalfSpace) :
    0 < ∫ p : UpperHalfSpace, pairKernel (coords p) (coords x) := by
  rw [funext fun p : UpperHalfSpace => pairKernel_comm (coords p) (coords x),
    integral_comp_coords (pairKernel (coords x))]
  have hsub := kernelBox_subset (o := coords x) x.t_pos
  have hc : ContDiff ℝ 0 (fun y : ℂ × ℝ => 1 / y.2 ^ 3 * pairKernel (coords x) y) ∧
      HasCompactSupport fun y : ℂ × ℝ => 1 / y.2 ^ 3 * pairKernel (coords x) y :=
    contDiff_of_eq_zero (isCompact_kernelBox _) hsub
      (contDiffOn_zero.2 ((continuousOn_const.div (by fun_prop)
        fun y hy => pow_ne_zero 3 (ne_of_gt (show (0 : ℝ) < y.2 from hy))).mul
        (contDiff_pairKernel x.t_pos).continuous.continuousOn))
      fun y hy => by simp [pairKernel_eq_zero_of_notMem hy]
  simp only [smul_eq_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
    simp [pairKernel_eq_zero_of_notMem fun hm => hy (hsub hm)]]
  refine (contDiff_zero.1 hc.1).integral_pos_of_hasCompactSupport_nonneg_nonzero hc.2
    (fun y => ?_) (x := coords x) (mul_ne_zero (div_ne_zero one_ne_zero
      (pow_ne_zero 3 x.t_pos.ne')) ((pairKernel_self (o := coords x) x.t_pos).trans_ne one_ne_zero))
  by_cases hy : y ∈ kernelBox (coords x)
  · exact mul_nonneg (div_nonneg zero_le_one (pow_nonneg (le_of_lt (hsub hy)) 3))
      (pairKernel_nonneg _ _)
  · simp [pairKernel_eq_zero_of_notMem hy]

/-- The kernel is integrable in the centre. -/
theorem integrable_pairKernel (x : UpperHalfSpace) :
    Integrable fun p : UpperHalfSpace => pairKernel (coords p) (coords x) :=
  (continuous_pairKernel_coords.comp (continuous_id.prodMk continuous_const)
    ).integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall x 10)
      fun p hp => pairKernel_eq_zero_of_dist (by rw [dist_comm]; simpa using hp))

/-- The differential of the kernel is integrable in the centre. -/
theorem integrable_fderiv_pairKernel (x : UpperHalfSpace) :
    Integrable fun p : UpperHalfSpace => fderiv ℝ (pairKernel (coords p)) (coords x) :=
  (continuous_fderiv_pairKernel_coords.comp (continuous_id.prodMk continuous_const)
    ).integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall x 10)
      fun p hp => fderiv_pairKernel_eq_zero_of_dist (by rw [dist_comm]; simpa using hp))

/-- The gradient of the kernel integrates to zero in the centre. -/
theorem integral_fderiv_pairKernel_eq_zero (x : UpperHalfSpace) :
    ∫ p : UpperHalfSpace, fderiv ℝ (pairKernel (coords p)) (coords x) = 0 := by
  have hU : IsOpen {y : ℂ × ℝ | 0 < y.2} := isOpen_lt continuous_const continuous_snd
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1
    (hU.mem_nhds (show (0 : ℝ) < (coords x).2 from x.t_pos))
  set C : Set UpperHalfSpace := coords ⁻¹' closedBall (coords x) r
  have hC : IsCompact C := by
    refine isOpenEmbedding_coords.isInducing.isCompact_preimage' (isCompact_closedBall _ _) ?_
    rw [range_coords]; exact hrU
  obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall x
  set B : Set UpperHalfSpace := closedBall x (R + 10)
  obtain ⟨M, hM⟩ := ((isCompact_closedBall x (R + 10)).prod hC).exists_bound_of_continuousOn
    continuous_fderiv_pairKernel_coords.continuousOn
  have hconst : (fun y => ∫ p : UpperHalfSpace, pairKernel (coords p) y) =ᶠ[𝓝 (coords x)]
      fun _ => ∫ p : UpperHalfSpace, pairKernel (coords p) (coords x) := by
    filter_upwards [hU.mem_nhds (show (0 : ℝ) < (coords x).2 from x.t_pos)] with y hy
    show ∫ p : UpperHalfSpace, pairKernel (coords p) (coords (UpperHalfSpace.mk y.1 y.2 hy)) = _
    simp only [pairKernel_comm (coords _) (coords (UpperHalfSpace.mk y.1 y.2 hy)),
      pairKernel_comm (coords _) (coords x)]
    exact integral_pairKernel_coords_eq _ _
  have hd : HasFDerivAt (fun y => ∫ p : UpperHalfSpace, pairKernel (coords p) y)
      (∫ p : UpperHalfSpace, fderiv ℝ (pairKernel (coords p)) (coords x)) (coords x) := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := closedBall (coords x) r)
      (F' := fun y p => fderiv ℝ (pairKernel (coords p)) y)
      (bound := B.indicator fun _ => M) (closedBall_mem_nhds _ hr) ?_ (integrable_pairKernel x)
      (integrable_fderiv_pairKernel x).aestronglyMeasurable ?_ ?_ ?_
    · filter_upwards [hU.mem_nhds (show (0 : ℝ) < (coords x).2 from x.t_pos)] with y hy
      exact (integrable_pairKernel (UpperHalfSpace.mk y.1 y.2 hy)).aestronglyMeasurable
    · refine Eventually.of_forall fun p y hy => ?_
      have hq : UpperHalfSpace.mk y.1 y.2 (hrU hy) ∈ C := hy
      by_cases hp : p ∈ B
      · rw [indicator_of_mem hp]
        exact hM (p, UpperHalfSpace.mk y.1 y.2 (hrU hy)) ⟨hp, hq⟩
      · rw [indicator_of_notMem hp]
        refine le_of_eq (norm_eq_zero.2 (fderiv_pairKernel_eq_zero_of_dist
          (x := UpperHalfSpace.mk y.1 y.2 (hrU hy)) ?_))
        rw [mem_closedBall, not_le] at hp
        have := mem_closedBall.1 (hR hq)
        have := dist_triangle p (UpperHalfSpace.mk y.1 y.2 (hrU hy)) x
        rw [dist_comm (UpperHalfSpace.mk y.1 y.2 (hrU hy)) p]
        linarith
    · exact (integrableOn_const
        (isCompact_closedBall x (R + 10)).measure_lt_top.ne).integrable_indicator
        measurableSet_closedBall
    · exact Eventually.of_forall fun p y hy =>
        (((contDiff_pairKernel p.t_pos).differentiable (by simp)) y).hasFDerivAt
  exact (hd.congr_of_eventuallyEq hconst.symm).unique (hasFDerivAt_const _ _)

end SpineCalculus.InfinitesimalRigidity

end
