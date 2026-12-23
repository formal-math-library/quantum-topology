/-
The disc onto the tail of a finger beyond a level.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Straightening
import Canon.Lemmas.Sutured.NotTaut.TailPolygon
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The disc onto a tail

Beyond a level the finger is a bigon between the vertical and the graph of the profile.  The disc
maps onto it with positive orientation: the right half circle runs down the vertical, the left
half circle up the graph, from the upper meeting point at `-i` to the lower one at `i`.

## Main definitions

* `Sutured.tailMap`: the map of the disc.

## Main results

* `Sutured.hasDerivAt_fingerProfile`: the derivative of the profile where it is positive.
* `Sutured.tailMap_mem_tail_iff`, `exists_tailMap_eq`, `eq_of_tailMap_eq`: the open disc covers
  the tail once.
* `Sutured.exists_hasFDerivAt_tailMap`: with positive orientation.
-/

open Set Metric Filter Topology
open Complex (I)
open scoped Real

noncomputable section

namespace Sutured

variable {c : ℝ}

/-- The derivative of the profile where it is positive. -/
theorem hasDerivAt_fingerProfile {y : ℝ} (hy : |y| < 1 / 2) :
    HasDerivAt fingerProfile (fingerProfile y * (-(8 * y) / (1 - 4 * y ^ 2) ^ 2)) y := by
  have h : y ^ 2 < (1 / 2) ^ 2 := by rw [← sq_abs y]; gcongr
  have h0 : 1 - 4 * y ^ 2 ≠ 0 := by linarith
  have h1 : HasDerivAt (fun y : ℝ => 1 - 4 * y ^ 2) (-(8 * y)) y := by
    have h2 := (((hasDerivAt_id y).pow 2).const_mul (4 : ℝ)).const_sub 1
    exact h2.congr_deriv (by simp; ring)
  have h2 := ((h1.inv h0).const_sub 1).exp.const_mul (3 / 2 : ℝ)
  refine (h2.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [(continuous_abs.tendsto y).eventually (gt_mem_nhds hy)] with u hu
    simp only [Pi.inv_apply, fingerProfile_of_lt hu]
  · rw [fingerProfile_of_lt hy]
    simp only [Pi.inv_apply]
    ring

/-- The map of the disc onto the closed tail beyond the level. -/
def tailMap (c : ℝ) (z : ℂ) : ℂ :=
  ((c + (fingerProfile (-(fingerHeight c * z.im)) - c) *
      ((1 - z.re / Real.sqrt (1 - z.im ^ 2)) / 2) : ℝ) : ℂ) +
    ((-(fingerHeight c * z.im) : ℝ) : ℂ) * I

/-- The height of the image. -/
@[simp] theorem tailMap_im (c : ℝ) (z : ℂ) : (tailMap c z).im = -(fingerHeight c * z.im) := by
  simp [tailMap]

/-- The abscissa of the image. -/
theorem tailMap_re (c : ℝ) (z : ℂ) : (tailMap c z).re =
    c + (fingerProfile (-(fingerHeight c * z.im)) - c) *
      ((1 - z.re / Real.sqrt (1 - z.im ^ 2)) / 2) := by
  simp [tailMap]

/-- The position across the tail of a point of the disc lies between `0` and `1`. -/
theorem position_mem_Icc {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    (1 - z.re / Real.sqrt (1 - z.im ^ 2)) / 2 ∈ Icc (0 : ℝ) 1 := by
  have hn : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have h := Complex.sq_norm z
    rw [Complex.normSq_apply] at h
    nlinarith [norm_nonneg z, mem_closedBall_zero_iff.1 hz]
  have h0 : 0 ≤ 1 - z.im ^ 2 := by nlinarith
  have h1 : |z.re| ≤ Real.sqrt (1 - z.im ^ 2) :=
    Real.abs_le_sqrt (by linarith)
  have h2 : |z.re / Real.sqrt (1 - z.im ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_one_of_le₀ h1 (Real.sqrt_nonneg _)
  obtain ⟨h3, h4⟩ := abs_le.1 h2
  exact ⟨by linarith, by linarith⟩

/-- The disc goes into the closed tail. -/
theorem tailMap_mem_closedTail (hc : c ∈ Ioo (0 : ℝ) (3 / 2)) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    c ≤ (tailMap c z).re ∧ (tailMap c z).re ≤ fingerProfile (tailMap c z).im ∧
      |(tailMap c z).im| ≤ fingerHeight c := by
  obtain ⟨⟨hh0, -⟩, -⟩ := fingerHeight_spec hc
  have him : |(tailMap c z).im| ≤ fingerHeight c := by
    rw [tailMap_im, abs_neg, abs_mul, abs_of_pos hh0]
    exact mul_le_of_le_one_right hh0.le
      ((Complex.abs_im_le_norm z).trans (mem_closedBall_zero_iff.1 hz))
  have hg := (lt_fingerProfile_iff hc).2.2 him
  obtain ⟨hq0, hq1⟩ := position_mem_Icc hz
  rw [tailMap_im] at hg ⊢
  rw [tailMap_re]
  exact ⟨by nlinarith, by nlinarith, by rwa [tailMap_im] at him⟩

/-- The disc goes into the rectangle. -/
theorem tailMap_mem_fingerBox (hc : c ∈ Ioo (0 : ℝ) (3 / 2)) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) : tailMap c z ∈ fingerBox := by
  obtain ⟨h1, h2, h3⟩ := tailMap_mem_closedTail hc hz
  exact closedStrip_subset_fingerBox
    ⟨hc.1.le.trans h1, h2, h3.trans (fingerHeight_spec hc).1.2.le⟩

/-- The map is continuous on the closed disc. -/
theorem continuousOn_tailMap (hc : c ∈ Ioo (0 : ℝ) (3 / 2)) :
    ContinuousOn (tailMap c) (closedBall (0 : ℂ) 1) := by
  have hG : Continuous fun z : ℂ => fingerProfile (-(fingerHeight c * z.im)) - c :=
    (contDiff_fingerProfile.continuous.comp (by fun_prop)).sub continuous_const
  refine (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.add fun z₀ hz₀ => ?_)).add
    (Continuous.continuousOn (by fun_prop))
  by_cases hs : Real.sqrt (1 - z₀.im ^ 2) = 0
  · have h1 : z₀.im ^ 2 = 1 := by
      have hb : |z₀.im| ≤ 1 :=
        (Complex.abs_im_le_norm z₀).trans (mem_closedBall_zero_iff.1 hz₀)
      have h0 : z₀.im ^ 2 ≤ 1 := by
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) hb
      have h2 := (Real.sqrt_eq_zero (sub_nonneg.2 h0)).1 hs
      linarith
    have hgap : fingerProfile (-(fingerHeight c * z₀.im)) - c = 0 := by
      rw [sub_eq_zero, fingerProfile_eq_iff hc]
      rcases sq_eq_one_iff.1 h1 with h | h <;> simp [h]
    show Tendsto _ _ _
    simp only [hgap, zero_mul]
    refine squeeze_zero_norm' (a := fun z => |fingerProfile (-(fingerHeight c * z.im)) - c|) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with z hz
      obtain ⟨hq0, hq1⟩ := position_mem_Icc hz
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hq0]
      exact mul_le_of_le_one_right (abs_nonneg _) hq1
    · have := (continuous_abs.comp hG).continuousWithinAt (s := closedBall (0 : ℂ) 1) (x := z₀)
      rw [ContinuousWithinAt, Function.comp_apply, hgap, abs_zero] at this
      exact this
  · exact (hG.continuousAt.mul ((continuousAt_const.sub (Complex.continuous_re.continuousAt.div
      (by fun_prop) hs)).div_const 2)).continuousWithinAt

/-- On the right half circle the map runs down the vertical at the level. -/
theorem tailMap_exp_of_cos_nonneg (hc : c ∈ Ioo (0 : ℝ) (3 / 2)) {t : ℝ}
    (ht : 0 ≤ Real.cos t) :
    tailMap c (Complex.exp (t * I)) = ⟨c, -(fingerHeight c * Real.sin t)⟩ := by
  refine Complex.ext ?_ (by simp [Complex.exp_ofReal_mul_I_im])
  rw [tailMap_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rcases ht.lt_or_eq with h | h
  · rw [show Real.sqrt (1 - Real.sin t ^ 2) = Real.cos t by
      rw [← Real.cos_sq', Real.sqrt_sq ht], div_self h.ne']
    simp
  · have h1 : Real.sin t ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq t]
    have : fingerProfile (-(fingerHeight c * Real.sin t)) = c :=
      (fingerProfile_eq_iff hc).2 (by rcases sq_eq_one_iff.1 h1 with e | e <;> simp [e])
    simp [this]

/-- On the left half circle the map runs up the graph. -/
theorem tailMap_exp_of_cos_nonpos (hc : c ∈ Ioo (0 : ℝ) (3 / 2)) {t : ℝ}
    (ht : Real.cos t ≤ 0) :
    tailMap c (Complex.exp (t * I)) =
      ⟨fingerProfile (-(fingerHeight c * Real.sin t)), -(fingerHeight c * Real.sin t)⟩ := by
  refine Complex.ext ?_ (by simp [Complex.exp_ofReal_mul_I_im])
  rw [tailMap_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rcases ht.lt_or_eq with h | h
  · rw [show Real.sqrt (1 - Real.sin t ^ 2) = -Real.cos t by
      rw [← Real.cos_sq', Real.sqrt_sq_eq_abs, abs_of_neg h], div_neg, div_self h.ne]
    ring
  · have h1 : Real.sin t ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq t]
    have : fingerProfile (-(fingerHeight c * Real.sin t)) = c :=
      (fingerProfile_eq_iff hc).2 (by rcases sq_eq_one_iff.1 h1 with e | e <;> simp [e])
    simp [this]

/-- A point of the closed disc goes into the tail exactly when it is in the open disc. -/
theorem tailMap_mem_tail_iff (hc : c ∈ Ioo (0 : ℝ) (3 / 2)) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) : tailMap c z ∈ fingerTail c ↔ ‖z‖ < 1 := by
  obtain ⟨⟨hh0, -⟩, -⟩ := fingerHeight_spec hc
  constructor
  · intro ⟨h1, h2⟩
    by_contra hn
    have hz1 : ‖z‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hz) (not_lt.1 hn)
    have he : z = Complex.exp (z.arg * I) := by
      simpa [hz1] using (Complex.norm_mul_exp_arg_mul_I z).symm
    rw [he] at h1 h2
    rcases le_total 0 (Real.cos z.arg) with h | h
    · rw [tailMap_exp_of_cos_nonneg hc h] at h1
      exact lt_irrefl _ h1
    · rw [tailMap_exp_of_cos_nonpos hc h] at h2
      exact lt_irrefl _ h2
  · intro hn
    have hsq : z.re ^ 2 + z.im ^ 2 < 1 := by
      have h := Complex.sq_norm z
      rw [Complex.normSq_apply] at h
      nlinarith [norm_nonneg z]
    have hs : |z.re| < Real.sqrt (1 - z.im ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    have hs0 := (abs_nonneg _).trans_lt hs
    have hgap : c < fingerProfile (-(fingerHeight c * z.im)) := by
      refine (lt_fingerProfile_iff hc).1.2 ?_
      rw [abs_neg, abs_mul, abs_of_pos hh0]
      exact mul_lt_of_lt_one_right hh0 ((Complex.abs_im_le_norm z).trans_lt hn)
    have hq : |z.re / Real.sqrt (1 - z.im ^ 2)| < 1 := by
      rw [abs_div, abs_of_pos hs0]
      exact (div_lt_one hs0).2 hs
    obtain ⟨hq0, hq1⟩ := abs_lt.1 hq
    refine ⟨?_, ?_⟩
    · rw [tailMap_re]; nlinarith
    · rw [tailMap_re, tailMap_im]; nlinarith

/-- Every point of the tail is the image of a point of the open disc. -/
theorem exists_tailMap_eq (hc : c ∈ Ioo (0 : ℝ) (3 / 2)) {w : ℂ} (hw : w ∈ fingerTail c) :
    ∃ z : ℂ, ‖z‖ < 1 ∧ tailMap c z = w := by
  obtain ⟨⟨hh0, -⟩, -⟩ := fingerHeight_spec hc
  have hgap : c < fingerProfile w.im := hw.1.trans hw.2
  have hy := (lt_fingerProfile_iff hc).1.1 hgap
  set Y := -w.im / fingerHeight c
  set q := (w.re - c) / (fingerProfile w.im - c)
  have hq0 : 0 < q := div_pos (sub_pos.2 hw.1) (sub_pos.2 hgap)
  have hq1 : q < 1 := (div_lt_one (sub_pos.2 hgap)).2 (sub_lt_sub_right hw.2 c)
  have hY : |Y| < 1 := by
    rw [abs_div, abs_neg, abs_of_pos hh0]
    exact (div_lt_one hh0).2 hy
  have hY2 : Y ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one Y).2 hY
  set s := Real.sqrt (1 - Y ^ 2)
  have hs : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hs2 : s ^ 2 = 1 - Y ^ 2 := Real.sq_sqrt (by linarith)
  refine ⟨⟨s * (1 - 2 * q), Y⟩, ?_, Complex.ext ?_ ?_⟩
  · have h : ‖(⟨s * (1 - 2 * q), Y⟩ : ℂ)‖ ^ 2 < 1 := by
      rw [Complex.sq_norm, Complex.normSq_mk]
      have : (1 - 2 * q) ^ 2 < 1 := by nlinarith
      nlinarith
    exact (abs_lt_of_sq_lt_sq (by rwa [one_pow]) zero_le_one).trans_le' (le_abs_self _)
  · rw [tailMap_re]
    show c + (fingerProfile (-(fingerHeight c * Y)) - c) * ((1 - s * (1 - 2 * q) / s) / 2) = _
    rw [mul_div_cancel_left₀ _ hs.ne',
      show -(fingerHeight c * Y) = w.im by simp only [Y]; field_simp]
    simp only [q]
    field_simp [sub_ne_zero.2 hgap.ne']
    ring
  · rw [tailMap_im]
    simp only [Y]
    field_simp

/-- A point of the tail is the image of one point of the closed disc. -/
theorem eq_of_tailMap_eq (hc : c ∈ Ioo (0 : ℝ) (3 / 2)) {z z' : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) (hz' : ‖z'‖ < 1) (h : tailMap c z = tailMap c z') :
    z = z' := by
  obtain ⟨⟨hh0, -⟩, -⟩ := fingerHeight_spec hc
  have hmem := (tailMap_mem_tail_iff hc (mem_closedBall_zero_iff.2 hz'.le)).2 hz'
  have hn := (tailMap_mem_tail_iff hc hz).1 (h ▸ hmem)
  have him : z.im = z'.im := by
    simpa [hh0.ne'] using congrArg Complex.im h
  have hre := congrArg Complex.re h
  rw [tailMap_re, tailMap_re, him] at hre
  have hgap : fingerProfile (-(fingerHeight c * z'.im)) - c ≠ 0 := by
    have := hmem.1.trans hmem.2
    rw [tailMap_im] at this
    exact (sub_pos.2 this).ne'
  have hs : Real.sqrt (1 - z'.im ^ 2) ≠ 0 := by
    refine (Real.sqrt_pos.2 ?_).ne'
    have h1 : |z'.im| < 1 := (Complex.abs_im_le_norm z').trans_lt hz'
    have := (sq_lt_one_iff_abs_lt_one z'.im).2 h1
    linarith
  have h2 := mul_left_cancel₀ hgap (add_left_cancel hre)
  exact Complex.ext (by field_simp at h2; linarith) him

/-- The map has a derivative of positive determinant in the open disc. -/
theorem exists_hasFDerivAt_tailMap (hc : c ∈ Ioo (0 : ℝ) (3 / 2)) {z : ℂ} (hz : ‖z‖ < 1) :
    ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (tailMap c) L z ∧ 0 < L.det := by
  obtain ⟨⟨hh0, -⟩, -⟩ := fingerHeight_spec hc
  have hmem := (tailMap_mem_tail_iff hc (mem_closedBall_zero_iff.2 hz.le)).2 hz
  have hgap : 0 < fingerProfile (-(fingerHeight c * z.im)) - c := by
    have := hmem.1.trans hmem.2
    rw [tailMap_im] at this
    exact sub_pos.2 this
  have hs2 : 0 < 1 - z.im ^ 2 := by
    have h1 : |z.im| < 1 := (Complex.abs_im_le_norm z).trans_lt hz
    have := (sq_lt_one_iff_abs_lt_one z.im).2 h1
    linarith
  have hs : Real.sqrt (1 - z.im ^ 2) ≠ 0 := (Real.sqrt_pos.2 hs2).ne'
  have hre : DifferentiableAt ℝ (fun w : ℂ => w.re) z := Complex.reCLM.differentiableAt
  have him : DifferentiableAt ℝ (fun w : ℂ => w.im) z := Complex.imCLM.differentiableAt
  have hd : DifferentiableAt ℝ (tailMap c) z := by
    have h1 : DifferentiableAt ℝ (fun w : ℂ => Real.sqrt (1 - w.im ^ 2)) z :=
      ((him.pow 2).const_sub 1).sqrt hs2.ne'
    have h2 : DifferentiableAt ℝ (fun w : ℂ => fingerProfile (-(fingerHeight c * w.im))) z :=
      (contDiff_fingerProfile.differentiable (by simp) _).comp z (him.const_mul _).neg
    have h3 : DifferentiableAt ℝ (fun w : ℂ => w.re / Real.sqrt (1 - w.im ^ 2)) z :=
      by simpa only [div_eq_mul_inv] using hre.fun_mul (h1.fun_inv hs)
    have h4 : DifferentiableAt ℝ
        (fun w : ℂ => (1 - w.re / Real.sqrt (1 - w.im ^ 2)) / 2) z := by
      fun_prop
    exact (Complex.ofRealCLM.differentiableAt.comp z (((h2.sub_const c).mul h4).const_add c)).add
      ((Complex.ofRealCLM.differentiableAt.comp z (him.const_mul _).neg).mul_const I)
  refine ⟨_, hd.hasFDerivAt, ?_⟩
  set L := fderiv ℝ (tailMap c) z with hL
  have hIm : ∀ v, (L v).im = -(fingerHeight c * v.im) := fun v => by
    have h1 := Complex.imCLM.hasFDerivAt.comp z hd.hasFDerivAt
    have h2 : HasFDerivAt (fun w => (tailMap c w).im) (-(fingerHeight c • Complex.imCLM)) z := by
      simp only [tailMap_im]
      exact (Complex.imCLM.hasFDerivAt.const_mul _).neg
    simpa [hL] using DFunLike.congr_fun (h1.unique h2) v
  have hRe : (L 1).re = (fingerProfile (-(fingerHeight c * z.im)) - c) *
      (-(1 / Real.sqrt (1 - z.im ^ 2)) / 2) := by
    have hp : HasDerivAt (fun t : ℝ => z + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add z
    have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hp (by simp))
    have h2 : HasDerivAt (fun t : ℝ => (tailMap c (z + t)).re)
        ((fingerProfile (-(fingerHeight c * z.im)) - c) *
          (-(1 / Real.sqrt (1 - z.im ^ 2)) / 2)) 0 := by
      simp only [tailMap_re, Complex.add_im, Complex.ofReal_im, add_zero, Complex.add_re,
        Complex.ofReal_re]
      exact (((((hasDerivAt_id (0 : ℝ)).const_add z.re).div_const _).const_sub 1).div_const
        2).const_mul _ |>.const_add c
    exact h1.unique h2
  have hdet : L.det = (L 1).re * (L I).im - (L I).re * (L 1).im := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
  rw [hdet, hIm, hIm, hRe]
  simp only [Complex.I_im, Complex.one_im, mul_zero, neg_zero, sub_zero, mul_one]
  have hpos : 0 < (1 / Real.sqrt (1 - z.im ^ 2)) := one_div_pos.2 (Real.sqrt_pos.2 hs2)
  nlinarith [mul_pos (mul_pos hgap hh0) hpos]

end Sutured

end
