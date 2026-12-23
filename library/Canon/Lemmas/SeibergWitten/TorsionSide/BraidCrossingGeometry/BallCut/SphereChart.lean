/-
The space of a box as the three-sphere less a point of the crossing circle's axis.
-/
import Canon.Lemmas.Kirby.CrossingCircle.TwistTube
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The sphere coordinates of a box

`ℝ × ℂ` is identified with the unit sphere of `ℂ × ℂ` less `(1, 0)`, commuting with the rotations
about the axis, so that the circle `(0, 3 e^{it})` is `ζ = 0`, the points `(± 1, 0)` go to
`(± i, 0)` and near the circle `ζ` is the vector of the turn, the coordinate of the tube of the
crossing circle.

## Main definitions

* `SeibergWitten.TorsionSide.BallCut.toBall`, `BallCut.ofBall`: the identification.

## Main results

* `SeibergWitten.TorsionSide.BallCut.ofBall_toBall`, `BallCut.toBall_ofBall`,
  `BallCut.contDiff_toBall`, `BallCut.contDiffAt_ofBall`: it is a diffeomorphism.
* `SeibergWitten.TorsionSide.BallCut.ofBall_eq_halfPlane`: it near the circle.
-/

open Set Filter Complex
open scoped ContDiff Topology

noncomputable section

namespace SeibergWitten.TorsionSide.BallCut

/-- The square of the radius over the distance to `5` of the level. -/
def levelRatio (q : ℝ) : ℝ :=
  1 + 5 * Real.smoothTransition (q - 7) / (q - 5) +
    Real.smoothTransition (q - 10) / (13 - q)

/-- The square of the radius at a level: the identity on `[8, 10]`. -/
def levelHeight (q : ℝ) : ℝ :=
  (q - 5) * levelRatio q

theorem levelHeight_eq (q : ℝ) : levelHeight q =
    (q - 5) + 5 * Real.smoothTransition (q - 7) +
      (q - 5) * (Real.smoothTransition (q - 10) / (13 - q)) := by
  rcases eq_or_ne q 5 with rfl | h
  · simp [levelHeight, Real.smoothTransition.zero_of_nonpos (show (5 : ℝ) - 7 ≤ 0 by norm_num)]
  · rw [levelHeight, levelRatio, mul_add, mul_add, mul_one,
      mul_div_cancel₀ _ (sub_ne_zero.2 h)]

theorem levelRatio_pos {q : ℝ} (hq : q < 13) : 0 < levelRatio q := by
  have h1 : 0 ≤ 5 * Real.smoothTransition (q - 7) / (q - 5) := by
    rcases le_or_gt q 5 with h | h
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, zero_div]
    · exact div_nonneg (mul_nonneg (by norm_num) (Real.smoothTransition.nonneg _)) (by linarith)
  have h2 : 0 ≤ Real.smoothTransition (q - 10) / (13 - q) :=
    div_nonneg (Real.smoothTransition.nonneg _) (by linarith)
  simp only [levelRatio]
  linarith

theorem contDiffAt_levelRatio {q : ℝ} (hq : q < 13) : ContDiffAt ℝ ∞ levelRatio q := by
  have hst : ∀ c : ℝ, ContDiffAt ℝ ∞ (fun t : ℝ => Real.smoothTransition (t - c)) q := fun c =>
    Real.smoothTransition.contDiffAt.comp q (contDiffAt_id.sub contDiffAt_const)
  refine (contDiffAt_const.add ?_).add
    ((hst 10).div (contDiffAt_const.sub contDiffAt_id) (sub_ne_zero.2 hq.ne'))
  rcases lt_or_ge q 6 with h | h
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with t ht
    rw [Real.smoothTransition.zero_of_nonpos (show t - 7 ≤ 0 by linarith [mem_Iio.1 ht]),
      mul_zero, zero_div]
  · exact (contDiffAt_const.mul (hst 7)).div (contDiffAt_id.sub contDiffAt_const)
      (by linarith)

theorem contDiffAt_levelHeight {q : ℝ} (hq : q < 13) : ContDiffAt ℝ ∞ levelHeight q :=
  (contDiffAt_id.sub contDiffAt_const).mul (contDiffAt_levelRatio hq)

theorem levelHeight_deriv_pos {q : ℝ} (hq : q < 13) : 0 < deriv levelHeight q := by
  have hst : ∀ c : ℝ, HasDerivAt (fun t : ℝ => Real.smoothTransition (t - c))
      (deriv Real.smoothTransition (q - c)) q := fun c => by
    simpa [Function.comp_def] using ((Real.smoothTransition.contDiff (n := 1)).differentiable
      (by simp) _).hasDerivAt.comp q ((hasDerivAt_id q).sub_const c)
  have h1 : HasDerivAt (fun t => (t - 5) * (Real.smoothTransition (t - 10) / (13 - t)))
      (1 * (Real.smoothTransition (q - 10) / (13 - q)) + (q - 5) *
        ((deriv Real.smoothTransition (q - 10) * (13 - q) -
          Real.smoothTransition (q - 10) * -1) / (13 - q) ^ 2)) q :=
    ((hasDerivAt_id q).sub_const 5).mul ((hst 10).fun_div
      ((hasDerivAt_id q).const_sub 13) (sub_ne_zero.2 hq.ne'))
  have h : HasDerivAt levelHeight (1 + 5 * deriv Real.smoothTransition (q - 7) +
      (1 * (Real.smoothTransition (q - 10) / (13 - q)) + (q - 5) *
        ((deriv Real.smoothTransition (q - 10) * (13 - q) -
          Real.smoothTransition (q - 10) * -1) / (13 - q) ^ 2))) q := by
    rw [show levelHeight = _ from funext levelHeight_eq]
    exact (((hasDerivAt_id q).sub_const 5).add ((hst 7).const_mul 5)).add h1
  rw [h.deriv]
  have hd : ∀ x, 0 ≤ deriv Real.smoothTransition x := fun x =>
    Real.smoothTransition.monotone.deriv_nonneg
  have h0 := Real.smoothTransition.nonneg (q - 10)
  have h2 : 0 ≤ Real.smoothTransition (q - 10) / (13 - q) := div_nonneg h0 (by linarith)
  have h3 : 0 ≤ (q - 5) * ((deriv Real.smoothTransition (q - 10) * (13 - q) -
      Real.smoothTransition (q - 10) * -1) / (13 - q) ^ 2) := by
    rcases le_or_gt 5 q with h5 | h5
    · have := mul_nonneg (hd (q - 10)) (show (0 : ℝ) ≤ 13 - q by linarith)
      exact mul_nonneg (by linarith) (div_nonneg (by linarith) (sq_nonneg _))
    · have hz : deriv Real.smoothTransition (q - 10) = 0 := by
        rw [EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)) ?_, deriv_const]
        filter_upwards [Iio_mem_nhds (show q - 10 < 0 by linarith)] with t ht
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt ht)
      rw [hz, Real.smoothTransition.zero_of_nonpos (by linarith)]
      simp
  linarith [hd (q - 7)]

theorem strictMonoOn_levelHeight : StrictMonoOn levelHeight (Iio 13) :=
  strictMonoOn_of_deriv_pos (convex_Iio 13)
    (fun q hq => (contDiffAt_levelHeight hq).continuousAt.continuousWithinAt) fun q hq =>
      levelHeight_deriv_pos (by rwa [interior_Iio] at hq)

theorem levelHeight_of_le {q : ℝ} (hq : q ≤ 7) : levelHeight q = q - 5 := by
  simp [levelHeight_eq, Real.smoothTransition.zero_of_nonpos (show q - 7 ≤ 0 by linarith),
    Real.smoothTransition.zero_of_nonpos (show q - 10 ≤ 0 by linarith)]

theorem levelHeight_of_mem {q : ℝ} (h8 : 8 ≤ q) (h10 : q ≤ 10) : levelHeight q = q := by
  simp [levelHeight_eq, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ q - 7 by linarith),
    Real.smoothTransition.zero_of_nonpos (show q - 10 ≤ 0 by linarith)]

theorem surjOn_levelHeight : SurjOn levelHeight (Iio 13) univ := by
  intro y _
  rcases le_or_gt y 0 with hy | hy
  · exact ⟨y + 5, show y + 5 < 13 by linarith, by rw [levelHeight_of_le (by linarith)]; ring⟩
  obtain ⟨b, hb5, hb13, hby⟩ : ∃ b, 5 ≤ b ∧ b < 13 ∧ y ≤ levelHeight b := by
    obtain ⟨e, he, he1, hey⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ y ≤ 7 / e := by
      refine ⟨min 1 (7 / y), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
      rw [le_div_iff₀ (lt_min one_pos (by positivity))]
      calc y * min 1 (7 / y) ≤ y * (7 / y) := mul_le_mul_of_nonneg_left (min_le_right _ _) hy.le
        _ = 7 := by field_simp
    refine ⟨13 - e, by linarith, by linarith, hey.trans ?_⟩
    rw [levelHeight_eq, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 13 - e - 10 by linarith),
      show 13 - (13 - e) = e by ring]
    have h7 : 7 / e ≤ (13 - e - 5) * (1 / e) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (by linarith) he.le
    linarith [Real.smoothTransition.nonneg (13 - e - 7)]
  obtain ⟨q, hq, e⟩ := intermediate_value_Icc hb5 (fun q hq =>
    (contDiffAt_levelHeight (hq.2.trans_lt hb13)).continuousAt.continuousWithinAt)
    ⟨by rw [levelHeight_of_le (by norm_num), sub_self]; exact hy.le, hby⟩
  exact ⟨q, hq.2.trans_lt hb13, e⟩

/-- The level of a square of radius. -/
def levelOf : ℝ → ℝ :=
  Function.invFunOn levelHeight (Iio 13)

theorem levelOf_lt (y : ℝ) : levelOf y < 13 :=
  Function.invFunOn_mem (surjOn_levelHeight (mem_univ y))

theorem levelHeight_levelOf (y : ℝ) : levelHeight (levelOf y) = y :=
  Function.invFunOn_eq (surjOn_levelHeight (mem_univ y))

theorem levelOf_levelHeight {q : ℝ} (hq : q < 13) : levelOf (levelHeight q) = q :=
  strictMonoOn_levelHeight.injOn.leftInvOn_invFunOn hq

theorem five_le_levelOf {y : ℝ} (hy : 0 ≤ y) : 5 ≤ levelOf y := by
  by_contra h
  have h1 := levelHeight_levelOf y
  rw [levelHeight_of_le (by linarith [not_le.1 h])] at h1
  linarith [not_le.1 h]

theorem contDiff_levelOf : ContDiff ℝ ∞ levelOf := contDiff_iff_contDiffAt.2 fun y => by
  obtain ⟨q, hq, rfl⟩ := surjOn_levelHeight (mem_univ y)
  have hd : HasFDerivAt levelHeight (ContinuousLinearEquiv.unitsEquivAut ℝ
      (Units.mk0 _ (levelHeight_deriv_pos hq).ne') : ℝ →L[ℝ] ℝ) q := by
    refine ((contDiffAt_levelHeight hq).differentiableAt (by simp)).hasDerivAt.hasFDerivAt
      |>.congr_fderiv (ContinuousLinearMap.ext fun z => ?_)
    simp
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine ((contDiffAt_levelHeight hq).to_localInverse hd hn).congr_of_eventuallyEq ?_
  exact ((contDiffAt_levelHeight hq).hasStrictFDerivAt' hd hn).localInverse_unique
    (eventually_of_mem (Iio_mem_nhds hq) fun _ ht => levelOf_levelHeight ht)

/-- The identification of `ℝ × ℂ` with the sphere less `(1, 0)`. -/
def toBall (p : ℝ × ℂ) : ℂ × ℂ :=
  let q := levelOf (‖p.2‖ ^ 2)
  let a := (13 - q) / (4 * (1 + p.1 ^ 2))
  (((1 - a : ℝ) : ℂ) + ((a * p.1 : ℝ) : ℂ) * I, √(a / (4 * levelRatio q)) • p.2)

/-- Its inverse. -/
def ofBall (v : ℂ × ℂ) : ℝ × ℂ :=
  let q := 13 - 4 * ((1 - v.1.re) + v.1.im ^ 2 / (1 - v.1.re))
  (v.1.im / (1 - v.1.re), √(4 * levelRatio q / (1 - v.1.re)) • v.2)

theorem toBall_fst_re (p : ℝ × ℂ) :
    (toBall p).1.re = 1 - (13 - levelOf (‖p.2‖ ^ 2)) / (4 * (1 + p.1 ^ 2)) := by
  simp only [toBall, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]
  ring

theorem toBall_re_lt_one (p : ℝ × ℂ) : (toBall p).1.re < 1 := by
  rw [toBall_fst_re]
  have := div_pos (sub_pos.2 (levelOf_lt (‖p.2‖ ^ 2)))
    (show 0 < 4 * (1 + p.1 ^ 2) by positivity)
  linarith

theorem sq_norm_toBall (p : ℝ × ℂ) : ‖(toBall p).1‖ ^ 2 + ‖(toBall p).2‖ ^ 2 = 1 := by
  set q := levelOf (‖p.2‖ ^ 2)
  have hq : q < 13 := levelOf_lt _
  have hk := levelRatio_pos hq
  have hu : 0 < 4 * (1 + p.1 ^ 2) := by positivity
  have hr : ‖p.2‖ ^ 2 = (q - 5) * levelRatio q := (levelHeight_levelOf _).symm
  have ha : 0 ≤ (13 - q) / (4 * (1 + p.1 ^ 2)) / (4 * levelRatio q) :=
    div_nonneg (div_nonneg (by linarith) hu.le) (by linarith)
  show ‖(((1 - (13 - q) / (4 * (1 + p.1 ^ 2))) : ℝ) : ℂ) +
      (((13 - q) / (4 * (1 + p.1 ^ 2)) * p.1 : ℝ) : ℂ) * I‖ ^ 2 +
    ‖√((13 - q) / (4 * (1 + p.1 ^ 2)) / (4 * levelRatio q)) • p.2‖ ^ 2 = 1
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt ha, hr,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  field_simp
  ring

theorem ofBall_toBall (p : ℝ × ℂ) : ofBall (toBall p) = p := by
  set q := levelOf (‖p.2‖ ^ 2)
  have hq : q < 13 := levelOf_lt _
  have hk := levelRatio_pos hq
  set a := (13 - q) / (4 * (1 + p.1 ^ 2)) with ha_def
  have ha : 0 < a := div_pos (by linarith) (by positivity)
  have h1 : (toBall p).1 = ((1 - a : ℝ) : ℂ) + ((a * p.1 : ℝ) : ℂ) * I := rfl
  have h2 : (toBall p).2 = √(a / (4 * levelRatio q)) • p.2 := rfl
  have hre : 1 - (toBall p).1.re = a := by simp [h1]
  have him : (toBall p).1.im = a * p.1 := by simp [h1]
  have hlevel : 13 - 4 * (a + (a * p.1) ^ 2 / a) = q := by
    rw [mul_pow, show a ^ 2 * p.1 ^ 2 / a = a * p.1 ^ 2 by field_simp,
      show a + a * p.1 ^ 2 = a * (1 + p.1 ^ 2) by ring, ha_def]
    field_simp
    ring
  simp only [ofBall, hre, him, hlevel, h2]
  refine Prod.ext (by field_simp) ?_
  rw [smul_smul, ← Real.sqrt_mul (by positivity),
    show 4 * levelRatio q / a * (a / (4 * levelRatio q)) = 1 by field_simp, Real.sqrt_one, one_smul]

theorem toBall_ofBall {v : ℂ × ℂ} (hv : ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 = 1) (h1 : v.1.re < 1) :
    toBall (ofBall v) = v := by
  obtain ⟨⟨X, S⟩, η⟩ := v
  replace h1 : X < 1 := h1
  set a := 1 - X with ha_def
  have ha : 0 < a := sub_pos.2 h1
  set q := 13 - 4 * (a + S ^ 2 / a) with hq_def
  have hq : q < 13 := by
    have := div_nonneg (sq_nonneg S) ha.le
    rw [hq_def]; linarith
  have hk := levelRatio_pos hq
  have hη : ‖η‖ ^ 2 = a * (q - 5) / 4 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk] at hv
    simp only at hv
    rw [hq_def]
    field_simp
    rw [ha_def]
    linear_combination 4 * hv
  have hof : ofBall (⟨X, S⟩, η) = (S / a, √(4 * levelRatio q / a) • η) := rfl
  have hlev : levelOf (‖√(4 * levelRatio q / a) • η‖ ^ 2) = q := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity), hη,
      show 4 * levelRatio q / a * (a * (q - 5) / 4) = levelHeight q by
        rw [levelHeight]; field_simp, levelOf_levelHeight hq]
  have hA : (13 - q) / (4 * (1 + (S / a) ^ 2)) = a := by
    rw [hq_def]
    field_simp
    ring
  simp only [hof, toBall, hlev, hA]
  refine Prod.ext (Complex.ext ?_ ?_) ?_
  · simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, ha_def]
    ring
  · simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    field_simp
    ring
  rw [smul_smul, ← Real.sqrt_mul (by positivity),
    show a / (4 * levelRatio q) * (4 * levelRatio q / a) = 1 by field_simp, Real.sqrt_one, one_smul]

theorem contDiff_toBall : ContDiff ℝ ∞ toBall := by
  have hq : ContDiff ℝ ∞ fun p : ℝ × ℂ => levelOf (‖p.2‖ ^ 2) :=
    contDiff_levelOf.comp ((contDiff_norm_sq ℝ).comp contDiff_snd)
  have ha : ContDiff ℝ ∞ fun p : ℝ × ℂ => (13 - levelOf (‖p.2‖ ^ 2)) / (4 * (1 + p.1 ^ 2)) :=
    (contDiff_const.sub hq).div (contDiff_const.mul (contDiff_const.add (contDiff_fst.pow 2)))
      fun p => by positivity
  refine ((ofRealCLM.contDiff.comp (contDiff_const.sub ha)).add
    ((ofRealCLM.contDiff.comp (ha.mul contDiff_fst)).mul contDiff_const)).prodMk ?_
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  have hk := levelRatio_pos (levelOf_lt (‖p.2‖ ^ 2))
  have hkc : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => levelRatio (levelOf (‖p.2‖ ^ 2))) p :=
    ContDiffAt.comp (g := levelRatio) p (contDiffAt_levelRatio (levelOf_lt (‖p.2‖ ^ 2)))
      hq.contDiffAt
  exact ((ha.contDiffAt.div (contDiffAt_const.mul hkc) (by positivity)).sqrt
    (div_pos (div_pos (sub_pos.2 (levelOf_lt _)) (by positivity)) (by positivity)).ne').smul
      contDiffAt_snd

theorem contDiffAt_ofBall {v : ℂ × ℂ} (h1 : v.1.re < 1) : ContDiffAt ℝ ∞ ofBall v := by
  have hre : ContDiffAt ℝ ∞ (fun v : ℂ × ℂ => 1 - v.1.re) v :=
    contDiffAt_const.sub (reCLM.contDiff.contDiffAt.comp v contDiffAt_fst)
  have him : ContDiffAt ℝ ∞ (fun v : ℂ × ℂ => v.1.im) v :=
    imCLM.contDiff.contDiffAt.comp v contDiffAt_fst
  have hne : 1 - v.1.re ≠ 0 := (sub_pos.2 h1).ne'
  have hq : 13 - 4 * ((1 - v.1.re) + v.1.im ^ 2 / (1 - v.1.re)) < 13 := by
    have := div_nonneg (sq_nonneg v.1.im) (sub_pos.2 h1).le
    linarith
  have hk : ContDiffAt ℝ ∞ (fun v : ℂ × ℂ =>
      levelRatio (13 - 4 * ((1 - v.1.re) + v.1.im ^ 2 / (1 - v.1.re)))) v :=
    ContDiffAt.comp (g := levelRatio) v (contDiffAt_levelRatio hq)
      (contDiffAt_const.sub (contDiffAt_const.mul (hre.add ((him.pow 2).div hre hne))))
  exact (him.div hre hne).prodMk ((((contDiffAt_const.mul hk).div hre hne).sqrt
    (div_pos (mul_pos four_pos (levelRatio_pos hq)) (sub_pos.2 h1)).ne').smul contDiffAt_snd)

/-- Near the circle it is the inverse of the vector of the turn. -/
theorem ofBall_eq_halfPlane {d : ℂ} (hd : ‖d‖ < 1 / 16) (t : ℝ) :
    ofBall (d, √(1 - ‖d‖ ^ 2) • exp (t * I)) =
      ((Kirby.CrossingCircle.halfPlane d).1,
        (√((Kirby.CrossingCircle.halfPlane d).2) : ℂ) * exp (t * I)) := by
  have hx := abs_le.1 ((abs_re_le_norm d).trans hd.le)
  have hy := abs_le.1 ((abs_im_le_norm d).trans hd.le)
  have ha : 0 < 1 - d.re := by linarith
  have hN : 0 < (1 - d.re) * (1 - d.re) + d.im * d.im := by nlinarith [sq_nonneg d.im]
  set q := 13 - 4 * ((1 - d.re) + d.im ^ 2 / (1 - d.re)) with hq_def
  have hq0 : 0 ≤ d.im ^ 2 / (1 - d.re) := div_nonneg (sq_nonneg _) ha.le
  have hq1 : d.im ^ 2 / (1 - d.re) ≤ 1 / 15 := by
    rw [div_le_iff₀ ha]; nlinarith
  have hq8 : 8 ≤ q := by rw [hq_def]; linarith
  have hq10 : q ≤ 10 := by rw [hq_def]; linarith
  have h1 : (Kirby.CrossingCircle.halfPlane d).1 = d.im / (1 - d.re) := by
    simp [Kirby.CrossingCircle.halfPlane, div_re, div_im, normSq_apply]
    field_simp
  have h2 : (Kirby.CrossingCircle.halfPlane d).2 = q := by
    rw [hq_def]
    simp [Kirby.CrossingCircle.halfPlane, div_re, normSq_apply]
    field_simp
    ring
  refine Prod.ext h1.symm ?_
  show √(4 * levelRatio q / (1 - d.re)) • √(1 - ‖d‖ ^ 2) • exp (t * I) = _
  have hk := levelRatio_pos (show q < 13 by linarith)
  rw [smul_smul, ← Real.sqrt_mul (by positivity), Complex.real_smul, h2]
  congr 3
  have hh := levelHeight_of_mem hq8 hq10
  rw [levelHeight] at hh
  have hη : 1 - ‖d‖ ^ 2 = (1 - d.re) * (q - 5) / 4 := by
    rw [← Complex.normSq_eq_norm_sq, normSq_apply, hq_def]
    field_simp
    ring
  rw [hη]
  field_simp
  linear_combination hh

end SeibergWitten.TorsionSide.BallCut

end
