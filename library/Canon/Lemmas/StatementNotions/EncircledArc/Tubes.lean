/-
Tubes round a half circle and a dotted unknot round it.
-/
import Canon.Lemmas.StatementNotions.EncircledArc.Drawn
import Canon.Lemmas.StatementNotions.RelativeCobordism.Values
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Tubes round one arc and one dotted unknot

The tube round the half circle under the top face and the handle over it form a round solid torus.
In its coordinates there are simple tubes round the half circle and round the dotted unknot through
which it runs.

## Main definitions and results

* `StatementNotions.EncircledArc.torusPoint`: the coordinates in the round solid torus.
* `StatementNotions.EncircledArc.annulusPoint`: the coordinates outside the tube round the half
  circle.
* `StatementNotions.EncircledArc.areTubesOf`: the two tubes.
-/

open FiniteTypeFoundations Kirby Metric Real Set TangleB
open scoped ContDiff unitInterval

noncomputable section

namespace StatementNotions

namespace EncircledArc

/-- The point with the disk coordinate `w` over the point `c` of the core circle of the round solid
torus which consists of the tube round the half circle under the top face and of the handle over
it. -/
def torusPoint (c w : ℂ) : Space :=
  !₂[-((1 / 4 + w.im / 12) * c.re), -(w.re / 12), 1 - (1 / 4 + w.im / 12) * c.im]

theorem contDiff_torusPoint : ContDiff ℝ ∞ fun p : ℂ × ℂ => torusPoint p.1 p.2 := by
  have h1 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1.im := Complex.imCLM.contDiff.comp contDiff_fst
  have h3 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have h4 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k <;> simp only [torusPoint] <;> simp <;> fun_prop

/-- The coordinates in the round solid torus are determined by the point. -/
theorem torusPoint_injective {c c' w w' : ℂ} (hc : ‖c‖ = 1) (hc' : ‖c'‖ = 1) (hw : ‖w‖ ≤ 2)
    (hw' : ‖w'‖ ≤ 2) (h : torusPoint c w = torusPoint c' w') : c = c' ∧ w = w' := by
  have e0 := congrArg (fun q : Space => q 0) h
  have e1 := congrArg (fun q : Space => q 1) h
  have e2 := congrArg (fun q : Space => q 2) h
  simp only [torusPoint, PiLp.toLp_apply, Matrix.cons_val, neg_inj, sub_right_inj] at e0 e1 e2
  have hsq : ∀ {c : ℂ}, ‖c‖ = 1 → c.re ^ 2 + c.im ^ 2 = 1 := fun {c} h => by
    have := Complex.sq_norm c
    rw [h, Complex.normSq_apply] at this
    linarith
  have hR : ∀ {w : ℂ}, ‖w‖ ≤ 2 → 0 < 1 / 4 + w.im / 12 := fun {w} h => by
    linarith [(abs_le.1 ((Complex.abs_im_le_norm w).trans h)).1]
  have hRR : 1 / 4 + w.im / 12 = 1 / 4 + w'.im / 12 := by
    refine (pow_left_inj₀ (hR hw).le (hR hw').le two_ne_zero).1 ?_
    linear_combination (-(1 / 4 + w.im / 12) ^ 2) * hsq hc + (1 / 4 + w'.im / 12) ^ 2 * hsq hc' +
      ((1 / 4 + w.im / 12) * c.re + (1 / 4 + w'.im / 12) * c'.re) * e0 +
      ((1 / 4 + w.im / 12) * c.im + (1 / 4 + w'.im / 12) * c'.im) * e2
  rw [hRR] at e0 e2
  exact ⟨Complex.ext (mul_left_cancel₀ (hR hw').ne' e0) (mul_left_cancel₀ (hR hw').ne' e2),
    Complex.ext (by linarith) (by linarith)⟩

theorem circle_exp_re (x : ℝ) : (Circle.exp x : ℂ).re = cos x := by
  simp [Complex.exp_ofReal_mul_I_re]

theorem circle_exp_im (x : ℝ) : (Circle.exp x : ℂ).im = sin x := by
  simp [Complex.exp_ofReal_mul_I_im]

/-- Under the top face the round solid torus is the tube round the half circle. -/
theorem torusPoint_exp (t : ℝ) (w : ℂ) : torusPoint (Circle.exp (π * t)) w = topArcTube (t, w) := by
  refine PiLp.ext fun k => ?_
  fin_cases k <;> simp [torusPoint, topArcTube, halfTurn, arcTube, circle_exp_re, circle_exp_im,
    -Circle.coe_exp]
  ring

/-! ### The tube round the arc -/

/-- The width of the tube round the arc over the point `c` of the core circle: it is thinner under
the top face than at its ends. -/
def tubeWidth (c : ℂ) : ℝ :=
  exp (-(12 * max c.im 0))

theorem tubeWidth_pos (c : ℂ) : 0 < tubeWidth c :=
  exp_pos _

theorem tubeWidth_le_one (c : ℂ) : tubeWidth c ≤ 1 :=
  exp_le_one_iff.2 (by linarith [le_max_right c.im 0])

theorem tubeWidth_of_nonpos {c : ℂ} (h : c.im ≤ 0) : tubeWidth c = 1 := by
  simp [tubeWidth, max_eq_right h]

theorem continuous_tubeWidth : Continuous tubeWidth := by
  unfold tubeWidth
  fun_prop

/-- The tube round the half circle under the top face, made thinner. -/
def archTube (p : ℝ × ℂ) : Space :=
  topArcTube (p.1, exp (-(12 * sin (π * p.1))) • p.2)

theorem contDiff_archTube : ContDiff ℝ ∞ archTube :=
  contDiff_topArcTube.comp (by fun_prop)

theorem archTube_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (w : ℂ) :
    archTube (t, w) = torusPoint (Circle.exp (π * t)) (tubeWidth (Circle.exp (π * t)) • w) := by
  have h : 0 ≤ sin (π * t) := sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le ht.1)
    (mul_le_of_le_one_right pi_pos.le ht.2)
  rw [torusPoint_exp, archTube, tubeWidth, circle_exp_im, max_eq_left h]

theorem fderiv_archTube (t : ℝ) : ∃ c : ℝ, 0 < c ∧
    fderiv ℝ archTube (t, 0) (0, 1) = c • !₂[(0 : ℝ), -1, 0] := by
  set a := exp (-(12 * sin (π * t)))
  refine ⟨a * (1 / 12), by positivity, ?_⟩
  have h1 := (contDiff_archTube.differentiable (by simp) (t, 0)).lineDeriv_eq_fderiv (v := (0, 1))
  have h2 := (contDiff_topArcTube.differentiable (by simp) (t, 0)).lineDeriv_eq_fderiv
    (v := a • (0, 1))
  rw [map_smul, fderiv_topArcTube] at h2
  rw [← h1, mul_smul, ← h2]
  refine congrArg (fun f : ℝ → Space => deriv f 0) (funext fun x => ?_)
  simp [archTube, a, mul_comm]

/-! ### The tube round the dotted unknot -/

/-- The distance from the core of the round solid torus of the points with the coordinate `ζ` in the
annulus between the radii `1 / 2` and `1`, which cover what lies outside the tube round the arc. -/
def radius (ζ : ℂ) : ℝ :=
  tubeWidth (NormedSpace.normalize ζ) * (1 - ‖ζ‖) + 2 * ‖ζ‖ - 1

/-- The point of the round solid torus with the coordinate `ζ` in the annulus, in the direction
`β`. -/
def annulusPoint (ζ β : ℂ) : Space :=
  torusPoint (NormedSpace.normalize ζ) (radius ζ • β)

theorem radius_le (ζ : ℂ) (h : ‖ζ‖ ≤ 1) : radius ζ ≤ ‖ζ‖ := by
  have := mul_le_of_le_one_left (sub_nonneg.2 h) (tubeWidth_le_one (NormedSpace.normalize ζ))
  rw [radius]
  linarith

theorem radius_ge (ζ : ℂ) (h : ‖ζ‖ ≤ 1) : 2 * ‖ζ‖ - 1 ≤ radius ζ := by
  have := mul_nonneg (tubeWidth_pos (NormedSpace.normalize ζ)).le (sub_nonneg.2 h)
  rw [radius]
  linarith

theorem tubeWidth_le_radius {ζ : ℂ} (h : 1 / 2 ≤ ‖ζ‖) :
    tubeWidth (NormedSpace.normalize ζ) / 2 ≤ radius ζ := by
  have := mul_nonneg (by linarith [tubeWidth_le_one (NormedSpace.normalize ζ)] :
    0 ≤ 2 - tubeWidth (NormedSpace.normalize ζ)) (sub_nonneg.2 h)
  rw [radius]
  linarith

theorem radius_mem {ζ : ℂ} (h : ‖ζ‖ ∈ Icc (1 / 2 : ℝ) 1) : radius ζ ∈ Ioc (0 : ℝ) 1 :=
  ⟨(half_pos (tubeWidth_pos _)).trans_le (tubeWidth_le_radius h.1), (radius_le ζ h.2).trans h.2⟩

theorem norm_eq_of_radius_eq {ζ ζ' : ℂ} (h : NormedSpace.normalize ζ = NormedSpace.normalize ζ')
    (hr : radius ζ = radius ζ') : ‖ζ‖ = ‖ζ'‖ := by
  rw [radius, radius, h] at hr
  have := tubeWidth_le_one (NormedSpace.normalize ζ')
  have h2 : (2 - tubeWidth (NormedSpace.normalize ζ')) * (‖ζ‖ - ‖ζ'‖) = 0 := by
    linear_combination hr
  rcases mul_eq_zero.1 h2 with h | h <;> linarith

/-- The coordinates in the round solid torus, with the disk coordinate in polar form. -/
theorem torusPoint_smul_injective {c c' β β' : ℂ} {r r' : ℝ} (hc : ‖c‖ = 1) (hc' : ‖c'‖ = 1)
    (hβ : ‖β‖ = 1) (hβ' : ‖β'‖ = 1) (hr : r ∈ Ioc (0 : ℝ) 1) (hr' : r' ∈ Ioc (0 : ℝ) 1)
    (h : torusPoint c (r • β) = torusPoint c' (r' • β')) : c = c' ∧ r = r' ∧ β = β' := by
  have hn : ∀ {r : ℝ} {β : ℂ}, r ∈ Ioc (0 : ℝ) 1 → ‖β‖ = 1 → ‖r • β‖ = r := fun {r β} hr hβ => by
    rw [norm_smul, hβ, mul_one, norm_of_nonneg hr.1.le]
  obtain ⟨e1, e2⟩ := torusPoint_injective hc hc' ((hn hr hβ).trans_le (hr.2.trans one_le_two))
    ((hn hr' hβ').trans_le (hr'.2.trans one_le_two)) h
  have e3 : r = r' := by rw [← hn hr hβ, e2, hn hr' hβ']
  subst e3
  exact ⟨e1, rfl, smul_right_injective ℂ hr.1.ne' e2⟩

/-- The coordinates in the annulus are determined by the point. -/
theorem annulusPoint_injective {ζ ζ' β β' : ℂ} (hζ : ‖ζ‖ ∈ Icc (1 / 2 : ℝ) 1)
    (hζ' : ‖ζ'‖ ∈ Icc (1 / 2 : ℝ) 1) (hβ : ‖β‖ = 1) (hβ' : ‖β'‖ = 1)
    (h : annulusPoint ζ β = annulusPoint ζ' β') : ζ = ζ' ∧ β = β' := by
  have hn : ∀ {ζ : ℂ}, ‖ζ‖ ∈ Icc (1 / 2 : ℝ) 1 → ζ ≠ 0 := fun {ζ} h h0 => by
    rw [h0, norm_zero] at h
    linarith [h.1]
  obtain ⟨e1, e2, e3⟩ := torusPoint_smul_injective (NormedSpace.norm_normalize (hn hζ))
    (NormedSpace.norm_normalize (hn hζ')) hβ hβ' (radius_mem hζ) (radius_mem hζ') h
  refine ⟨?_, e3⟩
  rw [← NormedSpace.norm_smul_normalize ζ, ← NormedSpace.norm_smul_normalize ζ', e1,
    norm_eq_of_radius_eq e1 e2]

/-- The direction from the centre of the round solid torus in which the dotted unknot is. -/
def ringPlace : ℂ :=
  Circle.exp (π / 6)

theorem norm_ringPlace : ‖ringPlace‖ = 1 :=
  Circle.norm_coe _

theorem ringPlace_im : ringPlace.im = 1 / 2 := by
  rw [ringPlace, circle_exp_im, sin_pi_div_six]

/-- A smooth function that is one on the disk of radius two. -/
def cutoff : ContDiffBump (0 : ℂ) :=
  ⟨2, 3, two_pos, by norm_num⟩

/-- The disk around the point of the annulus where the dotted unknot is. -/
def ringDisk (w : ℂ) : ℂ :=
  (7 / 8 : ℝ) • ringPlace + (1 / 32 : ℝ) • (ringPlace * (cutoff w • w))

theorem norm_cutoff_smul_le (w : ℂ) : ‖cutoff w • w‖ ≤ 3 := by
  rw [norm_smul, norm_of_nonneg cutoff.nonneg]
  rcases le_total ‖w‖ 3 with h | h
  · exact (mul_le_of_le_one_left (norm_nonneg w) cutoff.le_one).trans h
  · rw [cutoff.zero_of_le_dist (by simpa [cutoff] using h), zero_mul]
    norm_num

theorem cutoff_smul {w : ℂ} (hw : ‖w‖ ≤ 2) : cutoff w • w = w := by
  rw [cutoff.one_of_mem_closedBall (by simpa [cutoff] using hw), one_smul]

theorem norm_cutoff_smul_le_two {w : ℂ} (hw : ‖w‖ ≤ 2) : ‖cutoff w • w‖ ≤ 2 := by
  rwa [cutoff_smul hw]

theorem ringDisk_im (w : ℂ) : 11 / 32 ≤ (ringDisk w).im := by
  have h1 : |(ringPlace * (cutoff w • w)).im| ≤ 3 :=
    (Complex.abs_im_le_norm _).trans (by
      rw [norm_mul, norm_ringPlace, one_mul]
      exact norm_cutoff_smul_le w)
  rw [ringDisk, Complex.add_im, Complex.smul_im, Complex.smul_im, ringPlace_im]
  simp only [smul_eq_mul]
  linarith [(abs_le.1 h1).1]

theorem contDiff_ringDisk : ContDiff ℝ ∞ ringDisk :=
  contDiff_const.add ((contDiff_const.mul (cutoff.contDiff.smul contDiff_id)).const_smul
    (1 / 32 : ℝ))

theorem ringDisk_ne_zero (w : ℂ) : ringDisk w ≠ 0 := fun h => by
  have := ringDisk_im w
  rw [h] at this
  norm_num at this

theorem normalize_ringDisk_im_pos (w : ℂ) : 0 < (NormedSpace.normalize (ringDisk w)).im := by
  have h := norm_pos_iff.2 (ringDisk_ne_zero w)
  have h' := ringDisk_im w
  rw [NormedSpace.normalize, Complex.smul_im, smul_eq_mul]
  exact mul_pos (inv_pos.2 h) (by linarith)

theorem norm_ringDisk_mem {w : ℂ} (hw : ‖w‖ ≤ 2) : ‖ringDisk w‖ ∈ Icc (13 / 16 : ℝ) (15 / 16) := by
  have h1 : ‖(7 / 8 : ℝ) • ringPlace‖ = 7 / 8 := by
    rw [norm_smul, norm_ringPlace]
    norm_num
  have h2 : ‖(1 / 32 : ℝ) • (ringPlace * (cutoff w • w))‖ ≤ 1 / 16 := by
    rw [norm_smul, norm_mul, norm_ringPlace, one_mul, norm_of_nonneg (by norm_num)]
    linarith [norm_cutoff_smul_le_two hw]
  have h3 := norm_add_le ((7 / 8 : ℝ) • ringPlace) ((1 / 32 : ℝ) • (ringPlace * (cutoff w • w)))
  have h4 := norm_sub_norm_le ((7 / 8 : ℝ) • ringPlace)
    (-((1 / 32 : ℝ) • (ringPlace * (cutoff w • w))))
  rw [norm_neg, sub_neg_eq_add] at h4
  rw [ringDisk]
  exact ⟨by linarith, by linarith⟩

/-- The tube round the dotted unknot is outside that round the arc. -/
theorem two_mul_tubeWidth_lt {w : ℂ} (hw : ‖w‖ ≤ 2) :
    2 * tubeWidth (NormedSpace.normalize (ringDisk w)) < radius (ringDisk w) := by
  have h := norm_ringDisk_mem hw
  have h0 := norm_pos_iff.2 (ringDisk_ne_zero w)
  have him : 11 / 30 ≤ (NormedSpace.normalize (ringDisk w)).im := by
    rw [NormedSpace.normalize, Complex.smul_im, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ h0]
    linarith [ringDisk_im w, h.2]
  have h1 : tubeWidth (NormedSpace.normalize (ringDisk w)) < 5 / 16 := by
    rw [tubeWidth, exp_neg, inv_lt_comm₀ (exp_pos _) (by norm_num)]
    have := add_one_le_exp (12 * max (NormedSpace.normalize (ringDisk w)).im 0)
    have := le_max_left (NormedSpace.normalize (ringDisk w)).im 0
    norm_num
    linarith
  linarith [radius_ge _ (h.2.trans (by norm_num)), h.1]

/-- The direction from the core to the point of the dotted unknot with the parameter `z`. -/
def turned (z : ℂ) : ℂ :=
  -Complex.I * (starRingEnd ℂ) z

theorem turned_re (z : ℂ) : (turned z).re = -z.im := by
  simp [turned]

theorem turned_im (z : ℂ) : (turned z).im = -z.re := by
  simp [turned]

theorem contDiff_turned : ContDiff ℝ ∞ turned :=
  contDiff_const.mul Complex.conjCLE.contDiff

theorem norm_turned (z : ℂ) : ‖turned z‖ = ‖z‖ := by
  rw [turned, norm_mul, norm_neg, Complex.norm_I, one_mul, RCLike.norm_conj]

theorem turned_injective : Function.Injective turned := fun _ _ h =>
  (starRingEnd ℂ).injective (mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) h)

/-- The direction at the time `s`, the unknot being run once in the time one. -/
def ringAngle (s : ℝ) : ℂ :=
  turned (Circle.exp (2 * π * s))

theorem norm_ringAngle (s : ℝ) : ‖ringAngle s‖ = 1 :=
  (norm_turned _).trans (Circle.norm_coe _)

theorem ringAngle_re (s : ℝ) : (ringAngle s).re = -sin (2 * π * s) := by
  rw [ringAngle, turned_re, circle_exp_im]

theorem ringAngle_im (s : ℝ) : (ringAngle s).im = -cos (2 * π * s) := by
  rw [ringAngle, turned_im, circle_exp_re]

/-- The tube round the dotted unknot. -/
def meridianTube (p : ℝ × ℂ) : Space :=
  annulusPoint (ringDisk p.2) (ringAngle p.1)

theorem contDiff_meridianTube : ContDiff ℝ ∞ meridianTube := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => ringDisk p.2 := contDiff_ringDisk.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℂ => ‖ringDisk p.2‖ := h1.norm ℝ fun p => ringDisk_ne_zero p.2
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℂ => NormedSpace.normalize (ringDisk p.2) :=
    (h2.inv fun p => (norm_pos_iff.2 (ringDisk_ne_zero p.2)).ne').smul h1
  have h4 : ContDiff ℝ ∞ fun p : ℝ × ℂ => tubeWidth (NormedSpace.normalize (ringDisk p.2)) := by
    simp_rw [tubeWidth, max_eq_left (normalize_ringDisk_im_pos _).le]
    exact ((contDiff_const.mul (Complex.imCLM.contDiff.comp h3)).neg).exp
  have h5 : ContDiff ℝ ∞ fun p : ℝ × ℂ => ringAngle p.1 := by
    simp only [ringAngle, Circle.coe_exp]
    exact contDiff_turned.comp ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul contDiff_fst)).mul contDiff_const).cexp
  exact contDiff_torusPoint.comp (h3.prodMk ((((h4.mul (contDiff_const.sub h2)).add
    (contDiff_const.mul h2)).sub contDiff_const).smul h5))

/-! ### The framed tangle of the arc and of the unknot without its dot -/

/-- The radius of the disk that the dotted unknot bounds. -/
def diskRadius : ℝ :=
  (3 / 4 + tubeWidth ringPlace / 8) / 12

theorem diskRadius_mem : diskRadius ∈ Ioo (0 : ℝ) (1 / 8) := by
  have h1 := tubeWidth_pos ringPlace
  have h2 := tubeWidth_le_one ringPlace
  constructor <;> rw [diskRadius] <;> linarith

/-- The half circle and the unknot round it, without the dot. -/
def undottedTangle : FramedTangleB (1 + 0) (0 + 1) :=
  (archTangle diskRadius_mem 1).eraseDots

theorem arc_undottedTangle (i : Fin (1 + 0)) (t : ℝ) :
    undottedTangle.arc i t = (1 - cos (π * t) / 4, 0, 2 - sin (π * t) / 4) := by
  change archCurve (smoothTransition 1) t = _
  simp [archCurve, archX, archZ]

theorem circle_undottedTangle (j : Fin (0 + 1)) (t : ℝ) : undottedTangle.circle j t =
    (1 - cos (π / 6) / 4 + diskRadius * cos (π / 6) * cos (2 * π * t), diskRadius * sin (2 * π * t),
      2 - 1 / 8 + diskRadius * cos (2 * π * t) / 2) := by
  rw [Subsingleton.elim (α := Fin 1) j 0]
  change rimCentre (smoothTransition 1) +
    rimLinear diskRadius (smoothTransition 1) (circleMap 0 1 (2 * π * t)) = _
  simp only [smoothTransition.one, rimCentre, archCurve, archX_sixth, archZ_sixth, rimLinear_apply,
    circleMap_re, circleMap_im, Prod.mk_add_mk]
  ring_nf

theorem circleFrame_undottedTangle (j : Fin (0 + 1)) (t : ℝ) : undottedTangle.circleFrame j t =
    (diskRadius * cos (π / 6) * cos (2 * π * t), diskRadius * sin (2 * π * t),
      diskRadius * cos (2 * π * t) / 2) := by
  rw [Subsingleton.elim (α := Fin 1) j 0]
  change fderiv ℝ (fun w => rimCentre (smoothTransition 1) +
    rimLinear diskRadius (smoothTransition 1) w) (circleMap 0 1 (2 * π * t))
      (circleMap 0 1 (2 * π * t)) = _
  rw [fderiv_const_add, ContinuousLinearMap.fderiv]
  simp only [smoothTransition.one, rimLinear_apply, circleMap_re, circleMap_im]
  ring_nf

theorem isTubeAlong_archTube (i : Fin (1 + 0)) :
    IsTubeAlong (fun t => boxToCube undottedTangle.toTangleB (undottedTangle.arc i t))
      (fun t => boxToCubeLinear undottedTangle.toTangleB (undottedTangle.arcFrame i t)) (Icc 0 1)
      archTube := by
  refine ⟨contDiff_archTube, fun t _ => ⟨?_, ?_⟩⟩
  · have hw : undottedTangle.width = 2 := rfl
    have hh : undottedTangle.height = 2 := rfl
    beta_reduce
    rw [archTube, smul_zero, ← torusPoint_exp, arc_undottedTangle]
    refine PiLp.ext fun k => ?_
    fin_cases k <;> simp [torusPoint, boxToCube, hw, hh, circle_exp_re, circle_exp_im,
      -Circle.coe_exp] <;> ring
  · obtain ⟨c, hc, h⟩ := fderiv_archTube t
    refine ⟨c, 0, hc, ?_⟩
    rw [h, zero_smul, add_zero]
    refine congrArg _ (PiLp.ext fun k => ?_)
    have hf : undottedTangle.arcFrame i t = (0, -1, 0) := rfl
    fin_cases k <;> simp [boxToCubeLinear, hf]

theorem meridianTube_real (s : ℝ) {x : ℝ} (hx : |x| ≤ 2) : meridianTube (s, x) =
    torusPoint ringPlace
      ((12 * diskRadius + x * ((2 - tubeWidth ringPlace) / 32)) • ringAngle s) := by
  have h : ringDisk x = (7 / 8 + x / 32) • ringPlace := by
    rw [ringDisk, cutoff_smul (by simpa using hx), add_smul, mul_comm ringPlace,
      ← Complex.real_smul, smul_smul]
    ring_nf
  have hp : 0 < 7 / 8 + x / 32 := by linarith [(abs_le.1 hx).1]
  have hn : NormedSpace.normalize (ringDisk x) = ringPlace := by
    rw [h, NormedSpace.normalize_smul_of_pos hp,
      NormedSpace.normalize_eq_self_of_norm_eq_one norm_ringPlace]
  rw [meridianTube, annulusPoint, radius, hn, h, norm_smul, norm_ringPlace, mul_one,
    norm_of_nonneg hp.le, diskRadius]
  congr 2
  ring

theorem isTubeAlong_meridianTube (j : Fin (0 + 1)) :
    IsTubeAlong (fun t => boxToCube undottedTangle.toTangleB (undottedTangle.circle j t))
      (fun t => boxToCubeLinear undottedTangle.toTangleB (undottedTangle.circleFrame j t)) univ
      meridianTube := by
  have hw : undottedTangle.width = 2 := rfl
  have hh : undottedTangle.height = 2 := rfl
  have hr := diskRadius_mem.1
  have hσ := tubeWidth_le_one ringPlace
  have hre : ringPlace.re = cos (π / 6) := circle_exp_re _
  refine ⟨contDiff_meridianTube, fun t _ => ⟨?_, (2 - tubeWidth ringPlace) / (384 * diskRadius), 0,
    div_pos (by linarith) (by positivity), ?_⟩⟩
  · have h := meridianTube_real t (x := 0) (by simp)
    rw [Complex.ofReal_zero] at h
    beta_reduce
    rw [h, circle_undottedTangle]
    refine PiLp.ext fun k => ?_
    fin_cases k <;> simp [torusPoint, boxToCube, hw, hh, ringAngle_re, ringAngle_im, ringPlace_im,
      hre] <;> ring
  · beta_reduce
    rw [← (contDiff_meridianTube.differentiable (by simp) _).lineDeriv_eq_fderiv, lineDeriv,
      zero_smul, add_zero, circleFrame_undottedTangle]
    set d := ((2 - tubeWidth ringPlace) / (384 * diskRadius)) • boxToCubeLinear
      undottedTangle.toTangleB (diskRadius * cos (π / 6) * cos (2 * π * t),
        diskRadius * sin (2 * π * t), diskRadius * cos (2 * π * t) / 2)
    have e : (fun x : ℝ => meridianTube ((t, 0) + x • (0, (1 : ℂ)))) =ᶠ[nhds 0]
        fun x => meridianTube (t, 0) + x • d := by
      filter_upwards [closedBall_mem_nhds (0 : ℝ) two_pos] with x hx
      have h0 := meridianTube_real t (x := 0) (by simp)
      have hx := meridianTube_real t (x := x) (by simpa using hx)
      rw [Complex.ofReal_zero] at h0
      rw [h0, show (t, (0 : ℂ)) + x • (0, (1 : ℂ)) = (t, (x : ℂ)) by simp, hx]
      refine PiLp.ext fun k => ?_
      fin_cases k <;> simp [torusPoint, boxToCubeLinear, d, hw, hh, ringAngle_re, ringAngle_im,
        ringPlace_im, hre] <;> field_simp <;> ring
    rw [e.deriv_eq]
    exact ((hasDerivAt_id' (0 : ℝ)).smul_const d |>.const_add _).deriv.trans (one_smul ℝ d)

theorem torusPoint_mem_openCube {c w : ℂ} (hc : ‖c‖ = 1) (hi : 0 < c.im) (hw : ‖w‖ ≤ 2) :
    torusPoint c w ∈ openCube := by
  have h1 := abs_le.1 ((Complex.abs_re_le_norm c).trans hc.le)
  have h2 := (Complex.im_le_norm c).trans hc.le
  have h3 := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  have h4 := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
  refine ⟨abs_lt.2 ?_, abs_lt.2 ?_, abs_lt.2 ?_⟩ <;> simp only [torusPoint, PiLp.toLp_apply,
    Matrix.cons_val] <;> constructor <;> nlinarith

theorem norm_tubeWidth_smul_le (c : ℂ) {w : ℂ} (hw : ‖w‖ ≤ 2) : ‖tubeWidth c • w‖ ≤ 2 := by
  rw [norm_smul, norm_of_nonneg (tubeWidth_pos _).le]
  exact (mul_le_of_le_one_left (norm_nonneg w) (tubeWidth_le_one _)).trans hw

theorem archTube_mem_openCube {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    archTube (t, w) ∈ openCube := by
  rw [archTube_eq (Ioo_subset_Icc_self ht)]
  refine torusPoint_mem_openCube (Circle.norm_coe _) ?_ (norm_tubeWidth_smul_le _ hw)
  rw [circle_exp_im]
  exact sin_pos_of_pos_of_lt_pi (mul_pos pi_pos ht.1) (mul_lt_of_lt_one_right pi_pos ht.2)

theorem archTube_injOn : InjOn archTube {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ ‖p.2‖ ≤ 2} := by
  rintro ⟨t, w⟩ ⟨ht, hw⟩ ⟨t', w'⟩ ⟨ht', hw'⟩ h
  rw [archTube_eq ht, archTube_eq ht'] at h
  obtain ⟨e1, e2⟩ := torusPoint_injective (Circle.norm_coe _) (Circle.norm_coe _)
    (norm_tubeWidth_smul_le _ hw) (norm_tubeWidth_smul_le _ hw') h
  rw [e1] at e2
  refine Prod.ext ?_ (smul_right_injective ℂ (tubeWidth_pos _).ne' e2)
  have e3 := congrArg Complex.re e1
  rw [circle_exp_re, circle_exp_re] at e3
  exact mul_left_cancel₀ pi_ne_zero (injOn_cos (pi_mul_mem ht) (pi_mul_mem ht') e3)

theorem radius_ringDisk_pos {w : ℂ} (hw : ‖w‖ ≤ 2) : 0 < radius (ringDisk w) :=
  (mul_pos two_pos (tubeWidth_pos _)).trans (two_mul_tubeWidth_lt hw)

theorem norm_ringDisk_mem' {w : ℂ} (hw : ‖w‖ ≤ 2) : ‖ringDisk w‖ ∈ Icc (1 / 2 : ℝ) 1 :=
  Icc_subset_Icc (by norm_num) (by norm_num) (norm_ringDisk_mem hw)

theorem norm_radius_smul {w : ℂ} (hw : ‖w‖ ≤ 2) (s : ℝ) :
    ‖radius (ringDisk w) • ringAngle s‖ = radius (ringDisk w) := by
  rw [norm_smul, norm_ringAngle, mul_one, norm_of_nonneg (radius_ringDisk_pos hw).le]

theorem radius_ringDisk_le {w : ℂ} (hw : ‖w‖ ≤ 2) : radius (ringDisk w) ≤ 1 :=
  (radius_le _ (norm_ringDisk_mem' hw).2).trans (norm_ringDisk_mem' hw).2

theorem ringAngle_add_one (s : ℝ) : ringAngle (s + 1) = ringAngle s :=
  congrArg (fun c : Circle => turned c) (Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩)

theorem ringAngle_injOn : InjOn ringAngle (Ico 0 1) := fun s hs s' hs' h => by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.coe_injective (turned_injective h))
  have h1 : s - s' = m := mul_left_cancel₀ two_pi_pos.ne' (by linear_combination hm)
  have h2 : m = 0 := by
    have h3 : (m : ℝ) < 1 := by linarith [hs.2, hs'.1]
    have h4 : (-1 : ℝ) < m := by linarith [hs.1, hs'.2]
    have h3' : m < 1 := by exact_mod_cast h3
    have h4' : -1 < m := by exact_mod_cast h4
    omega
  rw [h2, Int.cast_zero] at h1
  linarith

theorem ringDisk_injOn : InjOn ringDisk {w | ‖w‖ ≤ 2} := fun w hw w' hw' h => by
  rw [ringDisk, ringDisk, cutoff_smul hw, cutoff_smul hw'] at h
  exact mul_left_cancel₀ (norm_ne_zero_iff.1 (norm_ringPlace.trans_ne one_ne_zero))
    (smul_right_injective ℂ (by norm_num : (1 / 32 : ℝ) ≠ 0) (add_left_cancel h))

theorem meridianTube_injOn : InjOn meridianTube {p | p.1 ∈ Ico (0 : ℝ) 1 ∧ ‖p.2‖ ≤ 2} := by
  rintro ⟨s, w⟩ ⟨hs, hw⟩ ⟨s', w'⟩ ⟨hs', hw'⟩ h
  obtain ⟨e1, e2⟩ := annulusPoint_injective (norm_ringDisk_mem' hw) (norm_ringDisk_mem' hw')
    (norm_ringAngle s) (norm_ringAngle s') h
  exact Prod.ext (ringAngle_injOn hs hs' e2) (ringDisk_injOn hw hw' e1)

/-- The two tubes. -/
theorem areTubesOf :
    AreTubesOf (g := 1) (f := 0) undottedTangle (fun _ => archTube) fun _ => meridianTube := by
  have ha : ∀ a : ArcIndex 1 0, a = .inl 0
    | .inl a => congrArg _ (Subsingleton.elim _ _)
    | .inr a => a.elim0
  refine ⟨fun a => isTubeAlong_archTube _, isTubeAlong_meridianTube, fun a w hw => ⟨?_, ?_⟩,
    fun a t ht w hw => archTube_mem_openCube ht hw, fun j t w hw => ⟨torusPoint_mem_openCube
      (NormedSpace.norm_normalize (ringDisk_ne_zero w)) (normalize_ringDisk_im_pos w) ?_, ?_⟩,
    ?_, ?_, fun a j t w t' w' ht hw hw' h => ?_⟩
  · obtain rfl := ha a
    have h := topArcTube_eq (0, ⟨w, mem_closedBall_zero_iff.2 hw⟩)
    rw [bottomArc_zero, cubeTurn_endPoint] at h
    refine Eq.trans ?_ h
    simp [archTube]
  · obtain rfl := ha a
    have h := topArcTube_eq (1, ⟨w, mem_closedBall_zero_iff.2 hw⟩)
    rw [bottomArc_one, cubeTurn_endPoint] at h
    refine Eq.trans ?_ h
    simp [archTube]
  · rw [norm_radius_smul hw]
    exact (radius_ringDisk_le hw).trans one_le_two
  · exact congrArg (annulusPoint (ringDisk w)) (ringAngle_add_one t)
  · rintro ⟨a, p⟩ hp ⟨a', p'⟩ hp' e
    exact Prod.ext ((ha a).trans (ha a').symm) (archTube_injOn hp hp' e)
  · rintro ⟨j, p⟩ hp ⟨j', p'⟩ hp' e
    exact Prod.ext (Subsingleton.elim (α := Fin 1) _ _) (meridianTube_injOn hp hp' e)
  · obtain ⟨e1, e2⟩ := torusPoint_injective (Circle.norm_coe _)
      (NormedSpace.norm_normalize (ringDisk_ne_zero w')) (norm_tubeWidth_smul_le _ hw)
      ((norm_radius_smul hw' t').trans_le ((radius_ringDisk_le hw').trans one_le_two))
      ((archTube_eq ht w).symm.trans h)
    have e3 := congrArg norm e2
    rw [norm_radius_smul hw', norm_smul, norm_of_nonneg (tubeWidth_pos _).le, e1] at e3
    have h1 := two_mul_tubeWidth_lt hw'
    have h2 := mul_le_mul_of_nonneg_left hw
      (tubeWidth_pos (NormedSpace.normalize (ringDisk w'))).le
    linarith

end EncircledArc

end StatementNotions

end
