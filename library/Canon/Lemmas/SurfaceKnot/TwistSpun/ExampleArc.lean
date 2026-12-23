/-
An arc for twist spinning whose closure is the left trefoil.
-/
import Canon.SurfaceKnot.TwistSpin
import Canon.Lemmas.Knot.LinearIsotopy
import Canon.Lemmas.Knot.TrefoilRecognition
import Canon.Lemmas.SurfaceKnot.RectangleKnot
import Canon.Lemmas.SurfaceKnot.TwistSpun.BallArc
import Canon.Lemmas.SurfaceKnot.TwistSpun.PlaneCrossings

/-!
# A trefoil arc for twist spinning

The rounded rectangle with the middle of its top side replaced by the long trefoil in the ball
about `(0, 0, 2)`.  The rectangle is its closure; seen along the `y`-axis it shows the three
negative crossings of the left trefoil.

## Main definitions

* `SurfaceKnot.TwistSpun.exampleArc`: the arc.

## Main results

* `SurfaceKnot.TwistSpun.exampleArc_isotopicB`: its closure is a left trefoil.
-/

noncomputable section

open Real Set Filter
open scoped Manifold ContDiff Topology
open SurfaceKnot.RoundedRectangle
open Diagram (vertProj planeDet)

namespace SurfaceKnot.TwistSpun

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The parameters of the knotted part. -/
def InWindow (t : ℝ) : Prop := 0 < sin t ∧ |cos t| < 1 / 2

/-- The knotted part, over a neighbourhood of the middle of the top side. -/
def topArc (t : ℝ) : E := ballArc 1 (-(2 * cos t))

open Classical in
/-- The rectangle with the trefoil in the middle of its top side. -/
def exampleCurve (t : ℝ) : E :=
  if InWindow t then topArc t else rectangle 0 0 (cos t) (sin t)

/-- The flat rectangle has no second coordinate. -/
theorem rectangle_zero_apply_one (p q : ℝ) : rectangle 0 0 p q 1 = 0 := by simp [rectangle]

/-- The middle of the top side is on the axis. -/
theorem rectangle_zero_top {t : ℝ} (hs : 0 ≤ sin t) (hc : cos t ^ 2 ≤ 2 / 5) :
    rectangle 0 0 (cos t) (sin t) = !₂[-(2 * cos t), 0, 2] := by
  rw [rectangle, xProfile_of_sq_le (by linarith),
    mul_zWeight_of_le hs (by linarith [sin_sq_add_cos_sq t])]
  simp

/-- Near the middle of the top side the curve is the knotted part. -/
theorem exampleCurve_eq_topArc {t : ℝ} (hs : 0 < sin t) (hc : |cos t| < 11 / 20) :
    exampleCurve t = topArc t := by
  rw [exampleCurve]
  split_ifs with h
  · rfl
  · have h2 : 1 / 2 ≤ |cos t| := le_of_not_gt fun hlt => h ⟨hs, hlt⟩
    rw [rectangle_zero_top hs.le (by nlinarith [sq_abs (cos t), abs_nonneg (cos t)]), topArc,
      ballArc_one, trefoilArc_eq_axis (by rw [abs_neg, abs_mul, abs_two]; linarith)]
    ext i
    fin_cases i <;> simp [twistCentre]

/-- Away from the middle of the top side the curve is the rectangle. -/
theorem exampleCurve_eq_rectangle {t : ℝ} (h : sin t < 0 ∨ 27 / 128 < |cos t|) :
    exampleCurve t = rectangle 0 0 (cos t) (sin t) := by
  rw [exampleCurve]
  split_ifs with hw
  · have h' : 27 / 128 < |cos t| := h.resolve_left hw.1.le.not_gt
    rw [rectangle_zero_top hw.1.le (by nlinarith [sq_abs (cos t), abs_nonneg (cos t), hw.2]),
      topArc, ballArc_one, trefoilArc_eq_axis (by rw [abs_neg, abs_mul, abs_two]; linarith)]
    ext i
    fin_cases i <;> simp [twistCentre]
  · rfl

/-- Near every parameter the curve is one of the two parts. -/
theorem exampleCurve_eventually (t : ℝ) :
    (0 < sin t ∧ |cos t| < 11 / 20 ∧ exampleCurve =ᶠ[𝓝 t] topArc) ∨
      exampleCurve =ᶠ[𝓝 t] rectangleCurve 0 0 := by
  by_cases h : sin t < 0 ∨ 27 / 128 < |cos t|
  · refine Or.inr ?_
    rcases h with h | h
    · filter_upwards [continuous_sin.continuousAt.eventually_lt continuousAt_const h] with s hs
      exact exampleCurve_eq_rectangle (Or.inl hs)
    · filter_upwards [(continuous_cos.abs).continuousAt.eventually_const_lt h] with s hs
      exact exampleCurve_eq_rectangle (Or.inr hs)
  · rw [not_or, not_lt, not_lt] at h
    have hs : 0 < sin t := h.1.lt_of_ne fun e => by
      nlinarith [sin_sq_add_cos_sq t, sq_abs (cos t), abs_nonneg (cos t), h.2]
    have hc : |cos t| < 11 / 20 := by linarith [h.2]
    refine Or.inl ⟨hs, hc, ?_⟩
    filter_upwards [continuous_sin.continuousAt.eventually_const_lt hs,
      (continuous_cos.abs).continuousAt.eventually_lt continuousAt_const hc] with s h1 h2
    exact exampleCurve_eq_topArc h1 h2

/-- The knotted part is smooth. -/
theorem contDiff_topArc : ContDiff ℝ ∞ topArc := by
  have e : topArc = fun t => twistCentre + trefoilArc (-(2 * cos t)) :=
    funext fun t => ballArc_one _
  rw [e]
  exact contDiff_const.add (contDiff_trefoilArc.comp (contDiff_const.mul contDiff_cos).neg)

/-- The velocity of the knotted part. -/
theorem hasDerivAt_topArc (t : ℝ) :
    HasDerivAt topArc ((2 * sin t) • deriv trefoilArc (-(2 * cos t))) t := by
  rw [show topArc = fun t => twistCentre + trefoilArc (-(2 * cos t)) from
    funext fun t => ballArc_one _]
  refine HasDerivAt.const_add _
    (((contDiff_trefoilArc.differentiable (by simp) _).hasDerivAt).scomp t ?_)
  exact (((hasDerivAt_cos t).const_mul 2).neg).congr_deriv (by ring)

/-- The curve is smooth. -/
theorem contDiff_exampleCurve : ContDiff ℝ ∞ exampleCurve :=
  contDiff_iff_contDiffAt.2 fun t => by
    rcases exampleCurve_eventually t with ⟨-, -, h⟩ | h
    · exact contDiff_topArc.contDiffAt.congr_of_eventuallyEq h
    · exact (contDiff_rectangleCurve 0 0).contDiffAt.congr_of_eventuallyEq h

/-- The curve is regular. -/
theorem deriv_exampleCurve_ne_zero (t : ℝ) : deriv exampleCurve t ≠ 0 := by
  rcases exampleCurve_eventually t with ⟨hs, -, h⟩ | h
  · rw [h.deriv_eq, (hasDerivAt_topArc t).deriv]
    exact smul_ne_zero (by linarith) (deriv_trefoilArc_ne_zero _)
  · rw [h.deriv_eq]
    exact deriv_rectangleCurve_ne_zero 0 0 t

/-- The curve is in the ball exactly on the knotted part. -/
theorem exampleCurve_mem_ball_iff (t : ℝ) :
    exampleCurve t ∈ Metric.ball twistCentre 1 ↔ InWindow t := by
  rw [exampleCurve]
  split_ifs with h
  · refine iff_of_true (ballArc_mem_ball (one_pow 2) ?_) h
    rw [abs_neg, abs_mul, abs_two]
    linarith [h.2]
  · refine iff_of_false (fun hb => ?_) h
    rw [mem_ball_iff_norm] at hb
    have h0 := (PiLp.norm_apply_le (rectangle 0 0 (cos t) (sin t) - twistCentre) 0).trans_lt hb
    have h2 := (PiLp.norm_apply_le (rectangle 0 0 (cos t) (sin t) - twistCentre) 2).trans_lt hb
    simp [rectangle, twistCentre] at h0 h2
    rcases le_or_gt (sin t) 0 with hs | hs
    · have := mul_nonpos_of_nonpos_of_nonneg hs (zWeight_pos (sin t ^ 2)).le
      linarith [(abs_lt.1 h2).1]
    · have hc : 1 / 2 ≤ |cos t| := le_of_not_gt fun hlt => h ⟨hs, hlt⟩
      rcases le_abs.1 hc with hc | hc
      · linarith [one_le_xProfile hc, (abs_lt.1 h0).2]
      · have := one_le_xProfile hc
        rw [xProfile_neg] at this
        linarith [(abs_lt.1 h0).1]

/-- Two parameters with one point of the curve differ by a multiple of `2π`. -/
theorem exampleCurve_cos_sin {s t : ℝ} (h : exampleCurve s = exampleCurve t) :
    cos s = cos t ∧ sin s = sin t := by
  by_cases hw : InWindow s
  · have hw' : InWindow t :=
      (exampleCurve_mem_ball_iff t).1 (h ▸ (exampleCurve_mem_ball_iff s).2 hw)
    rw [exampleCurve, if_pos hw, exampleCurve, if_pos hw', topArc, topArc, ballArc_one,
      ballArc_one, add_right_inj] at h
    have hc : cos s = cos t := by linarith [injective_trefoilArc h]
    refine ⟨hc, (pow_left_inj₀ hw.1.le hw'.1.le two_ne_zero).1 ?_⟩
    rw [sin_sq, sin_sq, hc]
  · have hw' : ¬ InWindow t := fun hw' =>
      hw ((exampleCurve_mem_ball_iff s).1 (h ▸ (exampleCurve_mem_ball_iff t).2 hw'))
    rw [exampleCurve, if_neg hw, exampleCurve, if_neg hw'] at h
    exact rectangle_injective (cos_sq_add_sin_sq s) (cos_sq_add_sin_sq t) h

/-- Parameters with one cosine and one sine differ by a multiple of `2π`. -/
theorem exists_int_of_cos_sin {s t : ℝ} (hc : cos s = cos t) (hs : sin s = sin t) :
    ∃ k : ℤ, s - t = k * (2 * π) := by
  have hone : cos (s - t) = 1 := by rw [cos_sub, hc, hs]; nlinarith [sin_sq_add_cos_sq t]
  obtain ⟨k, hk⟩ := (cos_eq_one_iff _).1 hone
  exact ⟨k, hk.symm⟩

/-- The knot along the curve. -/
def exampleKnot : Knot.Link 𝓘(ℝ, E) E 1 :=
  Knot.Link.ofContDiff (fun _ => exampleCurve) (fun _ => contDiff_exampleCurve)
    (fun _ t => by simp [exampleCurve, InWindow, topArc])
    (fun _ => deriv_exampleCurve_ne_zero)
    (fun i j s t h => ⟨Subsingleton.elim i j,
      exists_int_of_cos_sin (exampleCurve_cos_sin h).1 (exampleCurve_cos_sin h).2⟩)

/-- The knot is the curve. -/
theorem exampleKnot_apply (t : ℝ) : exampleKnot 0 t = exampleCurve t := rfl

/-- In `[0, π]` the knotted part is the middle third. -/
theorem inWindow_iff {t : ℝ} (ht : t ∈ Icc 0 π) :
    InWindow t ↔ t ∈ Ioo (π / 3) (2 * π / 3) := by
  rw [mem_window_iff ht, InWindow, and_iff_right_iff_imp]
  intro h
  refine (sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2).lt_of_ne fun e => ?_
  nlinarith [sin_sq_add_cos_sq t, sq_abs (cos t), abs_nonneg (cos t)]

/-- The curve agrees with the rectangle near a parameter where the cosine is not small. -/
theorem eventually_rectangleKnot {e : ℝ} (he : 27 / 128 < |cos e|) :
    ∀ᶠ t in 𝓝 e, exampleKnot 0 t = rectangleKnot 0 0 0 t := by
  filter_upwards [continuous_cos.abs.continuousAt.eventually_const_lt he] with t ht
  exact exampleCurve_eq_rectangle (Or.inr ht)

/-- The rectangle with the trefoil as an arc for twist spinning. -/
def exampleArc : TwistSpinArc where
  knot := exampleKnot
  arc_pos t ht := by
    by_cases hw : InWindow t
    · have h := (exampleCurve_mem_ball_iff t).2 hw
      rw [mem_ball_iff_norm] at h
      have h2 := (PiLp.norm_apply_le (exampleCurve t - twistCentre) 2).trans_lt h
      simp [twistCentre] at h2
      rw [exampleKnot_apply]
      linarith [(abs_lt.1 h2).1]
    · rw [exampleKnot_apply, exampleCurve, if_neg hw]
      exact rectangle_pos 0 le_rfl t ht
  closing_neg t ht := by
    have hs : ¬ InWindow t := fun h => by
      have : sin t ≤ 0 := by
        rw [← sin_sub_two_pi]
        exact sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [ht.2]) (by linarith [ht.1])
      linarith [h.1]
    rw [exampleKnot_apply, exampleCurve, if_neg hs]
    exact rectangle_neg 0 le_rfl t ht
  vertical e he := by
    have h := eventually_rectangleKnot (e := e) (by rcases he with rfl | rfl <;> norm_num)
    filter_upwards [h, rectangle_vertical 0 0 e he] with t ht ht'
    rw [ht, h.self_of_nhds, ht']
  mem_ball t ht := (exampleCurve_mem_ball_iff t).2
    ((inWindow_iff ⟨by linarith [ht.1, pi_pos], by linarith [ht.2, pi_pos]⟩).2 ht)
  not_mem_ball t ht h := ht.2 ((inWindow_iff ht.1).1 ((exampleCurve_mem_ball_iff t).1 h))
  planar t ht := by
    have hw : ¬ InWindow t := fun hw => by
      rcases le_or_gt t π with h | h
      · exact ht.2 ((inWindow_iff ⟨ht.1.1, h⟩).1 hw)
      · have : sin t ≤ 0 := by
          rw [← sin_sub_two_pi]
          exact sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [ht.1.2]) (by linarith)
        linarith [hw.1]
    rw [exampleKnot_apply, exampleCurve, if_neg hw]
    exact rectangle_zero_apply_one _ _
  pole_neg := by
    rw [(eventually_rectangleKnot (e := π / 3) (by rw [cos_pi_div_three]; norm_num)).self_of_nhds]
    exact rectangle_pole_neg 0 0
  pole_pos := by
    rw [(eventually_rectangleKnot (e := 2 * π / 3)
      (by rw [cos_two_pi_div_three_eq]; norm_num)).self_of_nhds]
    exact rectangle_pole_pos 0 0
  axial e he := by
    filter_upwards [eventually_rectangleKnot (e := e) (by
      rcases he with rfl | rfl
      · rw [cos_pi_div_three]; norm_num
      · rw [cos_two_pi_div_three_eq]; norm_num), rectangle_axial 0 0 e he] with t ht ht'
    rw [ht]
    exact ht'

/-- Over the closed middle third the arc runs over the trefoil in the ball. -/
theorem exampleArc_image_window :
    exampleArc.knot 0 '' Icc (π / 3) (2 * π / 3) = ballArc 1 '' Icc (-1) 1 := by
  have hv : (fun t => -(2 * cos t)) '' Icc (π / 3) (2 * π / 3) = Icc (-1) 1 := by
    have hc : Continuous fun t : ℝ => -(2 * cos t) := by fun_prop
    have h1 := cos_pi_div_three
    have h2 := cos_two_pi_div_three_eq
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      have ha := cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [ht.2, pi_pos]) ht.1
      have hb := cos_le_cos_of_nonneg_of_le_pi (by linarith [ht.1, pi_pos])
        (by linarith [pi_pos] : 2 * π / 3 ≤ π) ht.2
      constructor <;> linarith
    · have := intermediate_value_Icc (show π / 3 ≤ 2 * π / 3 by linarith [pi_pos]) hc.continuousOn
      simp only [h1, h2] at this
      norm_num at this
      exact this
  rw [← hv, image_image]
  refine image_congr fun t ht => exampleCurve_eq_topArc ?_ ?_
  · exact sin_pos_of_pos_of_lt_pi (by linarith [ht.1, pi_pos]) (by linarith [ht.2, pi_pos])
  · have ha := cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [ht.2, pi_pos]) ht.1
    have hb := cos_le_cos_of_nonneg_of_le_pi (by linarith [ht.1, pi_pos])
      (by linarith [pi_pos] : 2 * π / 3 ≤ π) ht.2
    rw [cos_pi_div_three] at ha
    rw [cos_two_pi_div_three_eq] at hb
    rw [abs_lt]
    constructor <;> linarith

/-! ### The type of the knot -/

/-- The parameter of the curve at the `m`-th crossing. -/
def crossingTime (m : ℕ) : ℝ := arccos (-(9 / 128) * crossingParam m)

/-- The crossing times are on the knotted part, at the crossing parameters. -/
theorem crossingTime_spec {m : ℕ} (hm : m < 6) :
    cos (crossingTime m) = -(9 / 128) * crossingParam m ∧ 0 < sin (crossingTime m) ∧
      |cos (crossingTime m)| < 11 / 20 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 (abs_crossingParam_lt hm)
  have hc : cos (crossingTime m) = -(9 / 128) * crossingParam m :=
    cos_arccos (by linarith) (by linarith)
  refine ⟨hc, ?_, by rw [hc, abs_lt]; constructor <;> linarith⟩
  rw [crossingTime, sin_arccos]
  exact sqrt_pos.2 (by nlinarith)

/-- The coordinates of the knot turned a right angle, on the knotted part. -/
theorem rotate_topArc (t : ℝ) :
    Knot.rotX (-(π / 2)) (topArc t) = !₂[trefoilX (-(128 / 9) * cos t) / 64,
      2 + trefoilY (-(128 / 9) * cos t) / 1024, -(trefoilZ (-(128 / 9) * cos t) / 1024)] := by
  rw [topArc, ballArc_one, show -(128 / 9) * cos t = 64 * -(2 * cos t) / 9 by ring]
  ext i
  fin_cases i <;> simp [Knot.rotX_apply, twistCentre, trefoilArc]

/-- The plane projection of the turned knotted part moves with the velocity of the plane
trefoil. -/
theorem hasDerivAt_vertProj_topArc (t : ℝ) :
    HasDerivAt (fun s => vertProj (Knot.rotX (-(π / 2)) (topArc s)))
      !₂[128 / 9 * sin t * deriv trefoilX (-(128 / 9) * cos t) / 64,
        128 / 9 * sin t * deriv trefoilY (-(128 / 9) * cos t) / 1024] t := by
  have e : (fun s => vertProj (Knot.rotX (-(π / 2)) (topArc s))) = fun s =>
      (!₂[trefoilX (-(128 / 9) * cos s) / 64,
        2 + trefoilY (-(128 / 9) * cos s) / 1024] : EuclideanSpace ℝ (Fin 2)) := by
    funext s
    rw [rotate_topArc]
    ext i
    fin_cases i <;> simp [vertProj]
  rw [e]
  have hτ : HasDerivAt (fun s => -(128 / 9) * cos s) (128 / 9 * sin t) t :=
    ((hasDerivAt_cos t).const_mul _).congr_deriv (by ring)
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact (((contDiff_trefoilX.differentiable (by simp) _).hasDerivAt.comp t hτ).div_const
      64).congr_deriv (by simp; ring)
  · exact ((((contDiff_trefoilY.differentiable (by simp) _).hasDerivAt.comp t hτ).div_const
      1024).const_add 2).congr_deriv (by simp; ring)

/-- **The closure of the example arc is a left trefoil.** -/
theorem exampleArc_isotopicB : exampleArc.knot.IsotopicB Knot.leftTrefoil := by
  have hrot : exampleKnot.IsotopicB (exampleKnot.mapEquiv (Knot.rotX (-(π / 2)))) :=
    Knot.Link.isotopic_mapEquiv_rotX _ _
  refine hrot.trans ?_
  set L := exampleKnot.mapEquiv (Knot.rotX (-(π / 2)))
  set r : E → E := ⇑(Knot.rotX (-(π / 2))) with hr
  have hL : ∀ t, L 0 t = r (exampleCurve t) := fun t => rfl
  have hr_apply : ∀ p : E, r p = !₂[p 0, p 2, -p 1] := fun p => by
    ext i
    fin_cases i <;> simp [hr, Knot.rotX_apply]
  have hout : ∀ t, ¬ InWindow t → exampleCurve t 1 = 0 := fun t ht => by
    rw [exampleCurve, if_neg ht]
    exact rectangle_zero_apply_one _ _
  refine Knot.Link.isotopicB_leftTrefoil_of_projection L crossingTime (fun a b hab hb => ?_) ?_
    (fun t => ?_) (fun s t hst hne => ?_) (fun a ha b hb hab he => ?_)
  · exact arccos_lt_arccos (by linarith [(abs_lt.1 (abs_crossingParam_lt hb)).2])
      (by linarith [crossingParam_lt hab hb])
      (by linarith [(abs_lt.1 (abs_crossingParam_lt (hab.trans hb))).1])
  · have h5 := arccos_le_pi (-(9 / 128) * crossingParam 5)
    have h0 := arccos_nonneg (-(9 / 128) * crossingParam 0)
    show arccos _ < arccos _ + 2 * π
    linarith [pi_pos]
  · simp only [hL]
    rcases exampleCurve_eventually t with ⟨hs, -, h⟩ | h
    · have h' : (fun s => vertProj (r (exampleCurve s))) =ᶠ[𝓝 t]
          fun s => vertProj (r (topArc s)) := h.fun_comp fun p => vertProj (r p)
      rw [h'.deriv_eq, (hasDerivAt_vertProj_topArc t).deriv]
      intro e
      have e0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) e
      have e1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) e
      simp [hs.ne'] at e0 e1
      exact (deriv_trefoil_ne_zero (-(128 / 9) * cos t)).elim (· (by simpa using e0))
        (· (by simpa using e1))
    · have h' : (fun s => vertProj (r (exampleCurve s))) =ᶠ[𝓝 t]
          fun s => vertProj (r (rectangleCurve 0 0 s)) := h.fun_comp fun p => vertProj (r p)
      have hd := ((contDiff_rectangleCurve 0 0).differentiable (by simp) t).hasDerivAt
      have hd' : HasDerivAt (fun s => vertProj (r (rectangleCurve 0 0 s)))
          (vertProj (r (deriv (rectangleCurve 0 0) t))) t :=
        ((Diagram.vertProjL.comp (Knot.rotX (-(π / 2))).toContinuousLinearMap).hasFDerivAt
          ).comp_hasDerivAt t hd
      rw [h'.deriv_eq, hd'.deriv, hr_apply]
      intro e
      refine deriv_rectangleCurve_ne_zero 0 0 t ?_
      have e0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) e
      have e1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) e
      simp [vertProj] at e0 e1
      have e2 : deriv (rectangleCurve 0 0) t 1 = 0 :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd).unique
          ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
            (Eventually.of_forall fun s => rectangle_zero_apply_one (cos s) (sin s)))
      ext i
      fin_cases i
      exacts [e0, e2, e1]
  · simp only [hL, hr_apply] at hst
    have h0 : exampleCurve s 0 = exampleCurve t 0 := by
      simpa [vertProj] using congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) hst
    have h2 : exampleCurve s 2 = exampleCurve t 2 := by
      simpa [vertProj] using congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) hst
    have hboth : InWindow s ∧ InWindow t := by
      have key : ∀ u v, exampleCurve u 0 = exampleCurve v 0 → exampleCurve u 2 = exampleCurve v 2 →
          InWindow u → InWindow v := fun u v e0 e2 hu => by
        by_contra hv
        have hb := (exampleCurve_mem_ball_iff u).2 hu
        refine hv ((exampleCurve_mem_ball_iff v).1 ?_)
        rw [mem_ball_iff_norm] at hb ⊢
        refine lt_of_le_of_lt ?_ hb
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        refine sqrt_le_sqrt ?_
        simp [Fin.sum_univ_three, twistCentre, e0, e2, hout v hv]
        positivity
      by_cases hs : InWindow s
      · exact ⟨hs, key s t h0 h2 hs⟩
      · by_cases ht : InWindow t
        · exact ⟨key t s h0.symm h2.symm ht, ht⟩
        · refine absurd (exampleCurve_cos_sin (s := s) (t := t) ?_) fun e =>
            hne (exists_int_of_cos_sin e.1 e.2)
          ext i
          fin_cases i
          exacts [h0, (hout s hs).trans (hout t ht).symm, h2]
    obtain ⟨hs, ht⟩ := hboth
    rw [exampleCurve, if_pos hs, exampleCurve, if_pos ht, topArc, topArc, ballArc_one,
      ballArc_one] at h0 h2
    simp [twistCentre, trefoilArc] at h0 h2
    have hτ : 64 * -(2 * cos s) / 9 ≠ 64 * -(2 * cos t) / 9 := fun e => hne <| by
      have hc : cos s = cos t := by linarith
      refine exists_int_of_cos_sin hc ((pow_left_inj₀ hs.1.le ht.1.le two_ne_zero).1 ?_)
      rw [sin_sq, sin_sq, hc]
    obtain ⟨a, ha, b, hb, hab, ea, eb⟩ := exists_crossingParam hτ (by simpa using h0)
      (by simpa using h2)
    have same : ∀ u m, m < 6 → InWindow u → 64 * -(2 * cos u) / 9 = crossingParam m →
        ∃ k : ℤ, u - crossingTime m = k * (2 * π) := fun u m hm hu e => by
      obtain ⟨h1, h3, -⟩ := crossingTime_spec hm
      have hc : cos u = cos (crossingTime m) := by rw [h1]; linarith
      refine exists_int_of_cos_sin hc ((pow_left_inj₀ hu.1.le h3.le two_ne_zero).1 ?_)
      rw [sin_sq, sin_sq, hc]
    exact ⟨a, ha, b, hb, hab, same s a ha hs ea, same t b hb ht eb⟩
  · obtain ⟨hX, hY, hZ, hdet⟩ := crossingParam_pair ha hb hab he
    obtain ⟨ca, sa, wa⟩ := crossingTime_spec ha
    obtain ⟨cb, sb, wb⟩ := crossingTime_spec hb
    have near : ∀ m, m < 6 → L 0 (crossingTime m) = r (topArc (crossingTime m)) ∧
        deriv (fun s => vertProj (L 0 s)) (crossingTime m) =
          deriv (fun s => vertProj (r (topArc s))) (crossingTime m) := fun m hm => by
      obtain ⟨-, h2, h3⟩ := crossingTime_spec hm
      have hev : exampleCurve =ᶠ[𝓝 (crossingTime m)] topArc := by
        filter_upwards [continuous_sin.continuousAt.eventually_const_lt h2,
          continuous_cos.abs.continuousAt.eventually_lt continuousAt_const h3] with s h h'
        exact exampleCurve_eq_topArc h h'
      refine ⟨by rw [hL, hev.self_of_nhds], ?_⟩
      simp only [hL]
      exact (hev.fun_comp fun p => vertProj (r p)).deriv_eq
    have arg : ∀ m, cos (crossingTime m) = -(9 / 128) * crossingParam m →
        -(128 / 9) * cos (crossingTime m) = crossingParam m := fun m h => by rw [h]; ring
    rw [(near a ha).1, (near b hb).1, (near a ha).2, (near b hb).2,
      (hasDerivAt_vertProj_topArc _).deriv, (hasDerivAt_vertProj_topArc _).deriv, hr,
      rotate_topArc, rotate_topArc, arg a ca, arg b cb]
    refine ⟨?_, ?_, ?_⟩
    · simp [vertProj, hX, hY]
    · simp
      linarith
    · simp [planeDet]
      have : 0 < (128 / 9) ^ 2 * sin (crossingTime a) * sin (crossingTime b) := by positivity
      nlinarith [mul_pos this hdet]

end SurfaceKnot.TwistSpun

end
