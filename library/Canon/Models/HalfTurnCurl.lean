import Canon.Topology.Knot.Khovanov.Diagram
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Making a curl in a circle by a half turn

Take the unit circle of the plane and rotate each of its points about the vertical axis of the
plane, by an angle depending on the height `y` alone: `π σ(y + 1/2)`, where `σ` is the smooth step.
Points with `y ≤ -1/2` stay where they are, the part with `y ≥ 1/2` is flipped over, and the
projection picks up a single crossing, which sits at the origin.  Outside a cylinder the rotation
is damped to nothing.  The move therefore takes place in the disc `x² + (y - 5/2)² ≤ 11`, and the
rim of this disc cuts the circle at the height `-3/4` of the plane.
-/

noncomputable section

namespace HalfTurnCurl

open Set Real Khovanov
open scoped ContDiff

/-- The angle by which points at the given height, their second coordinate, are rotated. -/
def turn (height : ℝ) : ℝ :=
  π * smoothTransition (height + 1 / 2)

/-- The angle depends smoothly on the height. -/
theorem contDiff_turn : ContDiff ℝ ∞ turn := by
  have hshift : ContDiff ℝ ∞ fun v : ℝ => v + 1 / 2 := by fun_prop
  exact contDiff_const.mul (smoothTransition.contDiff.comp hshift)

/-- The only point at which the smooth step equals `1/2` is `1/2` itself. -/
theorem smoothTransition_eq_half {r : ℝ} (hr : smoothTransition r = 1 / 2) :
    r = 1 / 2 := by
  have hpos : 0 < r := not_le.1 fun hle => by
    rw [smoothTransition.zero_of_nonpos hle] at hr
    norm_num at hr
  have hlt : r < 1 := not_le.1 fun hge => by
    rw [smoothTransition.one_of_one_le hge] at hr
    norm_num at hr
  have hden := smoothTransition.pos_denom r
  rw [smoothTransition, div_eq_iff hden.ne'] at hr
  have hsymm : expNegInvGlue r = expNegInvGlue (1 - r) := by linarith
  have hpos' : ¬ 1 - r ≤ 0 := by linarith
  simp only [expNegInvGlue, not_le.2 hpos, hpos', if_false, exp_eq_exp, neg_inj, inv_inj]
    at hsymm
  linarith

/-- At height `0` the angle is `π / 2`. -/
theorem turn_zero :
    turn 0 = π / 2 := by
  have hden := smoothTransition.pos_denom (1 / 2)
  have hstep : smoothTransition (1 / 2) = 1 / 2 := by
    rw [smoothTransition, div_eq_iff hden.ne', show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    ring
  rw [turn, zero_add, hstep]
  ring

/-- The cosine of the angle vanishes exactly at height `0`. -/
theorem cos_turn_eq_zero_iff {v : ℝ} :
    cos (turn v) = 0 ↔ v = 0 := by
  refine ⟨fun hv => ?_, ?_⟩
  · have hmem : turn v ∈ Icc 0 π :=
      ⟨mul_nonneg pi_pos.le (smoothTransition.nonneg (v + 1 / 2)),
        (mul_le_iff_le_one_right pi_pos).2 (smoothTransition.le_one (v + 1 / 2))⟩
    have hquarter : turn v = π / 2 :=
      injOn_cos hmem ⟨by positivity, by linarith [pi_pos]⟩ (by rw [hv, cos_pi_div_two])
    have hstep : smoothTransition (v + 1 / 2) = 1 / 2 :=
      mul_left_cancel₀ pi_ne_zero (hquarter.trans (by ring))
    have hmid := smoothTransition_eq_half hstep
    linarith
  · rintro rfl
    rw [turn_zero, cos_pi_div_two]

/-- The angle is zero at heights up to `-1/2`. -/
theorem turn_eq_zero {v : ℝ} (hv : v ≤ -(1 / 2)) :
    turn v = 0 := by
  have hlow : v + 1 / 2 ≤ 0 := by linarith
  rw [turn, smoothTransition.zero_of_nonpos hlow, mul_zero]

/-- At its midpoint `1/2` the smooth step has slope `2`. -/
theorem hasDerivAt_smoothTransition_half :
    HasDerivAt smoothTransition 2 (1 / 2) := by
  have hne : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hexp : HasDerivAt (fun r : ℝ => exp (-r⁻¹)) (4 * exp (-2)) (1 / 2) := by
    refine (hasDerivAt_inv hne).neg.exp.congr_deriv ?_
    norm_num
    ring
  have hleft : HasDerivAt expNegInvGlue (4 * exp (-2)) (1 / 2) := by
    refine hexp.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hhalf] with r hr
    simp only [expNegInvGlue, not_le.2 hr, if_false]
  have hright : HasDerivAt (fun r => expNegInvGlue (1 - r)) (-(4 * exp (-2))) (1 / 2) := by
    have hmid : HasDerivAt expNegInvGlue (4 * exp (-2)) (1 - 1 / 2) := by
      norm_num
      exact hleft
    exact (hmid.comp (1 / 2) ((hasDerivAt_id (1 / 2 : ℝ)).const_sub 1)).congr_deriv (by ring)
  have hval : expNegInvGlue (1 / 2) = exp (-2) := by norm_num [expNegInvGlue]
  have hval' : expNegInvGlue (1 - 1 / 2) = exp (-2) := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hval]
  refine (hleft.div (hleft.add hright) (smoothTransition.pos_denom _).ne').congr_deriv ?_
  simp only [Pi.add_apply, hval, hval']
  field_simp
  ring

/-- At height `0` the cosine of the angle has slope `-2π`. -/
theorem hasDerivAt_cos_turn :
    HasDerivAt (fun v => cos (turn v)) (-(2 * π)) 0 := by
  have hshift : HasDerivAt (fun v : ℝ => v + 1 / 2) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).add_const (1 / 2)
  have hstep : HasDerivAt smoothTransition 2 ((0 : ℝ) + 1 / 2) := by
    rw [zero_add]
    exact hasDerivAt_smoothTransition_half
  have hturn : HasDerivAt turn (π * (2 * 1)) 0 :=
    (HasDerivAt.comp (0 : ℝ) (h := fun v : ℝ => v + 1 / 2) hstep hshift).const_mul π
  refine hturn.cos.congr_deriv ?_
  rw [turn_zero, sin_pi_div_two]
  ring

/-- The angle `2πa` grows at the constant rate `2π`. -/
theorem hasDerivAt_angle (a : ℝ) : HasDerivAt (fun r => 2 * π * r) (2 * π) a :=
  ((hasDerivAt_id a).const_mul (2 * π)).congr_deriv (mul_one _)

/-- The unit circle at height `0` of space, traversed counterclockwise starting at its top. -/
def plainFun (a : ℝ) : (ℝ × ℝ) × ℝ :=
  ((-sin (2 * π * a), cos (2 * π * a)), 0)

/-- The image of the unit circle under the turn. -/
def curledFun (a : ℝ) : (ℝ × ℝ) × ℝ :=
  ((-sin (2 * π * a) * cos (turn (cos (2 * π * a))), cos (2 * π * a)),
    -sin (2 * π * a) * sin (turn (cos (2 * π * a))))

/-- Parameters whose angles have equal sine and equal cosine differ by an integer. -/
theorem exists_int_of_sin_cos {a b : ℝ} (hsin : sin (2 * π * a) = sin (2 * π * b))
    (hcos : cos (2 * π * a) = cos (2 * π * b)) : ∃ m : ℤ, b = a + m := by
  have hexp : Circle.exp (2 * π * a) = Circle.exp (2 * π * b) := by
    ext : 1
    apply Complex.ext <;>
      simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        hsin, hcos]
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hexp
  have hscaled : (2 * π) * a = (2 * π) * (b + m) := by
    rw [hm]
    ring
  have hab : a = b + m := mul_left_cancel₀ (by positivity : (2 * π) ≠ 0) hscaled
  refine ⟨-m, ?_⟩
  push_cast
  linarith

/-- The plane projection is injective on the points of the unturned circle. -/
theorem plainFun_fst_eq {a b : ℝ} (hab : (plainFun a).1 = (plainFun b).1) :
    plainFun a = plainFun b :=
  Prod.ext_iff.2 ⟨hab, rfl⟩

/-- The turned circle passes through each of its points once in a period. -/
theorem curledFun_eq {a b : ℝ} (hab : curledFun a = curledFun b) :
    ∃ m : ℤ, b = a + m := by
  have hcos : cos (2 * π * a) = cos (2 * π * b) :=
    congrArg (fun q : (ℝ × ℝ) × ℝ => q.1.2) hab
  have hfst : -sin (2 * π * a) * cos (turn (cos (2 * π * a))) =
      -sin (2 * π * b) * cos (turn (cos (2 * π * b))) :=
    congrArg (fun q : (ℝ × ℝ) × ℝ => q.1.1) hab
  have hlast : -sin (2 * π * a) * sin (turn (cos (2 * π * a))) =
      -sin (2 * π * b) * sin (turn (cos (2 * π * b))) :=
    congrArg (fun q : (ℝ × ℝ) × ℝ => q.2) hab
  rw [← hcos] at hfst hlast
  have hsin : sin (2 * π * a) = sin (2 * π * b) := by
    linear_combination (-cos (turn (cos (2 * π * a)))) * hfst -
      sin (turn (cos (2 * π * a))) * hlast +
      (sin (2 * π * b) - sin (2 * π * a)) * sin_sq_add_cos_sq (turn (cos (2 * π * a)))
  exact exists_int_of_sin_cos hsin hcos

/-- If distinct points of the turned circle have the same projection, they come from the two
opposite ends of the horizontal diameter. -/
theorem curled_double {a b : ℝ} (hab : (curledFun a).1 = (curledFun b).1)
    (hdist : curledFun a ≠ curledFun b) :
    cos (2 * π * a) = 0 ∧ cos (2 * π * b) = 0 ∧ sin (2 * π * b) = -sin (2 * π * a) := by
  have hcos : cos (2 * π * a) = cos (2 * π * b) := congrArg Prod.snd hab
  have hfst : -sin (2 * π * a) * cos (turn (cos (2 * π * a))) =
      -sin (2 * π * b) * cos (turn (cos (2 * π * b))) := congrArg Prod.fst hab
  rw [← hcos] at hfst
  have hsin : sin (2 * π * b) ≠ sin (2 * π * a) := fun heq =>
    hdist (by simp only [curledFun, hcos, heq])
  have hquarter : cos (turn (cos (2 * π * a))) = 0 := by
    by_contra hk
    exact hsin (neg_inj.1 (mul_right_cancel₀ hk hfst)).symm
  have hzero : cos (2 * π * a) = 0 := cos_turn_eq_zero_iff.1 hquarter
  have honea := sin_sq_add_cos_sq (2 * π * a)
  have honeb := sin_sq_add_cos_sq (2 * π * b)
  rw [← hcos] at honeb
  have hprod :
      (sin (2 * π * b) - sin (2 * π * a)) * (sin (2 * π * b) + sin (2 * π * a)) = 0 := by
    linear_combination honeb - honea
  exact ⟨hzero, hcos.symm.trans hzero, eq_neg_of_add_eq_zero_left
    ((mul_eq_zero.1 hprod).resolve_left (sub_ne_zero.2 hsin))⟩

/-- The velocity of the turned circle in the plane, expressed through the derivative of
`v ↦ cos (turn v)` at the second coordinate. -/
theorem deriv_curled (a : ℝ) :
    deriv (fun r => (curledFun r).1) a =
    (2 * π * (-cos (2 * π * a) * cos (turn (cos (2 * π * a))) +
        sin (2 * π * a) ^ 2 * deriv (fun v => cos (turn v)) (cos (2 * π * a))),
      -(2 * π) * sin (2 * π * a)) := by
  have houter : HasDerivAt (fun v => cos (turn v))
      (deriv (fun v => cos (turn v)) (cos (2 * π * a))) (cos (2 * π * a)) :=
    ((contDiff_turn.cos.differentiable (by simp)) _).hasDerivAt
  have hvel : HasDerivAt (fun r => (curledFun r).1)
      ((-(cos (2 * π * a) * (2 * π))) * cos (turn (cos (2 * π * a))) +
        -sin (2 * π * a) * (deriv (fun v => cos (turn v)) (cos (2 * π * a)) *
          (-sin (2 * π * a) * (2 * π))), -sin (2 * π * a) * (2 * π)) a :=
    ((hasDerivAt_angle a).sin.neg.mul
      (HasDerivAt.comp a (h := fun r => cos (2 * π * r)) houter
        (hasDerivAt_angle a).cos)).prodMk (hasDerivAt_angle a).cos
  rw [hvel.deriv]
  ext <;> simp only <;> ring

/-- The velocity in the plane is `2π (-2π, -sin 2πa)` when `a` is an end of the horizontal
diameter. -/
theorem deriv_curled_of_cos {a : ℝ} (hcos : cos (2 * π * a) = 0) :
    deriv (fun r => (curledFun r).1) a =
      (-(4 * π ^ 2), -(2 * π) * sin (2 * π * a)) := by
  have hsq : sin (2 * π * a) ^ 2 = 1 := by
    linear_combination sin_sq_add_cos_sq (2 * π * a) - cos (2 * π * a) * hcos
  rw [deriv_curled, hcos, hsq, hasDerivAt_cos_turn.deriv]
  refine Prod.ext ?_ rfl
  simp only
  ring

/-- The diagram before the move, a round circle. -/
def plain : PlaneDiagram where
  n := 1
  toFun _ := plainFun
  smooth _ := by
    unfold plainFun
    fun_prop
  periodic _ a := by
    simp only [plainFun, mul_add, mul_one, sin_add_two_pi, cos_add_two_pi]
  eq _ _ _ _ hab :=
    ⟨Subsingleton.elim _ _, exists_int_of_sin_cos
      (neg_inj.1 (congrArg (fun q : (ℝ × ℝ) × ℝ => q.1.1) hab))
      (congrArg (fun q : (ℝ × ℝ) × ℝ => q.1.2) hab)⟩
  deriv_ne_zero _ a := by
    have hang := hasDerivAt_angle a
    have hvel : HasDerivAt (fun r => (plainFun r).1)
        (-(cos (2 * π * a) * (2 * π)), -sin (2 * π * a) * (2 * π)) a :=
      hang.sin.neg.prodMk hang.cos
    rw [hvel.deriv]
    intro hstop
    have hπ : 2 * π ≠ 0 := by positivity
    have hfst : -(cos (2 * π * a) * (2 * π)) = 0 := congrArg Prod.fst hstop
    have hsnd : -sin (2 * π * a) * (2 * π) = 0 := congrArg Prod.snd hstop
    have hcos : cos (2 * π * a) = 0 := (mul_eq_zero.1 (neg_eq_zero.1 hfst)).resolve_right hπ
    have hsin : sin (2 * π * a) = 0 := neg_eq_zero.1 ((mul_eq_zero.1 hsnd).resolve_right hπ)
    have hone := sin_sq_add_cos_sq (2 * π * a)
    rw [hsin, hcos] at hone
    norm_num at hone
  no_triple _ _ _ _ _ _ hab _ :=
    Or.inl (plainFun_fst_eq hab)
  transverse _ _ _ _ hab hdist :=
    absurd (plainFun_fst_eq hab) hdist
  finite := finite_empty.subset
    fun _ ⟨_, _, _, _, ha, hb, hdist⟩ =>
      (hdist (plainFun_fst_eq (ha.trans hb.symm))).elim

/-- The diagram after the move, a figure eight. -/
def curled : PlaneDiagram where
  n := 1
  toFun _ := curledFun
  smooth _ := by
    have hsin : ContDiff ℝ ∞ fun r : ℝ => sin (2 * π * r) := by fun_prop
    have hcos : ContDiff ℝ ∞ fun r : ℝ => cos (2 * π * r) := by fun_prop
    have hangle := contDiff_turn.comp hcos
    exact ((hsin.neg.mul hangle.cos).prodMk hcos).prodMk (hsin.neg.mul hangle.sin)
  periodic _ a := by
    simp only [curledFun, mul_add, mul_one, sin_add_two_pi, cos_add_two_pi]
  eq _ _ _ _ hab :=
    ⟨Subsingleton.elim _ _, curledFun_eq hab⟩
  deriv_ne_zero _ a := by
    rw [deriv_curled]
    intro hstop
    have hπ : 2 * π ≠ 0 := by positivity
    have hfst : 2 * π * (-cos (2 * π * a) * cos (turn (cos (2 * π * a))) +
        sin (2 * π * a) ^ 2 * deriv (fun v => cos (turn v)) (cos (2 * π * a))) = 0 :=
      congrArg Prod.fst hstop
    have hsnd : -(2 * π) * sin (2 * π * a) = 0 := congrArg Prod.snd hstop
    have hsin : sin (2 * π * a) = 0 := (mul_eq_zero.1 hsnd).resolve_left (neg_ne_zero.2 hπ)
    have hsum := (mul_eq_zero.1 hfst).resolve_left hπ
    rw [hsin] at hsum
    have hprod : cos (2 * π * a) * cos (turn (cos (2 * π * a))) = 0 := by
      linear_combination (-1 : ℝ) * hsum
    have hcos : cos (2 * π * a) = 0 := by
      rcases mul_eq_zero.1 hprod with hleft | hright
      · exact hleft
      · exact cos_turn_eq_zero_iff.1 hright
    have hone := sin_sq_add_cos_sq (2 * π * a)
    rw [hsin, hcos] at hone
    norm_num at hone
  no_triple _ _ _ a b c hab hbc := by
    by_contra hn
    push Not at hn
    obtain ⟨nab, nbc, nac⟩ := hn
    obtain ⟨-, hb0, hb⟩ := curled_double hab nab
    obtain ⟨-, hc0, hc⟩ := curled_double hbc nbc
    exact nac (by simp only [curledFun, hb0, hc0, hb, hc])
  transverse _ _ a b hab hdist := by
    change (deriv (fun r => (curledFun r).1) a).1 * (deriv (fun r => (curledFun r).1) b).2 -
      (deriv (fun r => (curledFun r).1) a).2 * (deriv (fun r => (curledFun r).1) b).1 ≠ 0
    obtain ⟨ha, hb, hopp⟩ := curled_double hab hdist
    rw [deriv_curled_of_cos ha, deriv_curled_of_cos hb, hopp]
    intro hpar
    have hdet : (16 * π ^ 3) * sin (2 * π * a) = 0 := by linear_combination (-1 : ℝ) * hpar
    have hsin : sin (2 * π * a) = 0 := (mul_eq_zero.1 hdet).resolve_left (by positivity)
    have hone := sin_sq_add_cos_sq (2 * π * a)
    rw [ha, hsin] at hone
    norm_num at hone
  finite := (finite_singleton ((0 : ℝ), (0 : ℝ))).subset
    fun _ ⟨_, _, a, b, ha, hb, hdist⟩ => by
      have hzero := (curled_double (ha.trans hb.symm) hdist).1
      rw [← ha, mem_singleton_iff]
      simp only [curledFun, hzero, cos_turn_eq_zero_iff.2, mul_zero]

/-! ### The move of space -/

/-- The angle by which a point of space is rotated once the turn has been damped. -/
def amount (q : (ℝ × ℝ) × ℝ) : ℝ :=
  turn q.1.2 * smoothTransition (2 - (q.1.1 ^ 2 + q.2 ^ 2)) *
    smoothTransition (3 - 2 * q.1.2)

/-- Rotation of space by the angle `θ`, with the second axis of the plane held fixed. -/
def rotate (θ : ℝ) (q : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  ((q.1.1 * cos θ - q.2 * sin θ, q.1.2),
    q.1.1 * sin θ + q.2 * cos θ)

/-- The remaining angle does not change under a turn, which preserves both the height in the plane
and the distance from the axis. -/
theorem amount_rotate (θ : ℝ) (q : (ℝ × ℝ) × ℝ) :
    amount (rotate θ q) = amount q := by
  have hradius : (q.1.1 * cos θ - q.2 * sin θ) ^ 2 + (q.1.1 * sin θ + q.2 * cos θ) ^ 2 =
      q.1.1 ^ 2 + q.2 ^ 2 := by
    linear_combination (q.1.1 ^ 2 + q.2 ^ 2) * sin_sq_add_cos_sq θ
  simp only [amount, rotate, hradius]

/-- Composing two turns adds up the angles. -/
theorem rotate_rotate (θ η : ℝ) (q : (ℝ × ℝ) × ℝ) :
    rotate θ (rotate η q) = rotate (θ + η) q := by
  refine Prod.ext (Prod.ext ?_ rfl) ?_ <;> simp only [rotate, cos_add, sin_add] <;> ring

/-- Turning by the angle `0` is the identity. -/
theorem rotate_zero (q : (ℝ × ℝ) × ℝ) :
    rotate 0 q = q :=
  Prod.ext (Prod.ext (by simp [rotate]) rfl) (by simp [rotate])

/-- The turned point is jointly continuous in the angle and the point. -/
theorem continuous_rotate :
    Continuous fun w : ℝ × ((ℝ × ℝ) × ℝ) => rotate w.1 w.2 := by
  simp only [rotate]
  fun_prop

/-- The remaining angle is a continuous function on space. -/
theorem continuous_amount :
    Continuous amount := by
  have hstep : Continuous smoothTransition := smoothTransition.continuous
  have hturn : Continuous turn := contDiff_turn.continuous
  unfold amount
  fun_prop

/-- The homeomorphism of space reached at time `τ` of the move. -/
def halfTurn (τ : ℝ) : ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ) where
  toFun q := rotate (τ * amount q) q
  invFun q := rotate (-τ * amount q) q
  left_inv q := by
    change rotate (-τ * amount (rotate (τ * amount q) q)) (rotate (τ * amount q) q) = q
    rw [amount_rotate, rotate_rotate, neg_mul, neg_add_cancel, rotate_zero]
  right_inv q := by
    change rotate (τ * amount (rotate (-τ * amount q) q)) (rotate (-τ * amount q) q) = q
    rw [amount_rotate, rotate_rotate, neg_mul, add_neg_cancel, rotate_zero]
  continuous_toFun := by
    have hangle : Continuous fun q => τ * amount q := continuous_const.mul continuous_amount
    exact continuous_rotate.comp (hangle.prodMk continuous_id)
  continuous_invFun := by
    have hangle : Continuous fun q => -τ * amount q := continuous_const.mul continuous_amount
    exact continuous_rotate.comp (hangle.prodMk continuous_id)

/-- The disc over which the move takes place. -/
def disc : Set (ℝ × ℝ) := {q | q.1 ^ 2 + (q.2 - 5 / 2) ^ 2 ≤ 11}

/-- The identification of the plane with `ℂ` that puts the centre of the disc at the origin. -/
def chart : (ℝ × ℝ) ≃ₜ ℂ :=
  (Homeomorph.addRight ((0 : ℝ), (-5 / 2 : ℝ))).trans Complex.equivRealProdCLM.toHomeomorph.symm

/-- In the chart, the squared norm is the squared distance from the centre of the disc. -/
theorem norm_chart_sq (q : ℝ × ℝ) :
    ‖chart q‖ ^ 2 = q.1 ^ 2 + (q.2 - 5 / 2) ^ 2 := by
  have hval : Complex.equivRealProdCLM.toHomeomorph.symm
      (Homeomorph.addRight ((0 : ℝ), (-5 / 2 : ℝ)) q) =
      ((q.1 + 0 : ℝ) : ℂ) + ((q.2 + -5 / 2 : ℝ) : ℂ) * Complex.I :=
    Complex.equivRealProdCLM_symm_apply _
  rw [chart, Homeomorph.trans_apply, hval, Complex.sq_norm, Complex.normSq_add_mul_I]
  ring

/-- The chart carries the disc to the closed ball of radius `√11` about the origin. -/
theorem disc_eq :
    disc = chart ⁻¹' Metric.closedBall 0 (√11) := by
  ext q
  have hnorm : ‖chart q‖ ≤ √11 ↔ q.1 ^ 2 + (q.2 - 5 / 2) ^ 2 ≤ 11 := by
    rw [le_sqrt (norm_nonneg _) (by norm_num), norm_chart_sq]
  simp only [disc, mem_ofPred_eq, mem_preimage, Metric.mem_closedBall, dist_zero_right, hnorm]

/-- Interior points of the disc are given by the strict inequality. -/
theorem mem_interior_disc {q : ℝ × ℝ} :
    q ∈ interior disc ↔ q.1 ^ 2 + (q.2 - 5 / 2) ^ 2 < 11 := by
  rw [disc_eq, ← Homeomorph.preimage_interior, interior_closedBall _ (by positivity),
    mem_preimage, Metric.mem_ball, dist_zero_right, lt_sqrt (norm_nonneg _), norm_chart_sq]

/-- Points of the rim are given by the equality. -/
theorem mem_frontier_disc {q : ℝ × ℝ} :
    q ∈ frontier disc ↔ q.1 ^ 2 + (q.2 - 5 / 2) ^ 2 = 11 := by
  have hclosed : IsClosed disc := isClosed_le (by fun_prop) continuous_const
  rw [hclosed.frontier_eq, mem_sdiff, mem_interior_disc, not_lt]
  exact ⟨fun ⟨hle, hge⟩ => le_antisymm hle hge, fun heq => ⟨heq.le, heq.ge⟩⟩

/-- The set `disc` is an embedded closed disc: scale the unit disc and go back along the chart. -/
theorem isClosedDisc_disc :
    CurveDiagram.IsClosedDisc (ℝ × ℝ) disc := by
  have hpos : 0 < √(11 : ℝ) := by positivity
  have hne : (√11 : ℂ) ≠ 0 := by simp
  refine ⟨fun w => chart.symm (√11 * w), ?_, ?_⟩
  · have hscale := (Homeomorph.mulLeft₀ (√11 : ℂ) hne).isEmbedding
    exact chart.symm.isEmbedding.comp (hscale.comp Topology.IsEmbedding.subtypeVal)
  rw [disc_eq]
  ext q
  simp only [mem_preimage, mem_range, Metric.mem_closedBall, dist_zero_right, Subtype.exists]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [Homeomorph.apply_symm_apply, norm_mul, Complex.norm_real, norm_of_nonneg hpos.le]
    exact mul_le_of_le_one_right hpos.le hw
  · intro hq
    refine ⟨chart q / (√11 : ℂ), ?_, ?_⟩
    · rwa [norm_div, Complex.norm_real, norm_of_nonneg hpos.le, div_le_one hpos]
    · rw [mul_div_cancel₀ _ hne, Homeomorph.symm_apply_apply]

/-- Over the complement of the open disc no angle is left. -/
theorem amount_eq_zero {q : (ℝ × ℝ) × ℝ} (hout : q.1 ∉ interior disc) :
    amount q = 0 := by
  rw [mem_interior_disc, not_lt] at hout
  rcases le_or_gt q.1.2 (-(1 / 2)) with hlow | hlow
  · simp only [amount, turn_eq_zero hlow, zero_mul]
  rcases le_or_gt 2 (q.1.1 ^ 2 + q.2 ^ 2) with hfar | hfar
  · have hdamp : smoothTransition (2 - (q.1.1 ^ 2 + q.2 ^ 2)) = 0 :=
      smoothTransition.zero_of_nonpos (by linarith)
    simp only [amount, hdamp, mul_zero, zero_mul]
  rcases le_or_gt (3 / 2) q.1.2 with hhigh | hhigh
  · have hdamp : smoothTransition (3 - 2 * q.1.2) = 0 :=
      smoothTransition.zero_of_nonpos (by linarith)
    simp only [amount, hdamp, mul_zero]
  · exfalso
    nlinarith [sq_nonneg q.2, mul_pos (sub_pos.2 hlow) (sub_pos.2 hhigh)]

/-- At time `1` the circle has become the figure eight. -/
theorem halfTurn_one (a : ℝ) :
    halfTurn 1 (plainFun a) = curledFun a := by
  have hnear : smoothTransition (2 - ((-sin (2 * π * a)) ^ 2 + 0 ^ 2)) = 1 :=
    smoothTransition.one_of_one_le
      (by nlinarith [sin_sq_add_cos_sq (2 * π * a), sq_nonneg (cos (2 * π * a))])
  have hbelow : smoothTransition (3 - 2 * cos (2 * π * a)) = 1 :=
    smoothTransition.one_of_one_le (by linarith [cos_le_one (2 * π * a)])
  have hfull : amount (plainFun a) = turn (cos (2 * π * a)) := by
    simp only [amount, plainFun, hnear, hbelow, mul_one]
  change rotate (1 * amount (plainFun a)) (plainFun a) = curledFun a
  rw [one_mul, hfull]
  simp only [plainFun, rotate, curledFun, zero_mul, sub_zero, add_zero]

/-- The half turn is an isotopy from the circle to the figure eight, supported in the cylinder
over the disc. -/
theorem plain_isotopicIn :
    plain.IsotopicIn disc curled := by
  refine ⟨fun τ => halfTurn (τ : ℝ), ?_, ?_, fun τ q hq => ?_, Equiv.refl _,
    fun _ => ⟨Homeomorph.refl ℝ, strictMono_id, fun _ => rfl, fun a => ?_⟩⟩
  · have hangle : Continuous fun w : unitInterval × ((ℝ × ℝ) × ℝ) => (w.1 : ℝ) * amount w.2 :=
      (continuous_subtype_val.comp continuous_fst).mul (continuous_amount.comp continuous_snd)
    exact continuous_rotate.comp (hangle.prodMk continuous_snd)
  · ext q : 1
    change rotate (((0 : unitInterval) : ℝ) * amount q) q = q
    rw [Icc.coe_zero, zero_mul]
    exact rotate_zero q
  · change rotate ((τ : ℝ) * amount q) q = q
    rw [amount_eq_zero hq, mul_zero, rotate_zero]
  · change halfTurn ((1 : unitInterval) : ℝ) (plainFun a) = curledFun a
    rw [Icc.coe_one, halfTurn_one]

/-- There are no crossings in the picture of the circle. -/
theorem plain_crossings : plain.crossings = ∅ := by
  refine eq_empty_iff_forall_notMem.2 ?_
  rintro x ⟨_, _, a, b, ha, hb, hdist⟩
  exact hdist (plainFun_fst_eq (ha.trans hb.symm))

/-- The squared distance from the centre of the disc to a point of the circle, in terms of the
second coordinate.  It is at most, less than or equal to `11` according as that coordinate is at
least, more than or equal to `-3/4`. -/
theorem sq_compare (a : ℝ) :
    (-sin (2 * π * a)) ^ 2 + (cos (2 * π * a) - 5 / 2) ^ 2 = 29 / 4 - 5 * cos (2 * π * a) := by
  rw [neg_sq, sub_sq]
  linarith [sin_sq_add_cos_sq (2 * π * a)]

/-- The figure eight is in the disc at the same times as the circle. -/
theorem curled_mem_disc_iff (a : ℝ) :
    (curledFun a).1 ∈ disc ↔ -(3 / 4) ≤ cos (2 * π * a) := by
  have hdist := sq_compare a
  simp only [disc, curledFun, mem_ofPred_eq, mul_pow, neg_sq] at hdist ⊢
  rcases le_or_gt (cos (2 * π * a)) (-(1 / 2)) with hlow | hlow
  · rw [turn_eq_zero hlow, cos_zero, one_pow, mul_one]
    exact ⟨fun hin => by linarith, fun hin => by linarith⟩
  · have hle := mul_le_of_le_one_right (sq_nonneg (sin (2 * π * a)))
      (cos_sq_le_one (turn (cos (2 * π * a))))
    exact iff_of_true (by linarith) (by linarith)

/-- The time from the top of the circle to the rim of the disc, half the length of the stay in the
disc. -/
def width : ℝ :=
  arccos (-(3 / 4)) / (2 * π)

/-- The angle that belongs to the time `width`. -/
theorem two_pi_width :
    2 * π * width = arccos (-(3 / 4)) := by
  unfold width
  field_simp

/-- The rim is reached after a quarter and before a half of the period. -/
theorem width_mem :
    width ∈ Ioo (1 / 4) (1 / 2) := by
  have hcos : cos (arccos (-(3 / 4))) = -(3 / 4) := by
    apply cos_arccos <;> norm_num
  have hrim : arccos (-(3 / 4)) ∈ Icc 0 π :=
    ⟨arccos_nonneg _, arccos_le_pi _⟩
  have hquarter : π / 2 ∈ Icc 0 π := ⟨by positivity, by linarith [pi_pos]⟩
  have hhalf : π ∈ Icc 0 π := ⟨pi_pos.le, le_rfl⟩
  have hlower : π / 2 < arccos (-(3 / 4)) :=
    (strictAntiOn_cos.lt_iff_gt hrim hquarter).1 (by rw [hcos, cos_pi_div_two]; norm_num)
  have hupper : arccos (-(3 / 4)) < π :=
    (strictAntiOn_cos.lt_iff_gt hhalf hrim).1 (by rw [hcos, cos_pi]; norm_num)
  refine ⟨?_, ?_⟩
  · rw [width, lt_div_iff₀ two_pi_pos]
    linarith
  · rw [width, div_lt_iff₀ two_pi_pos]
    linarith

/-- For times at most half a period from the top, the circle is in the disc exactly on
`[-width, width]`, and in its interior exactly on the open interval. -/
theorem cos_window {a : ℝ} (ha : |a| ≤ 1 / 2) :
    (-(3 / 4) ≤ cos (2 * π * a) ↔ |a| ≤ width) ∧
      (-(3 / 4) < cos (2 * π * a) ↔ |a| < width) := by
  have habs : |2 * π * a| = 2 * π * |a| := by rw [abs_mul, abs_of_pos two_pi_pos]
  have hmem : 2 * π * |a| ∈ Icc 0 π := ⟨by positivity, by nlinarith [pi_pos]⟩
  have hrim : 2 * π * width ∈ Icc 0 π := by
    rw [two_pi_width]
    exact ⟨arccos_nonneg _, arccos_le_pi _⟩
  have hcos : cos (2 * π * width) = -(3 / 4) := by
    rw [two_pi_width, cos_arccos (by norm_num) (by norm_num)]
  rw [← cos_abs (2 * π * a), habs, ← hcos, strictAntiOn_cos.le_iff_ge hrim hmem,
    strictAntiOn_cos.lt_iff_gt hrim hmem]
  constructor
  · exact mul_le_mul_iff_right₀ two_pi_pos
  · exact mul_lt_mul_iff_right₀ two_pi_pos

/-- Every value of a function of period `1` is taken at a time of absolute value at most `1/2`. -/
theorem exists_reduced {β : Type*} {g : ℝ → β} (hg : Function.Periodic g 1) (a : ℝ) :
    ∃ b, |b| ≤ 1 / 2 ∧ g b = g a := by
  refine ⟨a - round a, abs_sub_round a, ?_⟩
  simpa using hg.sub_int_mul_eq (round a)

/-- If a curve of period `1` is in the disc at the same times as the circle, then its part in the
disc is the image of the window `[-width, width]`. -/
theorem range_inter {g : ℝ → ℝ × ℝ} (hg : Function.Periodic g 1)
    (hin : ∀ a, g a ∈ disc ↔ -(3 / 4) ≤ cos (2 * π * a)) :
    range g ∩ disc = g '' Icc (-width) width := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨a, rfl⟩, hmem⟩
    obtain ⟨b, hb, hba⟩ := exists_reduced hg a
    rw [← hba] at hmem ⊢
    have hcos := (hin b).1 hmem
    exact mem_image_of_mem g (abs_le.1 ((cos_window hb).1.1 hcos))
  · rintro _ ⟨b, hb, rfl⟩
    have hlt := width_mem.2
    have hhalf : |b| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hb.1], by linarith [hb.2]⟩
    exact ⟨mem_range_self b, (hin b).2 ((cos_window hhalf).1.2 (abs_le.2 hb))⟩

/-- The projected circle has period `1`. -/
theorem plain_periodic : Function.Periodic (fun r => (plainFun r).1) 1 := by
  intro a
  exact congrArg Prod.fst (plain.periodic (0 : Fin 1) a)

/-- The disc cuts out of the circle the arc over the window. -/
theorem plain_image_inter :
    plain.image ∩ disc = (fun r => (plainFun r).1) '' Icc (-width) width := by
  have himage : plain.image = range fun r => (plainFun r).1 :=
    iUnion_const (ι := Fin 1) (range fun r => (plainFun r).1)
  rw [himage]
  refine range_inter plain_periodic fun a => ?_
  simp only [disc, plainFun, mem_ofPred_eq, sq_compare]
  exact ⟨fun hin => by linarith, fun hin => by linarith⟩

/-- The disc cuts out of the figure eight the arc over the same window. -/
theorem curled_image_inter :
    curled.image ∩ disc = (fun r => (curledFun r).1) '' Icc (-width) width := by
  have himage : curled.image = range fun r => (curledFun r).1 :=
    iUnion_const (ι := Fin 1) (range fun r => (curledFun r).1)
  rw [himage]
  exact range_inter (fun a => congrArg Prod.fst (curled.periodic (0 : Fin 1) a))
    curled_mem_disc_iff

/-- The circle meets the rim in two points, those at the times `-width` and `width`. -/
theorem plain_rim : plain.image ∩ frontier disc =
    {(plainFun (-width)).1, (plainFun width).1} := by
  have himage : plain.image = range fun r => (plainFun r).1 :=
    iUnion_const (ι := Fin 1) (range fun r => (plainFun r).1)
  have hrim : ∀ a, (plainFun a).1 ∈ frontier disc ↔ cos (2 * π * a) = -(3 / 4) := fun a => by
    simp only [mem_frontier_disc, plainFun, sq_compare]
    exact ⟨fun hon => by linarith, fun hon => by linarith⟩
  have hend : ∀ a, |a| = width → (plainFun a).1 ∈ frontier disc := fun a ha => by
    refine (hrim a).2 ?_
    have hangle : |2 * π * a| = arccos (-(3 / 4)) := by
      rw [abs_mul, abs_of_pos two_pi_pos, ha, two_pi_width]
    rw [← cos_abs, hangle]
    apply cos_arccos <;> norm_num
  have hwidth : 0 ≤ width := by linarith [width_mem.1]
  rw [himage]
  ext q
  constructor
  · rintro ⟨⟨a, rfl⟩, hon⟩
    obtain ⟨b, hb, hred⟩ := exists_reduced plain_periodic a
    have hba : (plainFun b).1 = (plainFun a).1 := hred
    have hcos := (hrim b).1 (by rw [hba]; exact hon)
    have habs : |b| = width := le_antisymm ((cos_window hb).1.1 hcos.ge)
      (not_lt.1 fun hlt => by linarith [(cos_window hb).2.2 hlt])
    rw [mem_insert_iff, mem_singleton_iff]
    rcases (abs_eq hwidth).1 habs with rfl | rfl
    · exact Or.inr hba.symm
    · exact Or.inl hba.symm
  · rintro (rfl | rfl)
    · exact ⟨mem_range.2 ⟨-width, rfl⟩, hend _ (by rw [abs_neg, abs_of_nonneg hwidth])⟩
    · exact ⟨mem_range.2 ⟨width, rfl⟩, hend _ (abs_of_nonneg hwidth)⟩

/-- The only crossing of the figure eight is the origin, and its sign is `1`. -/
theorem curled_crossings :
    curled.crossings = {((0 : ℝ), (0 : ℝ))} ∧ curled.HasSign (0, 0) 1 := by
  have hleft : 2 * π * (-(1 / 4) : ℝ) = -(π / 2) := by ring
  have hright : 2 * π * (1 / 4 : ℝ) = π / 2 := by ring
  have upper : curledFun (-(1 / 4)) = ((0, 0), 1) := by
    rw [curledFun, hleft]
    simp [turn_zero]
  have lower : curledFun (1 / 4) = ((0, 0), -1) := by
    rw [curledFun, hright]
    simp [turn_zero]
  constructor
  · refine Subset.antisymm (fun x ⟨_, _, a, b, ha, hb, hdist⟩ => ?_) ?_
    · have hzero := (curled_double (ha.trans hb.symm) hdist).1
      rw [← ha, mem_singleton_iff]
      simp only [curled, curledFun, hzero, cos_turn_eq_zero_iff.2, mul_zero]
    · rintro x rfl
      refine ⟨(0 : Fin 1), (0 : Fin 1), -(1 / 4), 1 / 4, congrArg Prod.fst upper,
        congrArg Prod.fst lower, fun hmeet => ?_⟩
      have hsame : curledFun (-(1 / 4)) = curledFun (1 / 4) := hmeet
      have hheight : (1 : ℝ) = -1 := congrArg Prod.snd (upper.symm.trans (hsame.trans lower))
      norm_num at hheight
  · have hbelow : (curledFun (1 / 4)).2 < (curledFun (-(1 / 4))).2 := by
      rw [upper, lower]
      norm_num
    have hcosleft : cos (2 * π * (-(1 / 4) : ℝ)) = 0 := by
      rw [hleft, cos_neg, cos_pi_div_two]
    have hcosright : cos (2 * π * (1 / 4 : ℝ)) = 0 := by
      rw [hright, cos_pi_div_two]
    have hvelleft := deriv_curled_of_cos hcosleft
    have hvelright := deriv_curled_of_cos hcosright
    rw [hleft, sin_neg, sin_pi_div_two] at hvelleft
    rw [hright, sin_pi_div_two] at hvelright
    refine ⟨(0 : Fin 1), -(1 / 4), (0 : Fin 1), 1 / 4,
      ⟨congrArg Prod.fst upper, congrArg Prod.fst lower, hbelow⟩, ?_⟩
    change SignType.sign
      ((deriv (fun r => (curledFun r).1) (-(1 / 4))).1 *
          (deriv (fun r => (curledFun r).1) (1 / 4)).2 -
        (deriv (fun r => (curledFun r).1) (-(1 / 4))).2 *
          (deriv (fun r => (curledFun r).1) (1 / 4)).1) = 1
    rw [hvelleft, hvelright]
    refine sign_pos ?_
    have hcube : 0 < π ^ 3 := pow_pos pi_pos 3
    simp only
    nlinarith [hcube]

/-- **A half turn of the top of the circle is a curl move**, of sign `1`. -/
theorem plain_isCurlMove :
    plain.IsCurlMove 1 disc curled := by
  obtain ⟨hquarter, hhalf⟩ := width_mem
  have hwindow : -width < width := by linarith
  -- The circle does not return to a point before a whole period has passed.
  have hsimple : ∀ {a b : ℝ}, |a - b| < 1 → (plainFun a).1 = (plainFun b).1 → a = b := by
    intro a b hab hmeet
    obtain ⟨hlow, hhigh⟩ := abs_lt.1 hab
    have hsin : sin (2 * π * a) = sin (2 * π * b) := neg_inj.1 (congrArg Prod.fst hmeet)
    have hcos : cos (2 * π * a) = cos (2 * π * b) := congrArg Prod.snd hmeet
    obtain ⟨n, hn⟩ := exists_int_of_sin_cos hsin hcos
    have hbelow : n < 1 := by
      have hreal : (n : ℝ) < 1 := by linarith
      exact_mod_cast hreal
    have habove : -1 < n := by
      have hreal : -1 < (n : ℝ) := by linarith
      exact_mod_cast hreal
    obtain rfl : n = 0 := by omega
    rw [Int.cast_zero] at hn
    linarith
  have hdistinct : (plainFun (-width)).1 ≠ (plainFun width).1 := fun hmeet =>
    hwindow.ne (hsimple (abs_lt.2 ⟨by linarith, by linarith⟩) hmeet)
  have hplain : Continuous plainFun := (plain.smooth (0 : Fin 1)).continuous
  have hcurled : Continuous curledFun := (curled.smooth (0 : Fin 1)).continuous
  have hcentre : ((0 : ℝ), (0 : ℝ)) ∈ disc := by
    change (0 : ℝ) ^ 2 + ((0 : ℝ) - 5 / 2) ^ 2 ≤ 11
    norm_num
  refine ⟨isClosedDisc_disc, plain_isotopicIn, ?_, ?_, ?_, ?_, ?_⟩
  · rw [plain_crossings, empty_inter]
  · rw [plain_rim, ncard_pair hdistinct]
  · rw [plain_image_inter]
    exact (isConnected_Icc hwindow.le).image _ hplain.fst.continuousOn
  · rw [curled_image_inter]
    exact (isConnected_Icc hwindow.le).image _ hcurled.fst.continuousOn
  · refine ⟨(0, 0), ?_, curled_crossings.2, ?_⟩
    · rw [curled_crossings.1]
      exact inter_eq_left.2 (singleton_subset_iff.2 hcentre)
    · refine ⟨(0 : Fin 1), -width, width, plain_image_inter, hwindow, ?_, ?_, plain_rim⟩
      · intro a ha b hb hmeet
        refine hsimple (abs_lt.2 ⟨?_, ?_⟩) hmeet
        · linarith [ha.1, hb.2]
        · linarith [ha.2, hb.1]
      · -- Between the two ends of the window the circle stays off the rim.
        intro a ha
        have habs : |a| < width := abs_lt.2 ha
        have hcos := (cos_window (habs.trans hhalf).le).2.2 habs
        change (plainFun a).1 ∈ interior disc
        simp only [mem_interior_disc, plainFun, sq_compare]
        linarith

end HalfTurnCurl
