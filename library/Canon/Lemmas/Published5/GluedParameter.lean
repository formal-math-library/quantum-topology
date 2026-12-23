/-
Real functions on the rectangles with prescribed values near the vertices and on long necks.
-/
import Canon.Lemmas.HeegaardFloer.StripMap
import Canon.Lemmas.FloerAnalysis.Triangle.ShearFamily
import Canon.Published5.HolomorphicRectangle

/-!
# Functions on the rectangles of all heights

In the upper half plane the vertices of a rectangle are `∞`, `1`, `q` and `0`.
-/

open Complex HeegaardFloer FloerAnalysis
open Filter Metric
open scoped ContDiff Topology Real

noncomputable section

namespace Published5.GluedParameter

/-! ### Cut-off functions -/

/-- A cut-off function that is zero for `‖w‖ ≤ 100` and one for `200 ≤ ‖w‖`. -/
def far (w : ℂ) : ℝ := Real.smoothTransition (normSq w / 10000 - 1)

/-- A cut-off function that is one for `‖w‖ ≤ 1 / 200` and zero for `1 / 100 ≤ ‖w‖`. -/
def near (w : ℂ) : ℝ := Real.smoothTransition (2 - 20000 * normSq w)

/-- The first coordinate of the strip for a point of the upper half plane. -/
def angle (w : ℂ) : ℝ := arg w / π

/-- The far cut-off function vanishes inside the circle of radius 100. -/
theorem far_eq_zero {w : ℂ} (h : ‖w‖ ≤ 100) : far w = 0 :=
  Real.smoothTransition.zero_of_nonpos (by
    rw [normSq_eq_norm_sq]
    nlinarith [norm_nonneg w])

/-- The far cut-off function is one outside the circle of radius 200. -/
theorem far_eq_one {w : ℂ} (h : 200 ≤ ‖w‖) : far w = 1 :=
  Real.smoothTransition.one_of_one_le (by
    rw [normSq_eq_norm_sq]
    nlinarith)

/-- The near cut-off function vanishes outside the circle of radius 1 / 100. -/
theorem near_eq_zero {w : ℂ} (h : 1 / 100 ≤ ‖w‖) : near w = 0 :=
  Real.smoothTransition.zero_of_nonpos (by
    rw [normSq_eq_norm_sq]
    nlinarith)

/-- The near cut-off function is one inside the circle of radius 1 / 200. -/
theorem near_eq_one {w : ℂ} (h : ‖w‖ ≤ 1 / 200) : near w = 1 :=
  Real.smoothTransition.one_of_one_le (by
    rw [normSq_eq_norm_sq]
    nlinarith [norm_nonneg w])

/-- The square of the modulus is smooth. -/
theorem contDiff_normSq : ContDiff ℝ ∞ fun w : ℂ => normSq w := by
  simp only [normSq_apply]
  exact (reCLM.contDiff.mul reCLM.contDiff).add (imCLM.contDiff.mul imCLM.contDiff)

/-- The far cut-off function is smooth. -/
theorem contDiff_far : ContDiff ℝ ∞ far :=
  Real.smoothTransition.contDiff.comp ((contDiff_normSq.div_const _).sub contDiff_const)

/-- The near cut-off function is smooth. -/
theorem contDiff_near : ContDiff ℝ ∞ near :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_normSq))

/-- The closed upper half plane. -/
def halfPlane : Set ℂ := {w | 0 ≤ w.im}

/-- The angle is smooth on the closed upper half plane but at zero. -/
theorem contDiffWithinAt_angle {w : ℂ} (hw : w ∈ halfPlane) (h0 : w ≠ 0) :
    ContDiffWithinAt ℝ ∞ angle halfPlane w := by
  have hre : ∀ v ∈ halfPlane, 0 ≤ (-I * v).re := fun v hv => by
    simpa using (show 0 ≤ v.im from hv)
  have hslit : ∀ v ∈ halfPlane, v ≠ 0 → -I * v ∈ slitPlane := fun v hv h => by
    rcases (hre v hv).lt_or_eq with h1 | h1
    · exact mem_slitPlane_iff.2 (Or.inl h1)
    · exact mem_slitPlane_iff.2 (Or.inr fun h2 =>
        mul_ne_zero (neg_ne_zero.2 I_ne_zero) h (Complex.ext h1.symm h2))
  have hlog : ContDiffAt ℝ ∞ (fun v => 1 / 2 + (Complex.log (-I * v)).im / π) w :=
    contDiffAt_const.add ((imCLM.contDiff.contDiffAt.comp w
      (((contDiffAt_log (hslit w hw h0)).restrict_scalars ℝ).comp w
        (contDiff_const.mul contDiff_id).contDiffAt)).div_const π)
  refine hlog.contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ hw
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ne.mem_nhds h0)] with v hv hv0
  have hb := abs_le.1 (abs_arg_le_pi_div_two_iff.2 (hre v hv))
  have h3 : v = I * (-I * v) := by linear_combination v * I_mul_I
  have h4 : -I * v ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) hv0
  rw [log_im, angle]
  conv_lhs => rw [h3]
  rw [arg_mul I_ne_zero h4 ⟨by rw [arg_I]; linarith [Real.pi_pos],
    by rw [arg_I]; linarith [Real.pi_pos]⟩, arg_I]
  field_simp

/-- The angle of a point of the upper half plane. -/
theorem angle_mem {w : ℂ} (hw : w ∈ halfPlane) : angle w ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (arg_nonneg_iff.2 hw) Real.pi_pos.le, (div_le_one Real.pi_pos).2 (arg_le_pi w)⟩

/-- The angle of the negative inverse. -/
theorem angle_neg_inv {w : ℂ} (hw : w ∈ halfPlane) (h0 : w ≠ 0) : angle (-w⁻¹) = 1 - angle w := by
  have key : arg (-w⁻¹) = π - arg w := by
    rw [← inv_neg, arg_inv]
    rcases (show 0 ≤ w.im from hw).lt_or_eq with h | h
    · have := arg_le_pi w
      rw [arg_neg_eq_arg_sub_pi_of_im_pos h, if_neg fun e => by linarith [Real.pi_pos]]
      ring
    · obtain ⟨x, rfl⟩ : ∃ x : ℝ, w = x := ⟨_, Complex.ext rfl h.symm⟩
      rw [← ofReal_neg]
      rcases (ofReal_ne_zero.1 h0).lt_or_gt with h | h
      · rw [arg_ofReal_of_nonneg (neg_pos.2 h).le, arg_ofReal_of_neg h, if_neg Real.pi_ne_zero.symm]
        ring
      · rw [arg_ofReal_of_neg (neg_lt_zero.2 h), arg_ofReal_of_nonneg h.le, if_pos rfl, sub_zero]
  rw [angle, key, sub_div, div_self Real.pi_ne_zero, angle]

/-- Near infinity the function `f` of the angle. -/
def bump (f : ℝ → ℝ) (w : ℂ) : ℝ := far w * f (angle w)

/-- Near zero the function `f` of the angle. -/
def cap (f : ℝ → ℝ) (w : ℂ) : ℝ := near w * f (angle w)

/-- The function near infinity is smooth. -/
theorem contDiffOn_bump {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiffOn ℝ ∞ (bump f) halfPlane := by
  intro w hw
  by_cases h0 : w = 0
  · refine (contDiffWithinAt_const (c := (0 : ℝ))).congr_of_eventuallyEq_of_mem ?_ hw
    have : ∀ᶠ v in 𝓝 w, ‖v‖ < 100 := continuous_norm.continuousAt.eventually_lt_const (by simp [h0])
    filter_upwards [nhdsWithin_le_nhds this] with v hv
    rw [bump, far_eq_zero hv.le, zero_mul]
  · exact contDiff_far.contDiffAt.contDiffWithinAt.mul
      (hf.contDiffAt.comp_contDiffWithinAt w (contDiffWithinAt_angle hw h0))

/-- The function near zero is smooth but at zero. -/
theorem contDiffOn_cap {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiffOn ℝ ∞ (cap f) (halfPlane \ {0}) := fun w hw =>
  contDiff_near.contDiffAt.contDiffWithinAt.mul (hf.contDiffAt.comp_contDiffWithinAt w
    ((contDiffWithinAt_angle hw.1 hw.2).mono Set.sdiff_subset))

/-! ### The upper half plane -/

/-- The quarter turn `z ↦ i z` of the disk in the coordinate of the upper half plane. -/
def turn (w : ℂ) : ℂ := (1 + w) / (1 - w)

/-- The imaginary part of the quarter turn. -/
theorem im_turn (w : ℂ) : (turn w).im = 2 * w.im / normSq (1 - w) := by
  rw [turn, div_im]
  simp only [add_re, one_re, add_im, one_im, sub_re, sub_im]
  ring

/-- The quarter turn preserves the closed upper half plane. -/
theorem turn_mem {w : ℂ} (hw : w ∈ halfPlane) : turn w ∈ halfPlane := by
  change 0 ≤ (turn w).im
  rw [im_turn]
  exact div_nonneg (mul_nonneg zero_le_two hw) (normSq_nonneg _)

/-- The function `turn` is the quarter turn in the coordinate. -/
theorem halfPlanePoint_I_mul {z : ℂ} (h1 : z ≠ -I) :
    halfPlanePoint (I * z) = turn (halfPlanePoint z) := by
  have h2 := one_sub_I_mul_ne_zero h1
  have e1 : 1 + halfPlanePoint z = (1 + I) * (1 - z) / (1 - I * z) := by
    rw [halfPlanePoint, eq_div_iff h2, add_mul, div_mul_cancel₀ _ h2]
    linear_combination z * I_mul_I
  have e2 : 1 - halfPlanePoint z = (1 - I) * (1 + z) / (1 - I * z) := by
    rw [halfPlanePoint, eq_div_iff h2, sub_mul, div_mul_cancel₀ _ h2]
    linear_combination -z * I_mul_I
  rw [turn, e1, e2, div_div_div_cancel_right₀ h2, halfPlanePoint,
    show 1 + I * (I * z) = 1 - z by linear_combination z * I_mul_I,
    show 1 - I * (I * z) = 1 + z by linear_combination -z * I_mul_I,
    mul_div_mul_comm, mul_div_assoc]
  congr 1
  have h3 : (1 : ℂ) - I ≠ 0 := fun h => by simpa using congrArg re h
  rw [eq_div_iff h3]
  linear_combination -I_mul_I

/-- The modulus `e^{-π h}` of the rectangle of height `h` in terms of the slope of the
translation. -/
theorem exp_neg_eq (h : ℝ) : Real.exp (-(π * h)) =
    (1 - Real.tanh (π * h / 2)) / (1 + Real.tanh (π * h / 2)) := by
  have hc := (Real.cosh_pos (π * h / 2)).ne'
  rw [Real.tanh_eq_sinh_div_cosh, one_sub_div hc, one_add_div hc, div_div_div_cancel_right₀ hc,
    Real.cosh_sub_sinh, Real.cosh_add_sinh, ← Real.exp_sub]
  ring_nf

/-- Moving down multiplies the coordinate by `e^{π h}`. -/
theorem halfPlanePoint_moveDown (h : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    halfPlanePoint (moveDown h z) = halfPlanePoint z / Real.exp (-(π * h)) := by
  have ht := Real.abs_tanh_lt_one (π * h / 2)
  rw [show moveDown h z = diskTranslationFun (Real.tanh (π * h / 2)) z from rfl,
    halfPlanePoint_diskTranslationFun ht (one_add_I_mul_ne_zero ht hz), exp_neg_eq, mul_comm,
    div_eq_mul_inv (halfPlanePoint z), ← ofReal_inv, inv_div]

/-- The coordinate of the antipode. -/
theorem halfPlanePoint_neg (z : ℂ) : halfPlanePoint (-z) = -(halfPlanePoint z)⁻¹ := by
  rw [halfPlanePoint, halfPlanePoint, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg, inv_div,
    mul_comm I (1 + I * z), div_mul_eq_div_div, div_I]
  ring

/-- The quarter turn of a point that is not near the unit circle is bounded. -/
theorem norm_turn_le {w : ℂ} (h : ‖w‖ ≤ 3 / 4 ∨ 3 / 2 ≤ ‖w‖) : ‖turn w‖ ≤ 7 := by
  rw [turn, norm_div]
  refine div_le_of_le_mul₀ (norm_nonneg _) (by norm_num) ((norm_add_le _ _).trans ?_)
  rw [norm_one]
  rcases h with h | h
  · have := norm_sub_norm_le (1 : ℂ) w
    rw [norm_one] at this
    linarith
  · have := norm_sub_norm_le w 1
    rw [norm_one, norm_sub_rev] at this
    linarith

/-- A point with a far quarter turn is near one. -/
theorem norm_sub_one_le {w : ℂ} (h : 60 ≤ ‖turn w‖) : ‖w - 1‖ ≤ 1 / 20 := by
  have h1 : 1 - w ≠ 0 := fun h0 => by
    rw [turn, h0, div_zero, norm_zero] at h
    linarith
  rw [turn, norm_div, le_div_iff₀ (norm_pos_iff.2 h1), norm_sub_rev] at h
  have h2 := norm_add_le (2 : ℂ) (w - 1)
  rw [show (2 : ℂ) + (w - 1) = 1 + w by ring] at h2
  norm_num at h2
  linarith

/-- A point whose quarter turn is not small is neither near zero nor near infinity. -/
theorem norm_mem_of_le {w : ℂ} (h : 2 ≤ ‖turn w‖) : 1 / 3 ≤ ‖w‖ ∧ ‖w‖ ≤ 3 := by
  have h1 : 1 - w ≠ 0 := fun h0 => by
    rw [turn, h0, div_zero, norm_zero] at h
    linarith
  rw [turn, norm_div, le_div_iff₀ (norm_pos_iff.2 h1)] at h
  have h2 := norm_add_le 1 w
  have h3 := norm_sub_norm_le 1 w
  have h4 := norm_sub_norm_le w 1
  rw [norm_sub_rev] at h4
  rw [norm_one] at h2 h3 h4
  constructor <;> linarith

/-! ### The parameter -/

/-- The function over the triangle with the functions `f`, `g`, `k` of the angle near the three
vertices `∞`, `1` and `0`. -/
def triangle (f g k : ℝ → ℝ) (w : ℂ) : ℝ := bump f w + bump g (turn w) + cap k w

/-- The modulus of the rectangle after a quarter turn. -/
def dual (q : ℝ) : ℝ := (1 - q) / (1 + q)

/-- This is zero for tall rectangles, with `q ≤ 1 / 4`, and one for flat ones, with `1 / 2 ≤ q`. -/
def flatness (q : ℝ) : ℝ := Real.smoothTransition (4 * q - 1)

/-- A coordinate of the end at the vertex `1`. -/
def second (q : ℝ) (w : ℂ) : ℂ := (1 - flatness q * (1 - dual q) : ℝ) * turn w

/-- The factor in the coordinate of the end at the vertex `q`. -/
def slope (q : ℝ) : ℝ := 1 - flatness q + flatness q * ((1 - q ^ 2) / (2 * q))

/-- The shift in the coordinate of the end at the vertex `q`. -/
def shift (q : ℝ) : ℝ := flatness q * ((1 + q ^ 2) / (2 * q))

/-- A coordinate of the end at the vertex `q`. -/
def third (q : ℝ) (w : ℂ) : ℂ := slope q * turn (w / q) + shift q

/-- A coordinate of the end at the vertex `0`. -/
def fourth (q : ℝ) (w : ℂ) : ℂ := w / (q + flatness q * (1 - q) : ℝ)

/-- The function over the rectangles with the functions `F i j` of the angle near the four vertices
and on the necks of tall and of flat rectangles. -/
def rectangle (F : Fin 4 → Fin 4 → ℝ → ℝ) (q : ℝ) (w : ℂ) : ℝ :=
  bump (F 0 1) w + bump (F 1 2) (second q w) + bump (F 2 3) (third q w) +
    cap (F 0 3) (fourth q w) + near w * bump (F 0 2) (w / q) +
    near (dual q * turn w) * bump (F 1 3) (turn w)

/-- For flat rectangles the coordinate at the third vertex is a quarter turn of that at the
second. -/
theorem third_eq {q : ℝ} (hq : 1 / 2 ≤ q) {w : ℂ} (h1 : w ≠ 1) (h2 : w ≠ q) :
    third q w = turn (dual q * turn w) := by
  have hf : flatness q = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have h3 : (q : ℂ) ≠ 0 := by
    have : q ≠ 0 := by linarith
    exact_mod_cast this
  have h4 : (1 : ℂ) + q ≠ 0 := by
    have : 1 + q ≠ 0 := by linarith
    exact_mod_cast this
  have h5 : 1 - w ≠ 0 := sub_ne_zero.2 h1.symm
  have h6 : q - w ≠ 0 := sub_ne_zero.2 h2.symm
  rw [third, slope, shift, hf, dual, turn, turn, turn]
  push_cast
  have e1 : 1 - w / q = (q - w) / q := by field_simp
  have e2 : 1 + (1 - q) / (1 + q) * ((1 + w) / (1 - w)) =
    2 * (1 - q * w) / ((1 + q) * (1 - w)) := by field_simp; ring
  have e3 : 1 - (1 - q) / (1 + q) * ((1 + w) / (1 - w)) =
    2 * (q - w) / ((1 + q) * (1 - w)) := by field_simp; ring
  rw [e1, e2, e3]
  field_simp
  ring

/-- The flatness lies between zero and one. -/
theorem flatness_mem (q : ℝ) : flatness q ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The flatness of a tall rectangle is zero. -/
theorem flatness_eq_zero {q : ℝ} (hq : q ≤ 1 / 4) : flatness q = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The flatness of a flat rectangle is one. -/
theorem flatness_eq_one {q : ℝ} (hq : 1 / 2 ≤ q) : flatness q = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The modulus after a quarter turn lies between zero and one. -/
theorem dual_mem {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : dual q ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

/-- Bounds for the coordinate at the second vertex. -/
theorem norm_second {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (w : ℂ) :
    dual q * ‖turn w‖ ≤ ‖second q w‖ ∧ ‖second q w‖ ≤ ‖turn w‖ := by
  obtain ⟨a0, a1⟩ := flatness_mem q
  obtain ⟨d0, d1⟩ := dual_mem h0 h1
  have h : dual q ≤ 1 - flatness q * (1 - dual q) := by nlinarith
  have h' : 1 - flatness q * (1 - dual q) ≤ 1 := by nlinarith
  rw [second, norm_mul, norm_real, Real.norm_of_nonneg (d0.le.trans h)]
  exact ⟨mul_le_mul_of_nonneg_right h (norm_nonneg _), mul_le_of_le_one_left (norm_nonneg _) h'⟩

/-- For flat rectangles the coordinate at the second vertex. -/
theorem second_eq {q : ℝ} (hq : 1 / 2 ≤ q) (w : ℂ) : second q w = dual q * turn w := by
  rw [second, flatness_eq_one hq]
  congr 2
  ring

/-- The shift is not negative. -/
theorem shift_nonneg {q : ℝ} (h0 : 0 < q) : 0 ≤ shift q :=
  mul_nonneg (flatness_mem q).1 (by positivity)

/-- The factor is positive. -/
theorem slope_pos {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : 0 < slope q := by
  obtain ⟨a0, a1⟩ := flatness_mem q
  have h : 0 < (1 - q ^ 2) / (2 * q) := div_pos (by nlinarith) (by linarith)
  rw [slope]
  rcases a0.lt_or_eq with h2 | h2
  · nlinarith [mul_pos h2 h]
  · rw [← h2]
    norm_num

/-- A bound for the coordinate at the third vertex. -/
theorem norm_third_le {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (w : ℂ) :
    ‖third q w‖ ≤ 3 * ‖turn (w / q)‖ + 3 := by
  obtain ⟨a0, a1⟩ := flatness_mem q
  have hA := slope_pos h0 h1
  have hB := shift_nonneg h0
  have key : slope q ≤ 3 ∧ shift q ≤ 3 := by
    rcases le_total q (1 / 4) with h | h
    · rw [slope, shift, flatness_eq_zero h]
      norm_num
    · have e1 : (1 - q ^ 2) / (2 * q) ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      have e2 : (1 + q ^ 2) / (2 * q) ≤ 3 := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      rw [slope, shift]
      have := div_nonneg (by nlinarith : 0 ≤ 1 - q ^ 2) (by linarith : 0 ≤ 2 * q)
      constructor <;> nlinarith
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_real, norm_real, Real.norm_of_nonneg hA.le, Real.norm_of_nonneg hB]
  nlinarith [norm_nonneg (turn (w / q))]

/-- Bounds for the coordinate at the fourth vertex. -/
theorem norm_fourth {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (w : ℂ) :
    ‖w‖ ≤ ‖fourth q w‖ ∧ ‖fourth q w‖ ≤ ‖w / q‖ := by
  obtain ⟨a0, a1⟩ := flatness_mem q
  have h : q ≤ q + flatness q * (1 - q) := by nlinarith
  have h' : q + flatness q * (1 - q) ≤ 1 := by nlinarith
  rw [fourth, norm_div, norm_div, norm_real, norm_real, Real.norm_of_nonneg (h0.le.trans h),
    Real.norm_of_nonneg h0.le]
  exact ⟨le_div_self (norm_nonneg _) (h0.trans_le h) h',
    div_le_div_of_nonneg_left (norm_nonneg _) h0 h⟩

/-- The function near infinity vanishes inside the circle of radius 100. -/
theorem bump_eq_zero {f : ℝ → ℝ} {w : ℂ} (h : ‖w‖ ≤ 100) : bump f w = 0 := by
  rw [bump, far_eq_zero h, zero_mul]

/-- The values outside the circle of radius 200. -/
theorem bump_eq {f : ℝ → ℝ} {w : ℂ} (h : 200 ≤ ‖w‖) : bump f w = f (angle w) := by
  rw [bump, far_eq_one h, one_mul]

/-- The function near zero vanishes outside the circle of radius 1 / 100. -/
theorem cap_eq_zero {f : ℝ → ℝ} {w : ℂ} (h : 1 / 100 ≤ ‖w‖) : cap f w = 0 := by
  rw [cap, near_eq_zero h, zero_mul]

/-- The values inside the circle of radius 1 / 200. -/
theorem cap_eq {f : ℝ → ℝ} {w : ℂ} (h : ‖w‖ ≤ 1 / 200) : cap f w = f (angle w) := by
  rw [cap, near_eq_one h, one_mul]

/-! ### Values -/

/-- The values of the function over the triangle near its vertices. -/
theorem triangle_eq {f g k : ℝ → ℝ} {w : ℂ} :
    (200 ≤ ‖w‖ → triangle f g k w = f (angle w)) ∧
      (200 ≤ ‖turn w‖ → triangle f g k w = g (angle (turn w))) ∧
      (‖w‖ ≤ 1 / 200 → triangle f g k w = k (angle w)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [triangle]
  · have := norm_turn_le (w := w) (Or.inr (by linarith))
    rw [bump_eq h, bump_eq_zero (by linarith), cap_eq_zero (by linarith), add_zero, add_zero]
  · have h1 := norm_sub_one_le (w := w) (by linarith)
    have h2 := norm_sub_norm_le w 1
    have h3 := norm_sub_norm_le 1 w
    rw [norm_one] at h2 h3
    rw [norm_sub_rev] at h3
    rw [bump_eq h, bump_eq_zero (by linarith), cap_eq_zero (by linarith), zero_add, add_zero]
  · have := norm_turn_le (w := w) (Or.inl (by linarith))
    rw [cap_eq h, bump_eq_zero (by linarith), bump_eq_zero (by linarith), zero_add, zero_add]

variable {F : Fin 4 → Fin 4 → ℝ → ℝ} {q : ℝ} {w : ℂ}

/-- The values of the function over the rectangle near its four vertices. -/
theorem rectangle_eq (h0 : 0 < q) (h1 : q < 1) (hw1 : w ≠ 1) (hwq : w ≠ q) :
    (200 ≤ ‖w‖ → rectangle F q w = F 0 1 (angle w)) ∧
      (200 ≤ dual q * ‖turn w‖ → rectangle F q w = F 1 2 (angle (second q w))) ∧
      (200 ≤ ‖third q w‖ → rectangle F q w = F 2 3 (angle (third q w))) ∧
      (‖w / q‖ ≤ 1 / 200 → rectangle F q w = F 0 3 (angle (fourth q w))) := by
  obtain ⟨d0, d1⟩ := dual_mem h0 h1
  obtain ⟨s1, s2⟩ := norm_second h0 h1 w
  have s3 := norm_third_le h0 h1 w
  obtain ⟨s4, s5⟩ := norm_fourth h0 h1 w
  have hq : ‖w / q‖ * q = ‖w‖ := by
    rw [norm_div, norm_real, Real.norm_of_nonneg h0.le, div_mul_cancel₀ _ h0.ne']
  have hd : ‖dual q * turn w‖ = dual q * ‖turn w‖ := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg d0.le]
  have h3 := norm_sub_norm_le w 1
  have h3' := norm_sub_norm_le 1 w
  rw [norm_one] at h3 h3'
  rw [norm_sub_rev] at h3'
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [rectangle]
  · have e1 := norm_turn_le (w := w) (Or.inr (by linarith))
    have e2 := norm_turn_le (w := w / q) (Or.inr (by nlinarith [norm_nonneg (w / q)]))
    rw [bump_eq h, bump_eq_zero (w := second q w) (by linarith), bump_eq_zero (w := third q w)
      (by linarith), cap_eq_zero (by linarith), near_eq_zero (w := w) (by linarith),
      bump_eq_zero (w := turn w) (by linarith)]
    ring
  · have e0 := norm_sub_one_le (w := w) (by nlinarith [norm_nonneg (turn w)])
    have e2 : ‖third q w‖ ≤ 100 := by
      rcases le_total q (1 / 2) with hh | hh
      · have := norm_turn_le (w := w / q) (Or.inr (by nlinarith [norm_nonneg (w / q)]))
        linarith
      · rw [third_eq hh hw1 hwq]
        have := norm_turn_le (w := dual q * turn w) (Or.inr (by linarith))
        linarith
    rw [bump_eq (w := second q w) (by linarith), bump_eq_zero (w := w) (by linarith),
      bump_eq_zero e2, cap_eq_zero (by linarith), near_eq_zero (w := w) (by linarith),
      near_eq_zero (w := dual q * turn w) (by linarith)]
    ring
  · rcases le_total q (1 / 2) with hh | hh
    · have e0 := norm_sub_one_le (w := w / q) (by linarith)
      have e1 := norm_sub_norm_le (w / q) 1
      have e2 := norm_sub_norm_le 1 (w / q)
      rw [norm_one] at e1 e2
      rw [norm_sub_rev] at e2
      have e3 := norm_turn_le (w := w) (Or.inl (by nlinarith))
      have e4 : 1 / 100 ≤ ‖fourth q w‖ := by
        rcases le_total q (1 / 4) with h4 | h4
        · rw [fourth, flatness_eq_zero h4, zero_mul, add_zero]
          linarith
        · nlinarith
      rw [bump_eq h, bump_eq_zero (w := w) (by nlinarith), bump_eq_zero (w := second q w)
        (by linarith), cap_eq_zero e4, bump_eq_zero (w := w / q) (by linarith),
        bump_eq_zero (w := turn w) (by linarith)]
      ring
    · have e0 := norm_sub_one_le (w := dual q * turn w) (by
        rw [← third_eq hh hw1 hwq]
        linarith)
      have e1 := norm_sub_norm_le (dual q * turn w) 1
      have e2 := norm_sub_norm_le 1 (dual q * turn w)
      rw [norm_one] at e1 e2
      rw [norm_sub_rev] at e2
      have e3 := norm_mem_of_le (w := w) (by
        have : dual q ≤ 1 / 3 := (div_le_iff₀ (by linarith)).2 (by linarith)
        nlinarith [norm_nonneg (turn w)])
      rw [bump_eq h, bump_eq_zero (w := w) (by linarith), second_eq hh, bump_eq_zero
        (w := dual q * turn w) (by linarith), cap_eq_zero (by linarith), near_eq_zero (w := w)
        (by linarith), near_eq_zero (w := dual q * turn w) (by linarith)]
      ring
  · have e0 : ‖w‖ ≤ 1 / 200 := by nlinarith [norm_nonneg (w / q)]
    have e1 := norm_turn_le (w := w) (Or.inl (by linarith))
    have e2 := norm_turn_le (w := w / q) (Or.inl (by linarith))
    rw [cap_eq (w := fourth q w) (by linarith), bump_eq_zero (w := w) (by linarith),
      bump_eq_zero (w := second q w) (by linarith), bump_eq_zero (w := third q w) (by linarith),
      bump_eq_zero (w := w / q) (by linarith), bump_eq_zero (w := turn w) (by linarith)]
    ring

/-- A positive factor does not change the angle. -/
theorem angle_mul {r : ℝ} (hr : 0 < r) (w : ℂ) : angle (r * w) = angle w := by
  rw [angle, arg_real_mul _ hr, angle]

/-- A tall rectangle has the values of two triangles. -/
theorem rectangle_eq_tall (h0 : 0 < q) (hq : q ≤ 1 / 4) :
    (200 ≤ ‖w / q‖ → rectangle F q w = triangle (F 0 1) (F 1 2) (F 0 2) w) ∧
      (‖w‖ ≤ 1 / 200 → rectangle F q w = triangle (F 0 2) (F 2 3) (F 0 3) (w / q)) := by
  have hf := flatness_eq_zero hq
  have e1 : second q w = turn w := by simp [second, hf]
  have e2 : third q w = turn (w / q) := by simp [third, slope, shift, hf]
  have e3 : fourth q w = w / q := by simp [fourth, hf]
  have hd : 3 / 5 ≤ dual q := (le_div_iff₀ (by linarith)).2 (by linarith)
  have hn : near (dual q * turn w) * bump (F 1 3) (turn w) = 0 := by
    rcases le_total ‖turn w‖ 100 with h | h
    · rw [bump_eq_zero h, mul_zero]
    · rw [near_eq_zero, zero_mul]
      rw [norm_mul, norm_real, Real.norm_of_nonneg (by linarith)]
      nlinarith
  have ha : angle (w / q) = angle w := by
    rw [div_eq_inv_mul, ← ofReal_inv, angle_mul (inv_pos.2 h0)]
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> rw [rectangle, hn, e1, e2, e3, triangle]
  · have := norm_turn_le (w := w / q) (Or.inr (by linarith))
    rw [bump_eq_zero (w := turn (w / q)) (by linarith), cap_eq_zero (w := w / q) (by linarith),
      bump_eq h, ha, cap]
    ring
  · have := norm_turn_le (w := w) (Or.inl (by linarith))
    rw [bump_eq_zero (w := w) (by linarith), bump_eq_zero (w := turn w) (by linarith),
      near_eq_one h]
    ring

/-- A flat rectangle has the values of the two other triangles. -/
theorem rectangle_eq_flat (hq : 1 / 2 ≤ q) (h1 : q < 1) (hw1 : w ≠ 1) (hwq : w ≠ q) :
    (200 ≤ ‖turn w‖ →
      rectangle F q w = triangle (F 1 2) (F 2 3) (F 1 3) (dual q * turn w)) ∧
      (‖dual q * turn w‖ ≤ 1 / 200 → rectangle F q w = triangle (F 0 1) (F 1 3) (F 0 3) w) := by
  have hf := flatness_eq_one hq
  have e3 : fourth q w = w := by simp [fourth, hf]
  have hn : near w * bump (F 0 2) (w / q) = 0 := by
    rcases le_total (1 / 100) ‖w‖ with h | h
    · rw [near_eq_zero h, zero_mul]
    · rw [bump_eq_zero, mul_zero]
      rw [norm_div, norm_real, Real.norm_of_nonneg (by linarith), div_le_iff₀ (by linarith)]
      linarith
  have ha : angle (dual q * turn w) = angle (turn w) :=
    angle_mul (dual_mem (by linarith) h1).1 _
  refine ⟨fun h => ?_, fun h => ?_⟩ <;>
    rw [rectangle, hn, second_eq hq, third_eq hq hw1 hwq, e3, triangle]
  · have := norm_mem_of_le (w := w) (by linarith)
    rw [bump_eq_zero (w := w) (by linarith), cap_eq_zero (w := w) (by linarith), bump_eq h, cap, ha]
    ring
  · have := norm_turn_le (w := dual q * turn w) (Or.inl (by linarith))
    rw [bump_eq_zero (w := dual q * turn w) (by linarith), bump_eq_zero
      (w := turn (dual q * turn w)) (by linarith), near_eq_one h]
    ring

/-! ### Smoothness -/

/-- The moduli between zero and one with a point of the half plane that is no vertex. -/
def domain : Set (ℝ × ℂ) :=
  {p | 0 < p.1 ∧ p.1 < 1 ∧ p.2 ∈ halfPlane ∧ p.2 ≠ 0 ∧ p.2 ≠ 1 ∧ p.2 ≠ p.1}

/-- The quarter turn is smooth but at its pole. -/
theorem contDiffOn_turn : ContDiffOn ℝ ∞ turn {1}ᶜ := fun w hw =>
  (((contDiff_const.add contDiff_id).contDiffAt.div (contDiff_const.sub contDiff_id).contDiffAt
    (sub_ne_zero.2 (Ne.symm hw)) : ContDiffAt ℂ ∞ turn w).restrict_scalars ℝ).contDiffWithinAt

/-- The flatness is smooth. -/
theorem contDiff_flatness : ContDiff ℝ ∞ flatness :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- The modulus after a quarter turn is smooth. -/
theorem contDiffOn_dual : ContDiffOn ℝ ∞ dual (Set.Ioi 0) := fun _ hq =>
  ((contDiff_const.sub contDiff_id).contDiffAt.div (contDiff_const.add contDiff_id).contDiffAt
    (add_pos one_pos hq).ne').contDiffWithinAt

/-- The factor is a smooth function of the modulus. -/
theorem contDiffOn_slope : ContDiffOn ℝ ∞ slope (Set.Ioi 0) := fun _ hq =>
  ((contDiffAt_const.sub contDiff_flatness.contDiffAt).add (contDiff_flatness.contDiffAt.mul
    ((contDiffAt_const.sub (contDiffAt_id.pow 2)).div (contDiffAt_const.mul contDiffAt_id)
      (mul_ne_zero two_ne_zero (ne_of_gt hq))))).contDiffWithinAt

/-- The shift is a smooth function of the modulus. -/
theorem contDiffOn_shift : ContDiffOn ℝ ∞ shift (Set.Ioi 0) := fun _ hq =>
  (contDiff_flatness.contDiffAt.mul ((contDiffAt_const.add (contDiffAt_id.pow 2)).div
    (contDiffAt_const.mul contDiffAt_id)
      (mul_ne_zero two_ne_zero (ne_of_gt hq)))).contDiffWithinAt

/-- The function over the triangle is smooth away from the vertices. -/
theorem contDiffOn_triangle {f g k : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hk : ContDiff ℝ ∞ k) : ContDiffOn ℝ ∞ (triangle f g k) (halfPlane \ {0, 1}) :=
  (((contDiffOn_bump hf).mono fun _ h => h.1).add ((contDiffOn_bump hg).comp
    (contDiffOn_turn.mono fun _ h h1 => h.2 (Or.inr h1)) fun _ h => turn_mem h.1)).add
      ((contDiffOn_cap hk).mono fun _ h => ⟨h.1, fun h0 => h.2 (Or.inl h0)⟩)

/-- Multiplication by a number that is not negative preserves the half plane. -/
theorem mul_mem {r : ℝ} (hr : 0 ≤ r) (hw : w ∈ halfPlane) : (r : ℂ) * w ∈ halfPlane := by
  change 0 ≤ ((r : ℂ) * w).im
  rw [im_ofReal_mul]
  exact mul_nonneg hr hw

/-- The function over the rectangles is smooth away from the vertices. -/
theorem contDiffOn_rectangle (hF : ∀ i j, ContDiff ℝ ∞ (F i j)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => rectangle F p.1 p.2) domain := by
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => p.1) domain := contDiffOn_fst
  have h2 : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => p.2) domain := contDiffOn_snd
  have hof : ∀ {f : ℝ × ℂ → ℝ}, ContDiffOn ℝ ∞ f domain →
      ContDiffOn ℝ ∞ (fun p => (f p : ℂ)) domain := fun h =>
    ofRealCLM.contDiff.comp_contDiffOn h
  have hfl := contDiff_flatness.comp_contDiffOn h1
  have hd : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => dual p.1) domain :=
    contDiffOn_dual.comp h1 fun _ h => h.1
  have ht : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => turn p.2) domain :=
    contDiffOn_turn.comp h2 fun _ h => h.2.2.2.2.1
  have hdiv : ∀ {f : ℝ × ℂ → ℝ}, ContDiffOn ℝ ∞ f domain → (∀ p ∈ domain, f p ≠ 0) →
      ContDiffOn ℝ ∞ (fun p => p.2 / (f p : ℂ)) domain := fun {f} h h0 =>
    ((hof (h.inv h0)).mul h2).congr fun p _ => by
      simp only [Pi.inv_apply, ofReal_inv, div_eq_inv_mul]
  have h0 : ∀ p ∈ domain, p.1 ≠ 0 := fun p hp => hp.1.ne'
  have hpos : ∀ {p : ℝ × ℂ}, p ∈ domain → 0 ≤ 1 - flatness p.1 * (1 - dual p.1) ∧
      0 < p.1 + flatness p.1 * (1 - p.1) := fun {p} hp => by
    obtain ⟨a0, a1⟩ := flatness_mem p.1
    obtain ⟨d0, d1⟩ := dual_mem hp.1 hp.2.1
    have hp0 := hp.1
    have hp1 := hp.2.1
    exact ⟨by nlinarith, by nlinarith⟩
  have hdiv1 : ∀ p ∈ domain, p.2 / (p.1 : ℂ) ∈ ({1} : Set ℂ)ᶜ := fun p hp h =>
    hp.2.2.2.2.2 ((div_eq_one_iff_eq (ofReal_ne_zero.2 (h0 p hp))).1 h)
  have hq : ∀ p ∈ domain, p.2 / (p.1 : ℂ) ∈ halfPlane := fun p hp => by
    rw [div_eq_inv_mul, ← ofReal_inv]
    exact mul_mem (inv_nonneg.2 hp.1.le) hp.2.2.1
  have hs : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => second p.1 p.2) domain :=
    (hof (contDiffOn_const.sub (hfl.mul (contDiffOn_const.sub hd)))).mul ht
  have h3 : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => third p.1 p.2) domain :=
    ((hof (contDiffOn_slope.comp h1 fun _ h => h.1)).mul (contDiffOn_turn.comp (hdiv h1 h0)
      hdiv1)).add (hof (contDiffOn_shift.comp h1 fun _ h => h.1))
  have h4 : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => fourth p.1 p.2) domain :=
    hdiv (h1.add (hfl.mul (contDiffOn_const.sub h1))) fun p hp => (hpos hp).2.ne'
  refine ((((((contDiffOn_bump (hF 0 1)).comp h2 fun p hp => hp.2.2.1).add
    ((contDiffOn_bump (hF 1 2)).comp hs fun p hp => mul_mem (hpos hp).1 (turn_mem hp.2.2.1))).add
    ((contDiffOn_bump (hF 2 3)).comp h3 fun p hp => ?_)).add
    ((contDiffOn_cap (hF 0 3)).comp h4 fun p hp => ⟨?_, div_ne_zero hp.2.2.2.1
      (ofReal_ne_zero.2 (hpos hp).2.ne')⟩)).add
    ((contDiff_near.comp_contDiffOn h2).mul ((contDiffOn_bump (hF 0 2)).comp (hdiv h1 h0) hq))).add
    ((contDiff_near.comp_contDiffOn ((hof hd).mul ht)).mul ((contDiffOn_bump (hF 1 3)).comp ht
      fun p hp => turn_mem hp.2.2.1))
  · have := mul_mem (slope_pos hp.1 hp.2.1).le (turn_mem (hq p hp))
    change 0 ≤ (third p.1 p.2).im
    rw [third, add_im, ofReal_im, add_zero]
    exact this
  · rw [fourth, div_eq_inv_mul, ← ofReal_inv]
    exact mul_mem (inv_nonneg.2 (hpos hp).2.le) hp.2.2.1

end Published5.GluedParameter

end
