/-
The changes of coordinates of the plane for the relation of a sink next to a source.
-/
import Canon.Lemmas.Analysis.FibrewiseInverse
import Canon.Lemmas.Skein.SLnCounit.Spider
import Canon.Skein.SLn.Pictures
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Squashing and twisting the pictures

A slow step changes so slowly that the product of its derivative with the variable is small.
With such steps a squashing in the second coordinate makes the edges at a vertex straight, with
the slopes of the legs of a spider, and flat away from the vertices, and a twist by a quarter
turn around either vertex turns these edges downwards.

## Main definitions

* `Skein.SLnCounit.slowStep`: the slow step.
* `Skein.SLnCounit.squashPlane`: the squashing.
* `Skein.SLnCounit.twistPlane`: the two twists, in an amount.

## Main results

* `Skein.SLnCounit.abs_mul_deriv_slowStep_le`: the bound.
* `Skein.SLnCounit.exists_squashPlane_inverse`, `Skein.SLnCounit.twistAt_neg`: the inverses.
-/

open Set Real RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace Skein.SLnCounit

/-! ### Slow steps -/

/-- The width of a slow step in logarithmic scale. -/
def slowWidth : ℝ :=
  32 * (stepBound + 1)

/-- The width is positive. -/
theorem slowWidth_pos : 0 < slowWidth := by
  have := stepBound_spec.1
  rw [slowWidth]
  linarith

/-- The step from `0` for `x ≤ ε` to `1` for large `x ≥ 0`, slow in the logarithm. -/
def slowStep (ε x : ℝ) : ℝ :=
  smoothStep (log (2 * ε)) (log (2 * ε) + slowWidth) (log (x + ε))

/-- The scale of a slow step which has reached `1` at `s`. -/
def scaleBelow (s : ℝ) : ℝ :=
  s * exp (-slowWidth) / 2

/-- The scale below is positive. -/
theorem scaleBelow_pos {s : ℝ} (hs : 0 < s) : 0 < scaleBelow s := by
  rw [scaleBelow]
  positivity

/-- The scale below is smaller. -/
theorem scaleBelow_lt {s : ℝ} (hs : 0 < s) : scaleBelow s < s := by
  have h : exp (-slowWidth) < 1 := exp_lt_one_iff.2 (neg_lt_zero.2 slowWidth_pos)
  rw [scaleBelow]
  nlinarith

variable {ε x s : ℝ}

/-- A slow step is not negative. -/
theorem slowStep_nonneg (ε x : ℝ) : 0 ≤ slowStep ε x :=
  smoothStep_nonneg _ _ _

/-- A slow step is at most `1`. -/
theorem slowStep_le_one (ε x : ℝ) : slowStep ε x ≤ 1 :=
  smoothStep_le_one _ _ _

/-- Up to its scale a slow step is `0`. -/
theorem slowStep_of_le (hε : 0 < ε) (h0 : 0 ≤ x) (hx : x ≤ ε) : slowStep ε x = 0 :=
  smoothStep_of_le (lt_add_of_pos_right _ slowWidth_pos)
    (log_le_log (by linarith) (by linarith))

/-- From `s` on the slow step of the scale below `s` is `1`. -/
theorem slowStep_scaleBelow_of_ge (hs : 0 < s) (hx : s ≤ x) : slowStep (scaleBelow s) x = 1 := by
  refine smoothStep_of_ge (lt_add_of_pos_right _ slowWidth_pos) ?_
  have h2 : log (2 * scaleBelow s) + slowWidth = log s := by
    rw [scaleBelow, show 2 * (s * exp (-slowWidth) / 2) = s * exp (-slowWidth) by ring,
      log_mul hs.ne' (exp_ne_zero _), log_exp]
    ring
  rw [h2]
  exact log_le_log hs (by linarith [scaleBelow_pos hs])

/-- A slow step of a function that is not negative is smooth. -/
theorem contDiff_slowStep_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hε : 0 < ε) (hf : ContDiff ℝ ∞ f) (h0 : ∀ e, 0 ≤ f e) :
    ContDiff ℝ ∞ fun e => slowStep ε (f e) :=
  (contDiff_smoothStep _ _).comp ((hf.add contDiff_const).log fun e => by
    simp only [ne_eq]
    linarith [h0 e])

/-- The derivative of a slow step. -/
theorem hasDerivAt_slowStep (h : 0 < x + ε) : HasDerivAt (slowStep ε)
    (deriv (smoothStep (log (2 * ε)) (log (2 * ε) + slowWidth)) (log (x + ε)) / (x + ε)) x :=
  ((((contDiff_smoothStep _ _).differentiable (by simp) _).hasDerivAt.comp x
    (((hasDerivAt_id x).add_const ε).log h.ne'))).congr_deriv (by simp [div_eq_mul_inv])

/-- **A slow step is slow**: its derivative times the variable is small. -/
theorem abs_mul_deriv_slowStep_le (hε : 0 < ε) (h0 : 0 ≤ x) :
    |x * deriv (slowStep ε) x| ≤ 1 / 32 := by
  rw [(hasDerivAt_slowStep (by linarith)).deriv, abs_mul, abs_div, abs_of_pos (by linarith :
    0 < x + ε), abs_of_nonneg h0]
  have h1 := stepBound_spec.2 (log (2 * ε)) (log (2 * ε) + slowWidth) (log (x + ε))
    (lt_add_of_pos_right _ slowWidth_pos)
  rw [add_sub_cancel_left] at h1
  have h2 : stepBound / slowWidth ≤ 1 / 32 := by
    rw [div_le_div_iff₀ slowWidth_pos (by norm_num), slowWidth]
    linarith [stepBound_spec.1]
  calc x * (|deriv (smoothStep (log (2 * ε)) (log (2 * ε) + slowWidth)) (log (x + ε))| / (x + ε))
      = x / (x + ε) *
          |deriv (smoothStep (log (2 * ε)) (log (2 * ε) + slowWidth)) (log (x + ε))| := by ring
    _ ≤ 1 * (1 / 32) := mul_le_mul ((div_le_one (by linarith)).2 (by linarith)) (h1.trans h2)
        (abs_nonneg _) zero_le_one
    _ = 1 / 32 := one_mul _

/-- The scale of the squashing: it has ended at the distance `1/10` from the vertices. -/
def squashScale : ℝ :=
  scaleBelow (1 / 100)

/-- The scale of the twist: it has ended where the squashing begins. -/
def twistScale : ℝ :=
  scaleBelow squashScale

/-- The scale of the squashing is positive. -/
theorem squashScale_pos : 0 < squashScale :=
  scaleBelow_pos (by norm_num)

/-- The scale of the twist is positive. -/
theorem twistScale_pos : 0 < twistScale :=
  scaleBelow_pos squashScale_pos

/-! ### The squashing -/

/-- The profile of a fan divided by the variable. -/
def fanQuot (u : ℝ) : ℝ :=
  1 + (1 - u) * (u⁻¹ * smoothTransition u)

/-- The profile of a fan is the variable times the quotient. -/
theorem mul_fanQuot (u : ℝ) : u * fanQuot u = WebPicture.fan u := by
  have h : smoothTransition (1 - u) = 1 - smoothTransition u := by
    have hd := smoothTransition.pos_denom u
    rw [smoothTransition, smoothTransition, sub_sub_cancel, eq_sub_iff_add_eq,
      add_comm (expNegInvGlue (1 - u)), ← add_div, add_comm (expNegInvGlue (1 - u)),
      div_self hd.ne']
  rw [fanQuot, WebPicture.fan, h]
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · field_simp
    ring

/-- Up to `1` the quotient is at least `1`. -/
theorem one_le_fanQuot {u : ℝ} (hu : u ≤ 1) : 1 ≤ fanQuot u := by
  rcases le_or_gt u 0 with h | h
  · simp [fanQuot, smoothTransition.zero_of_nonpos h]
  · have : 0 ≤ (1 - u) * (u⁻¹ * smoothTransition u) :=
      mul_nonneg (by linarith) (mul_nonneg (inv_nonneg.2 h.le) (smoothTransition.nonneg u))
    rw [fanQuot]
    linarith

/-- The quotient is positive. -/
theorem fanQuot_pos (u : ℝ) : 0 < fanQuot u := by
  rcases le_or_gt u 1 with h | h
  · exact lt_of_lt_of_le one_pos (one_le_fanQuot h)
  · have hu : 0 < u := by linarith
    rw [fanQuot, smoothTransition.one_of_one_le h.le, mul_one,
      show 1 + (1 - u) * u⁻¹ = u⁻¹ by field_simp; ring]
    exact inv_pos.2 hu

/-- The quotient is smooth. -/
theorem contDiff_fanQuot : ContDiff ℝ ∞ fanQuot := by
  have h1 : ContDiff ℝ ∞ fun u : ℝ => u⁻¹ * expNegInvGlue u := by
    simpa using expNegInvGlue.contDiff_polynomial_eval_inv_mul (n := ⊤) Polynomial.X
  have h2 : ContDiff ℝ ∞ fun u : ℝ => u⁻¹ * smoothTransition u := by
    have h := h1.div (expNegInvGlue.contDiff.add (expNegInvGlue.contDiff.comp
      (contDiff_const.sub contDiff_id))) fun u => (smoothTransition.pos_denom u).ne'
    have e : (fun u : ℝ => u⁻¹ * smoothTransition u) =
        (fun u => u⁻¹ * expNegInvGlue u) /
          fun u => expNegInvGlue u + (expNegInvGlue ∘ fun u => 1 - id u) u := funext fun u => by
      simp [smoothTransition, mul_div_assoc]
    rw [e]
    exact h
  exact contDiff_const.add ((contDiff_const.sub contDiff_id).mul h2)

variable (n : ℕ)

/-- The slope of the edges at a vertex which a quarter turn takes to the legs of a spider. -/
def legScale : ℝ :=
  n / (4 * (n + 1))

/-- The slope away from the vertices. -/
def farScale : ℝ :=
  1 / (100 * (stepBound + 1))

/-- The slopes are in `[0, 1/4)`. -/
theorem legScale_mem : legScale n ∈ Ico (0 : ℝ) (1 / 4) := by
  refine ⟨by rw [legScale]; positivity, ?_⟩
  rw [legScale, div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- The slope away from the vertices is in `(0, 1/100]`. -/
theorem farScale_mem : farScale ∈ Ioc (0 : ℝ) (1 / 100) := by
  have := stepBound_spec.1
  refine ⟨by rw [farScale]; positivity, ?_⟩
  rw [farScale, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- The slope at the distance `u` behind a vertex. -/
def nearScale (u : ℝ) : ℝ :=
  legScale n + (farScale - legScale n) * slowStep squashScale (u ^ 2)

/-- Where the slope of a vertex is used: near it. -/
def window (u : ℝ) : ℝ :=
  1 - smoothStep (1 / 25) (9 / 100) (u ^ 2)

/-- The factor of the squashing at the first coordinate `b`. -/
def stretch (b : ℝ) : ℝ :=
  window (b - 1 / 2) * (nearScale n (b - 1 / 2) / fanQuot (b - 1 / 2)) +
    window (-b - 1 / 2) * (nearScale n (-b - 1 / 2) / fanQuot (-b - 1 / 2)) +
    (1 - window (b - 1 / 2) - window (-b - 1 / 2)) * farScale

/-- The factor is smooth. -/
theorem contDiff_stretch : ContDiff ℝ ∞ (stretch n) := by
  have hw : ContDiff ℝ ∞ window :=
    contDiff_const.sub ((contDiff_smoothStep _ _).comp (contDiff_id.pow 2))
  have hn : ContDiff ℝ ∞ fun u => nearScale n u / fanQuot u :=
    (contDiff_const.add (contDiff_const.mul (contDiff_slowStep_comp squashScale_pos
      (contDiff_id.pow 2) fun u => sq_nonneg u))).div contDiff_fanQuot fun u => (fanQuot_pos u).ne'
  have hr : ContDiff ℝ ∞ fun b : ℝ => b - 1 / 2 := contDiff_id.sub contDiff_const
  have hl : ContDiff ℝ ∞ fun b : ℝ => -b - 1 / 2 := contDiff_id.neg.sub contDiff_const
  exact (((hw.comp hr).mul (hn.comp hr)).add ((hw.comp hl).mul (hn.comp hl))).add
    (((contDiff_const.sub (hw.comp hr)).sub (hw.comp hl)).mul contDiff_const)

/-- At one point at most one vertex is near. -/
theorem window_eq_zero_or (b : ℝ) : window (b - 1 / 2) = 0 ∨ window (-b - 1 / 2) = 0 := by
  rcases le_total 0 b with h | h
  · exact Or.inr (sub_eq_zero.2 (smoothStep_of_ge (by norm_num) (by nlinarith)).symm)
  · exact Or.inl (sub_eq_zero.2 (smoothStep_of_ge (by norm_num) (by nlinarith)).symm)

/-- The factor is positive and at most `1/4`. -/
theorem stretch_mem (hn : 0 < n) (b : ℝ) : stretch n b ∈ Ioc (0 : ℝ) (1 / 4) := by
  have hl := legScale_mem n
  have hl0 : 0 < legScale n := by rw [legScale]; positivity
  have hf := farScale_mem
  have hw : ∀ u, window u ∈ Icc (0 : ℝ) 1 := fun u => by
    have h1 := smoothStep_nonneg (1 / 25) (9 / 100) (u ^ 2)
    have h2 := smoothStep_le_one (1 / 25) (9 / 100) (u ^ 2)
    constructor <;> simp only [window] <;> linarith
  have key : ∀ u, 0 < nearScale n u / fanQuot u ∧
      (window u = 0 ∨ nearScale n u / fanQuot u ≤ 1 / 4) := fun u => by
    have h1 := slowStep_nonneg squashScale (u ^ 2)
    have h2 := slowStep_le_one squashScale (u ^ 2)
    have hpos : 0 < nearScale n u ∧ nearScale n u ≤ 1 / 4 := by
      rw [nearScale]
      constructor
      · rcases eq_or_lt_of_le h2 with e | e
        · rw [e]; linarith [hf.1]
        · nlinarith [mul_pos hl0 (sub_pos.2 e), mul_nonneg hf.1.le h1]
      · nlinarith [mul_le_mul_of_nonneg_left hl.2.le (sub_nonneg.2 h2),
          mul_le_mul_of_nonneg_left (show farScale ≤ 1 / 4 by linarith [hf.2]) h1]
    refine ⟨div_pos hpos.1 (fanQuot_pos u), ?_⟩
    rcases le_or_gt u 1 with h | h
    · exact Or.inr ((div_le_self hpos.1.le (one_le_fanQuot h)).trans hpos.2)
    · exact Or.inl (sub_eq_zero.2 (smoothStep_of_ge (by norm_num) (by nlinarith)).symm)
  obtain ⟨ka, ka'⟩ := key (b - 1 / 2)
  obtain ⟨kb, kb'⟩ := key (-b - 1 / 2)
  obtain ⟨wa, wa'⟩ := hw (b - 1 / 2)
  obtain ⟨wb, wb'⟩ := hw (-b - 1 / 2)
  rw [stretch]
  rcases window_eq_zero_or b with h | h <;> rw [h]
  · constructor
    · rcases eq_or_lt_of_le wb with e | e
      · rw [← e]; simp [hf.1]
      · nlinarith [mul_pos e kb, mul_nonneg (sub_nonneg.2 wb') hf.1.le]
    · rcases kb' with e | e
      · rw [e]; simp only [zero_mul, sub_zero, one_mul, zero_add]; linarith [hf.2]
      · nlinarith [mul_le_mul_of_nonneg_left e wb, mul_nonneg (sub_nonneg.2 wb') (by
          linarith [hf.2] : (0 : ℝ) ≤ 1 / 4 - farScale)]
  · constructor
    · rcases eq_or_lt_of_le wa with e | e
      · rw [← e]; simp [hf.1]
      · nlinarith [mul_pos e ka, mul_nonneg (sub_nonneg.2 wa') hf.1.le]
    · rcases ka' with e | e
      · rw [e]; simp only [zero_mul, sub_zero, one_mul, zero_add]; linarith [hf.2]
      · nlinarith [mul_le_mul_of_nonneg_left e wa, mul_nonneg (sub_nonneg.2 wa') (by
          linarith [hf.2] : (0 : ℝ) ≤ 1 / 4 - farScale)]

/-- The second coordinate of the squashing: scaled by the factor for `|t| ≤ 3/2`, unchanged for
`5/2 ≤ |t|`. -/
def squashLine (b t : ℝ) : ℝ :=
  t * (stretch n b +
    (1 - stretch n b) * (smoothStep (3 / 2) (5 / 2) t + smoothStep (3 / 2) (5 / 2) (-t)))

/-- **The squashing.** -/
def squashPlane (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, squashLine n p.1 p.2)

/-- Near the first axis the squashing scales. -/
theorem squashLine_of_abs_le (b : ℝ) {t : ℝ} (ht : |t| ≤ 3 / 2) :
    squashLine n b t = stretch n b * t := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  simp [squashLine, smoothStep_of_le (show (3 : ℝ) / 2 < 5 / 2 by norm_num) h2,
    smoothStep_of_le (show (3 : ℝ) / 2 < 5 / 2 by norm_num) (show -t ≤ 3 / 2 by linarith),
    mul_comm]

/-- Far from the first axis the squashing changes nothing. -/
theorem squashLine_of_le_abs (b : ℝ) {t : ℝ} (ht : 5 / 2 ≤ |t|) : squashLine n b t = t := by
  rcases le_abs.1 ht with h | h
  · simp [squashLine, smoothStep_of_ge (show (3 : ℝ) / 2 < 5 / 2 by norm_num) h,
      smoothStep_of_le (show (3 : ℝ) / 2 < 5 / 2 by norm_num) (show -t ≤ 3 / 2 by linarith)]
  · simp [squashLine, smoothStep_of_ge (show (3 : ℝ) / 2 < 5 / 2 by norm_num) h,
      smoothStep_of_le (show (3 : ℝ) / 2 < 5 / 2 by norm_num) (show t ≤ 3 / 2 by linarith)]

/-- The squashing is smooth. -/
theorem contDiff_squashPlane : ContDiff ℝ ∞ (squashPlane n) := by
  have hs := contDiff_smoothStep (3 / 2 : ℝ) (5 / 2)
  have hm := (contDiff_stretch n).comp (contDiff_fst (E := ℝ) (F := ℝ))
  exact contDiff_fst.prodMk (contDiff_snd.mul (hm.add ((contDiff_const.sub hm).mul
    ((hs.comp contDiff_snd).add (hs.comp contDiff_snd.neg)))))

/-- On every line across the squashing increases. -/
theorem deriv_squashLine_pos (hn : 0 < n) (b t : ℝ) : 0 < deriv (squashLine n b) t := by
  set S := smoothStep (3 / 2 : ℝ) (5 / 2) with hS
  have hd : ∀ x, HasDerivAt S (deriv S x) x := fun x =>
    ((contDiff_smoothStep _ _).differentiable (by simp) x).hasDerivAt
  have h : HasDerivAt (squashLine n b)
      (1 * (stretch n b + (1 - stretch n b) * (S t + S (-t))) +
        t * ((1 - stretch n b) * (deriv S t + deriv S (-t) * -1))) t :=
    (hasDerivAt_id t).mul
      ((((hd t).add ((hd (-t)).comp t (hasDerivAt_id t).neg)).const_mul _).const_add _)
  rw [h.deriv]
  obtain ⟨hm, hm'⟩ := stretch_mem n hn b
  have hz : ∀ x : ℝ, x < 3 / 2 → deriv S x = 0 := fun x hx =>
    deriv_smoothStep_of_lt (by norm_num) hx
  have hnn : ∀ x, 0 ≤ deriv S x := deriv_smoothStep_nonneg (by norm_num)
  have h0 : 0 ≤ t * (deriv S t + deriv S (-t) * -1) := by
    rcases le_or_gt 0 t with ht | ht
    · rw [hz (-t) (by linarith)]
      exact mul_nonneg ht (by simpa using hnn t)
    · rw [hz t (by linarith)]
      exact mul_nonneg_of_nonpos_of_nonpos ht.le (by linarith [hnn (-t)])
  have h1 : 0 ≤ S t + S (-t) := add_nonneg (smoothStep_nonneg _ _ _) (smoothStep_nonneg _ _ _)
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - stretch n b) h0,
    mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - stretch n b) h1]

/-- **The inverse of the squashing.** -/
theorem exists_squashPlane_inverse (hn : 0 < n) :
    ∃ G : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ G ∧ (∀ p, G (squashPlane n p) = p) ∧
      ∀ p, squashPlane n (G p) = p := by
  have hf : ContDiff ℝ ∞ fun p : ℝ × ℝ => squashLine n p.1 p.2 := (contDiff_squashPlane n).snd
  have hsurj : ∀ b, Function.Surjective fun t => squashLine n b t := fun b y => by
    have hc : Continuous fun t => squashLine n b t :=
      hf.continuous.comp (Continuous.prodMk continuous_const continuous_id)
    set M := |y| + 5 / 2 with hM
    have h5 : 5 / 2 ≤ M := by linarith [abs_nonneg y]
    have e1 : squashLine n b (-M) = -M :=
      squashLine_of_le_abs n b (by rw [abs_neg, abs_of_nonneg (by linarith)]; exact h5)
    have e2 : squashLine n b M = M :=
      squashLine_of_le_abs n b (by rw [abs_of_nonneg (by linarith)]; exact h5)
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (a := -M) (b := M) (by linarith) hc.continuousOn
      (show y ∈ Icc (squashLine n b (-M)) (squashLine n b M) by
        rw [e1, e2]
        exact ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩)
    exact ⟨t, ht⟩
  obtain ⟨g, hg, hgl, hgr⟩ := Real.exists_contDiff_fibrewise_inverse hf
    (fun b t => deriv_squashLine_pos n hn b t) hsurj
  exact ⟨fun p => (p.1, g p), contDiff_fst.prodMk hg,
    fun p => Prod.ext rfl (hgl p.1 p.2), fun p => Prod.ext rfl (hgr p.1 p.2)⟩

/-! ### The twist -/

/-- The amount of a twist at the squared distance `x` from its centre. -/
def twistAngle (a x : ℝ) : ℝ :=
  a * (1 - slowStep twistScale x)

/-- The twist around `(c, 0)` by the angle `a` at the centre, which is the identity outside a
small disc. -/
def twistAt (c a : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (c + ((p.1 - c) * cos (twistAngle a ((p.1 - c) ^ 2 + p.2 ^ 2)) -
      p.2 * sin (twistAngle a ((p.1 - c) ^ 2 + p.2 ^ 2))),
    (p.1 - c) * sin (twistAngle a ((p.1 - c) ^ 2 + p.2 ^ 2)) +
      p.2 * cos (twistAngle a ((p.1 - c) ^ 2 + p.2 ^ 2)))

/-- A twist keeps the distance from its centre. -/
theorem sq_dist_twistAt (c a : ℝ) (p : ℝ × ℝ) :
    ((twistAt c a p).1 - c) ^ 2 + (twistAt c a p).2 ^ 2 = (p.1 - c) ^ 2 + p.2 ^ 2 := by
  have h := sin_sq_add_cos_sq (twistAngle a ((p.1 - c) ^ 2 + p.2 ^ 2))
  simp only [twistAt, add_sub_cancel_left]
  linear_combination ((p.1 - c) ^ 2 + p.2 ^ 2) * h

/-- **The opposite twist is the inverse.** -/
theorem twistAt_neg (c a : ℝ) (p : ℝ × ℝ) : twistAt c (-a) (twistAt c a p) = p := by
  have hd := sq_dist_twistAt c a p
  have h := sin_sq_add_cos_sq (twistAngle a ((p.1 - c) ^ 2 + p.2 ^ 2))
  conv_lhs => unfold twistAt
  simp only [twistAt] at hd
  rw [hd]
  simp only [twistAngle, neg_mul, cos_neg, sin_neg] at h ⊢
  refine Prod.ext ?_ ?_
  · linear_combination (p.1 - c) * h
  · linear_combination p.2 * h

/-- Outside its disc a twist changes nothing. -/
theorem twistAt_of_ge {c a : ℝ} {p : ℝ × ℝ} (h : squashScale ≤ (p.1 - c) ^ 2 + p.2 ^ 2) :
    twistAt c a p = p := by
  simp [twistAt, twistAngle, twistScale, slowStep_scaleBelow_of_ge squashScale_pos h]

/-- Twists depend smoothly on the angle and the point. -/
theorem contDiff_twistAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ)
    {a : E → ℝ} {p : E → ℝ × ℝ} (ha : ContDiff ℝ ∞ a) (hp : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ fun e => twistAt c (a e) (p e) := by
  have hx : ContDiff ℝ ∞ fun e => (p e).1 - c := hp.fst.sub contDiff_const
  have hang : ContDiff ℝ ∞ fun e => twistAngle (a e) (((p e).1 - c) ^ 2 + (p e).2 ^ 2) :=
    ha.mul (contDiff_const.sub (contDiff_slowStep_comp twistScale_pos
      ((hx.pow 2).add (hp.snd.pow 2)) fun e => by positivity))
  exact (contDiff_const.add ((hx.mul hang.cos).sub (hp.snd.mul hang.sin))).prodMk
    ((hx.mul hang.sin).add (hp.snd.mul hang.cos))

/-- **The two twists**, by the amount `s`: the quarter turns that take the directions out of the
vertices `(1/2, 0)` and `(-1/2, 0)` along the first axis to the direction downwards. -/
def twistPlane (s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  twistAt (1 / 2) (-(s * (π / 2))) (twistAt (-1 / 2) (s * (π / 2)) p)

/-- No twist. -/
theorem twistPlane_zero (p : ℝ × ℝ) : twistPlane 0 p = p := by
  simp [twistPlane, twistAt, twistAngle]

/-- The twists depend smoothly on the amount and the point. -/
theorem contDiff_twistPlane {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : E → ℝ} {p : E → ℝ × ℝ} (hs : ContDiff ℝ ∞ s) (hp : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ fun e => twistPlane (s e) (p e) :=
  contDiff_twistAt _ (hs.mul contDiff_const).neg
    (contDiff_twistAt _ (hs.mul contDiff_const) hp)

/-- The inverse of the twists. -/
def untwistPlane (s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  twistAt (-1 / 2) (-(s * (π / 2))) (twistAt (1 / 2) (s * (π / 2)) p)

/-- The twists are undone. -/
theorem untwistPlane_twistPlane (s : ℝ) (p : ℝ × ℝ) : untwistPlane s (twistPlane s p) = p := by
  rw [untwistPlane, twistPlane]
  conv_lhs => arg 3; arg 2; rw [← neg_neg (s * (π / 2))]
  rw [twistAt_neg, twistAt_neg]

/-- The twists undo. -/
theorem twistPlane_untwistPlane (s : ℝ) (p : ℝ × ℝ) : twistPlane s (untwistPlane s p) = p := by
  rw [untwistPlane, twistPlane]
  conv_lhs => arg 3; arg 2; rw [← neg_neg (s * (π / 2))]
  rw [twistAt_neg, twistAt_neg]

/-- Away from both vertices the twists change nothing. -/
theorem twistPlane_of_ge (s : ℝ) {p : ℝ × ℝ} (h1 : squashScale ≤ (p.1 - 1 / 2) ^ 2 + p.2 ^ 2)
    (h2 : squashScale ≤ (p.1 + 1 / 2) ^ 2 + p.2 ^ 2) : twistPlane s p = p := by
  have e : twistAt (-1 / 2) (s * (π / 2)) p = p :=
    twistAt_of_ge (by rwa [show p.1 - -1 / 2 = p.1 + 1 / 2 by ring])
  rw [twistPlane, e, twistAt_of_ge h1]

end Skein.SLnCounit

end
