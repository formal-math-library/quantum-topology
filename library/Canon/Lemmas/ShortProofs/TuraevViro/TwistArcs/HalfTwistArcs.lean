/-
Three arcs of the standard pair of pants, carried into each other by a half twist.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.TwistArcs.HalfTwistIsotopy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The arcs of the braiding

The segment from `1` to `1 / 3`, its image under the half twist with sloping ends and the image
of that one are smooth regular arcs of the standard pair of pants which leave the circles
transversally, meet only in common ends and leave those in distinct directions.  So they fulfil
the hypotheses of the straightening in lenses.

## Main definitions

* `ShortProofs.TuraevViroExtended.braidArc`: the three arcs.

## Main results

* `ShortProofs.TuraevViroExtended.braidArc_meet`: they meet only in common ends, at angles.
* `ShortProofs.TuraevViroExtended.hasDerivAt_braidArc_start`, `hasDerivAt_braidArc_end`: the
  tangents at the ends.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace ShortProofs.TuraevViroExtended

/-- The real part of the point that a rotation by `θ` gives. -/
theorem exp_mul_re (θ : ℝ) (z : ℂ) :
    (Complex.exp ((θ : ℂ) * Complex.I) * z).re = Real.cos θ * z.re - Real.sin θ * z.im := by
  simp [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The imaginary part of the point that a rotation by `θ` gives. -/
theorem exp_mul_im (θ : ℝ) (z : ℂ) :
    (Complex.exp ((θ : ℂ) * Complex.I) * z).im = Real.sin θ * z.re + Real.cos θ * z.im := by
  simp [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

/-- Outside the radius `7 / 16` the half twist is the waist twist. -/
theorem slopingHalfTwist_of_le {z : ℂ} (h : 7 / 16 ≤ ‖z‖) :
    slopingHalfTwist z = Complex.exp ((waistSlope (‖z‖ ^ 2) : ℂ) * Complex.I) * z := by
  have hleg : ∀ c : ℂ, ‖c‖ = 1 / 4 → planeTwist c ((1 : ℝ) • legSlope) z = z := fun c hc =>
    legTwist_of_le 1 (by linarith [norm_le_norm_add_norm_sub' z c])
  change planeTwist 0 _ _ = _
  rw [hleg _ (by norm_num), hleg _ (by norm_num),
    planeTwist_of_eq (θ := waistSlope (‖z‖ ^ 2)) (by simp)]
  simp

/-- Near the legs the half twist turns about the leg and moves it to the other one. -/
theorem slopingHalfTwist_leg {c u : ℂ} (hc : c = 1 / 4 ∨ c = -(1 / 4)) (hu : ‖u‖ ≤ 5 / 32) :
    slopingHalfTwist (c + u) =
      -c - Complex.exp ((legSlope (‖u‖ ^ 2) : ℂ) * Complex.I) * u := by
  set e := Complex.exp ((legSlope (‖u‖ ^ 2) : ℂ) * Complex.I) with he
  have hcn : ‖c‖ = 1 / 4 := by rcases hc with rfl | rfl <;> norm_num
  have hle : ∀ v : ℂ, ‖v‖ = ‖u‖ →
      planeTwist (-c) ((1 : ℝ) • legSlope) (c + v) = c + v := fun v hv => by
    refine legTwist_of_le 1 ?_
    have h2 : ‖c + c‖ = 1 / 2 := by rw [← two_mul, norm_mul, hcn]; norm_num
    have h3 : ‖c + v - -c - v‖ ≤ ‖c + v - -c‖ + ‖v‖ := norm_sub_le _ _
    rw [show c + v - -c - v = c + c by ring] at h3
    linarith
  have hleg : planeTwist c ((1 : ℝ) • legSlope) (c + u) = c + e * u := by
    rw [planeTwist_of_eq (θ := legSlope (‖u‖ ^ 2)) (by simp), add_sub_cancel_left]
  have heu : ‖e * u‖ = ‖u‖ := by rw [norm_mul, he, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hboth : planeTwist (1 / 4) ((1 : ℝ) • legSlope)
      (planeTwist (-(1 / 4)) ((1 : ℝ) • legSlope) (c + u)) = c + e * u := by
    rcases hc with rfl | rfl
    · rw [hle u rfl, hleg]
    · rw [hleg]
      simpa using hle _ heu
  change planeTwist 0 _ _ = _
  rw [hboth, planeTwist_of_eq (θ := -Real.pi) (by
    simp only [one_smul, sub_zero]
    exact waistSlope_of_le (by nlinarith [norm_add_le c (e * u), norm_nonneg (c + e * u)]))]
  simp [Complex.exp_neg]
  ring

/-- The arc number `k`: the segment from `1` to `1 / 3` moved `k` times by the half twist. -/
def braidArc (k : Fin 3) (t : ℝ) : ℂ :=
  (⇑slopingHalfTwist)^[(k : ℕ)] ((1 - 2 / 3 * t : ℝ) : ℂ)

/-- The arc number `0` is the segment. -/
theorem braidArc_zero (t : ℝ) : braidArc 0 t = ((1 - 2 / 3 * t : ℝ) : ℂ) := rfl

/-- The arc number `1` is the image of the segment. -/
theorem braidArc_one (t : ℝ) : braidArc 1 t = slopingHalfTwist (braidArc 0 t) := rfl

/-- The arc number `2` is the image of the arc number `1`. -/
theorem braidArc_two (t : ℝ) : braidArc 2 t = slopingHalfTwist (braidArc 1 t) := rfl

/-- Near the outer circle the iterates of the half twist are rotations. -/
theorem iterate_slopingHalfTwist_of_le (n : ℕ) {x : ℝ} (h : 7 / 16 ≤ x) :
    (⇑slopingHalfTwist)^[n] (x : ℂ) =
      Complex.exp (((n * waistSlope (x ^ 2) : ℝ) : ℂ) * Complex.I) * x := by
  have hx : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih,
      slopingHalfTwist_of_le
        (by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hx]; exact h),
      norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hx, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring

/-- Near the circle about `1 / 4` the iterates turn about the legs in turn. -/
theorem iterate_slopingHalfTwist_leg (n : ℕ) {r : ℝ} (h : |r| ≤ 5 / 32) :
    (⇑slopingHalfTwist)^[n] ((1 / 4 : ℂ) + r) =
      (-1) ^ n * (1 / 4 + Complex.exp (((n * legSlope (r ^ 2) : ℝ) : ℂ) * Complex.I) * r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : ‖(-1 : ℂ) ^ n *
        (Complex.exp (((n * legSlope (r ^ 2) : ℝ) : ℂ) * Complex.I) * r)‖ = |r| := by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_mul,
        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [Function.iterate_succ_apply', ih, mul_add, slopingHalfTwist_leg ?_ (hn.trans_le h), hn,
      sq_abs, show (((n + 1 : ℕ) * legSlope (r ^ 2) : ℝ) : ℂ) * Complex.I =
        (legSlope (r ^ 2) : ℂ) * Complex.I + ((n * legSlope (r ^ 2) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.exp_add]
    · ring
    · rcases neg_one_pow_eq_or ℂ n with e | e <;> simp [e]

/-- Between its ends the waist angle is above `-π` and below `0`. -/
theorem waistSlope_mem {t : ℝ} (h1 : (13 / 32) ^ 2 < t) (h2 : t < 1) :
    -Real.pi < waistSlope t ∧ waistSlope t < 0 := by
  have hd : (0 : ℝ) < 1 - (13 / 32) ^ 2 := by norm_num
  have h := ramp_mem (a := (13 / 32) ^ 2) (b := 1) (t := t) (div_pos (by linarith) hd)
  have hl : (t - (13 / 32) ^ 2) / (1 - (13 / 32) ^ 2) < 1 := by rw [div_lt_one hd]; linarith
  unfold waistSlope
  constructor <;> nlinarith [h.1, h.2.trans_lt hl, Real.pi_pos]

/-- Up to the radius `7 / 16` the waist angle exceeds `-π` by at most `1 / 10`. -/
theorem waistSlope_small {t : ℝ} (h : t ≤ (7 / 16) ^ 2) :
    0 ≤ waistSlope t + Real.pi ∧ waistSlope t + Real.pi ≤ 1 / 10 := by
  have hl : max 0 ((t - (13 / 32) ^ 2) / (1 - (13 / 32) ^ 2)) ≤ 27 / 855 :=
    max_le (by norm_num) (by rw [div_le_iff₀ (by norm_num)]; norm_num at h ⊢; linarith)
  have hr := ramp_le (a := (13 / 32) ^ 2) (b := 1) (t := t)
  unfold waistSlope
  constructor <;> nlinarith [hr.1, hr.2.trans hl, Real.pi_pos, Real.pi_lt_d2]

/-- Between its ends the leg angle is positive and below `π`. -/
theorem legSlope_mem {t : ℝ} (h1 : 1 / 144 < t) (h2 : t < 9 / 256) :
    0 < legSlope t ∧ legSlope t < Real.pi := by
  have hd : (1 / 144 : ℝ) - 9 / 256 < 0 := by norm_num
  have h := ramp_mem (a := 9 / 256) (b := 1 / 144) (t := t)
    (div_pos_of_neg_of_neg (by linarith) hd)
  have hl : (t - 9 / 256) / (1 / 144 - 9 / 256) < 1 := by rw [div_lt_one_of_neg hd]; linarith
  unfold legSlope
  constructor <;> nlinarith [h.1, h.2.trans_lt hl, Real.pi_pos]

/-- From the radius `5 / 32` on the leg angle is at most `2π / 5`. -/
theorem legSlope_small {t : ℝ} (h : (5 / 32) ^ 2 ≤ t) :
    0 ≤ legSlope t ∧ legSlope t ≤ 2 / 5 * Real.pi := by
  have hl : max 0 ((t - 9 / 256) / (1 / 144 - 9 / 256)) ≤ 2 / 5 :=
    max_le (by norm_num) (by rw [div_le_iff_of_neg (by norm_num)]; norm_num at h ⊢; linarith)
  have hr := ramp_le (a := 9 / 256) (b := 1 / 144) (t := t)
  unfold legSlope
  constructor <;> nlinarith [hr.1, hr.2.trans hl, Real.pi_pos]

/-- The middle of the segment goes left of the origin, and lower than the leg there. -/
theorem slopingHalfTwist_middle {r : ℝ} (h1 : 5 / 32 < r) (h2 : r < 3 / 16) :
    ∃ y : ℂ, slopingHalfTwist ((1 / 4 : ℂ) + r) = -y ∧
      1 / 4 < y.re ∧ 0 < y.im ∧ ‖y‖ < 7 / 16 ∧ r ≤ ‖y - 1 / 4‖ := by
  obtain ⟨hG0, hG1⟩ := legSlope_mem (t := r ^ 2) (by nlinarith) (by nlinarith)
  obtain ⟨-, hG2⟩ := legSlope_small (t := r ^ 2) (by nlinarith)
  set G := legSlope (r ^ 2) with hG
  have hpi := Real.pi_pos
  have hcos : 1 / 5 ≤ Real.cos G := by
    have hb := Real.one_sub_mul_le_cos hG0.le (by linarith : G ≤ Real.pi / 2)
    have : 2 / Real.pi * G ≤ 4 / 5 := by rw [div_mul_eq_mul_div, div_le_iff₀ hpi]; linarith
    linarith
  have hsin : 0 < Real.sin G := Real.sin_pos_of_pos_of_lt_pi hG0 hG1
  have hnr : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  set w := (1 / 4 : ℂ) + Complex.exp ((G : ℂ) * Complex.I) * r with hw
  have hwre : w.re = 1 / 4 + Real.cos G * r := by
    rw [hw, Complex.add_re, exp_mul_re]; simp
  have hwim : w.im = Real.sin G * r := by
    rw [hw, Complex.add_im, exp_mul_im]; simp
  have hwn : ‖w - 1 / 4‖ = r := by
    rw [hw, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hnr]
  have hwlt : ‖w‖ < 7 / 16 := by
    have := norm_le_norm_add_norm_sub' w (1 / 4)
    rw [hwn, show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num] at this
    linarith
  obtain ⟨hθ0, hθ1⟩ := waistSlope_small (t := ‖w‖ ^ 2) (by nlinarith [norm_nonneg w])
  set θ := waistSlope (‖w‖ ^ 2) + Real.pi with hθ
  set y := Complex.exp ((θ : ℂ) * Complex.I) * w with hy
  have hny : ‖y‖ = ‖w‖ := by rw [hy, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hleft : planeTwist (-(1 / 4)) ((1 : ℝ) • legSlope) ((1 / 4 : ℂ) + r) = 1 / 4 + r :=
    legTwist_of_le 1 (by
      have := (le_abs_self _).trans (Complex.abs_re_le_norm ((1 / 4 : ℂ) + r - -(1 / 4)))
      simp at this ⊢
      linarith)
  refine ⟨y, ?_, ?_, ?_, hny.trans_lt hwlt, ?_⟩
  · change planeTwist 0 _ _ = _
    rw [hleft, planeTwist_of_eq (c := (1 / 4 : ℂ)) (θ := G)
      (by rw [add_sub_cancel_left, hnr, one_smul]), add_sub_cancel_left, ← hw,
      planeTwist_of_eq (θ := waistSlope (‖w‖ ^ 2)) (by simp), hy, hθ]
    simp [add_mul, Complex.exp_add]
  · have hs1 : Real.sin θ ≤ 1 / 10 := (Real.sin_le hθ0).trans hθ1
    have hc1 : 199 / 200 ≤ Real.cos θ := by
      nlinarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
    have a1 : 9 / 32 ≤ w.re := by
      rw [hwre]; nlinarith [mul_le_mul hcos h1.le (by norm_num) (by linarith)]
    have a2 : 199 / 200 * (9 / 32) ≤ Real.cos θ * w.re :=
      mul_le_mul hc1 a1 (by norm_num) (by linarith)
    have a3 : Real.sin θ * w.im ≤ 1 / 10 * (3 / 16) :=
      mul_le_mul hs1 (by rw [hwim]; nlinarith [Real.sin_le_one G])
        (by rw [hwim]; positivity) (by norm_num)
    rw [hy, exp_mul_re]
    linarith
  · have hs0 : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_gt_three])
    have hc0 : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_gt_three]⟩
    have a0 : 0 < w.im := by rw [hwim]; positivity
    have a1 : 0 ≤ w.re := by rw [hwre]; nlinarith
    rw [hy, exp_mul_im]
    positivity
  · -- turning about the origin away from the leg makes the distance to it no smaller
    have hle : y.re ≤ w.re := by
      have hs0 : 0 ≤ Real.sin θ :=
        Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_gt_three])
      have a0 : 0 ≤ w.im := by rw [hwim]; positivity
      have a1 : 0 ≤ w.re := by rw [hwre]; nlinarith
      rw [hy, exp_mul_re]
      nlinarith [mul_nonneg hs0 a0, mul_le_of_le_one_left a1 (Real.cos_le_one θ)]
    have hsq : ∀ z : ℂ, ‖z - 1 / 4‖ ^ 2 = ‖z‖ ^ 2 - z.re / 2 + 1 / 16 := fun z => by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp
      ring
    have := hsq y
    have hw2 := hsq w
    rw [hwn] at hw2
    rw [hny] at this
    nlinarith [norm_nonneg (y - 1 / 4)]

/-- A point just above the segment and right of the leg goes above the real axis. -/
theorem slopingHalfTwist_neg_im {y : ℂ} (hre : 1 / 4 < y.re) (him : 0 < y.im)
    (hlt : ‖y‖ < 7 / 16) (hfar : 5 / 32 ≤ ‖y - 1 / 4‖) :
    0 < (slopingHalfTwist (-y)).im := by
  have hpi := Real.pi_pos
  obtain ⟨hH0, hH1⟩ := legSlope_small (t := ‖y - 1 / 4‖ ^ 2) (by nlinarith)
  set H := legSlope (‖y - 1 / 4‖ ^ 2) with hH
  set u := (1 / 4 : ℂ) + Complex.exp ((H : ℂ) * Complex.I) * (y - 1 / 4) with hu
  have huim : 0 < u.im := by
    have a1 := Real.sin_nonneg_of_nonneg_of_le_pi hH0 (by linarith)
    have a2 : 0 < Real.cos H := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    rw [hu, Complex.add_im, exp_mul_im]
    simp
    exact add_pos_of_nonneg_of_pos (mul_nonneg a1 (by linarith)) (mul_pos a2 him)
  have hub : ‖u‖ < 7 / 16 ∧ 0 ≤ u.re := by
    rcases le_or_gt (3 / 16) ‖y - 1 / 4‖ with hb | hb
    · have hH2 : H = 0 := legSlope_of_ge (by nlinarith)
      rw [show u = y by simp [hu, hH2]]
      exact ⟨hlt, by linarith⟩
    · have hun : ‖u - 1 / 4‖ < 3 / 16 := by
        rw [hu, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]; exact hb
      have h3 := norm_le_norm_add_norm_sub' u (1 / 4)
      rw [show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num] at h3
      have h4 := (neg_le_abs _).trans (Complex.abs_re_le_norm (u - 1 / 4))
      simp at h4 hun
      exact ⟨by linarith, by linarith⟩
  obtain ⟨hφ0, hφ1⟩ := waistSlope_small (t := ‖u‖ ^ 2) (by nlinarith [norm_nonneg u])
  have hright : planeTwist (1 / 4) ((1 : ℝ) • legSlope) (-u) = -u :=
    legTwist_of_le 1 (by
      have := (neg_le_abs _).trans (Complex.abs_re_le_norm (-u - 1 / 4))
      simp at this ⊢
      linarith [hub.2])
  have he2 : slopingHalfTwist (-y) =
      Complex.exp (((waistSlope (‖u‖ ^ 2) + Real.pi : ℝ) : ℂ) * Complex.I) * u := by
    change planeTwist 0 _ _ = _
    have h0 : planeTwist (-(1 / 4)) ((1 : ℝ) • legSlope) (-y) = -u := by
      rw [planeTwist_of_eq (θ := H) (by
        rw [one_smul, show -y - -(1 / 4) = -(y - 1 / 4) by ring, norm_neg]), hu]
      ring
    rw [h0, hright, planeTwist_of_eq (θ := waistSlope (‖u‖ ^ 2)) (by simp)]
    simp [add_mul, Complex.exp_add]
  have a1 : 0 < Real.cos (waistSlope (‖u‖ ^ 2) + Real.pi) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have a2 := Real.sin_nonneg_of_nonneg_of_le_pi hφ0 (by linarith [Real.pi_gt_three])
  rw [he2, exp_mul_im]
  exact add_pos_of_nonneg_of_pos (mul_nonneg a2 hub.2) (mul_pos a1 huim)

/-- The segment meets its image only at `1`. -/
theorem eq_of_slopingHalfTwist_eq {x x' : ℝ} (hx : x ∈ Icc (1 / 3) 1)
    (hx' : x' ∈ Icc (1 / 3) 1) (h : slopingHalfTwist (x' : ℂ) = x) : x = 1 ∧ x' = 1 := by
  have hre : (slopingHalfTwist (x' : ℂ)).re = x := by rw [h, Complex.ofReal_re]
  rcases le_or_gt (7 / 16) x' with hb | hb
  · have e := iterate_slopingHalfTwist_of_le 1 hb
    rw [Function.iterate_one, h, Nat.cast_one, one_mul] at e
    have hxx : x = x' := by
      have := congrArg norm e
      rwa [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hx.1]), Real.norm_of_nonneg (by linarith)] at this
    subst hxx
    refine ⟨?_, ?_⟩ <;> by_contra hne <;>
    · obtain ⟨ha, hb'⟩ := waistSlope_mem (t := x ^ 2) (by nlinarith)
        (by nlinarith [lt_of_le_of_ne hx.2 hne])
      have hc : Real.cos (waistSlope (x ^ 2)) < 1 :=
        lt_of_le_of_ne (Real.cos_le_one _) fun hc => hb'.ne
          ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).1 hc)
      have := congrArg Complex.re e
      simp [Complex.exp_ofReal_mul_I_re] at this
      nlinarith
  · obtain ⟨r, rfl⟩ : ∃ r, x' = 1 / 4 + r := ⟨x' - 1 / 4, by ring⟩
    rw [show ((1 / 4 + r : ℝ) : ℂ) = (1 / 4 : ℂ) + r by push_cast; ring] at hre
    rcases le_or_gt r (5 / 32) with hr | hr
    · have e := iterate_slopingHalfTwist_leg 1 (r := r)
        (abs_le.2 ⟨by linarith [hx'.1], hr⟩)
      rw [Function.iterate_one] at e
      rw [e] at hre
      simp [Complex.exp_ofReal_mul_I_re] at hre
      nlinarith [Real.neg_one_le_cos (legSlope (r ^ 2)), hx.1, hx'.1]
    · obtain ⟨y, hy, hy0, -⟩ := slopingHalfTwist_middle hr (by linarith)
      rw [hy, Complex.neg_re] at hre
      linarith [hx.1]

/-- The segment meets its second image only at the two common ends. -/
theorem eq_of_slopingHalfTwist_sq_eq {x x' : ℝ} (hx : x ∈ Icc (1 / 3) 1)
    (hx' : x' ∈ Icc (1 / 3) 1) (h : slopingHalfTwist (slopingHalfTwist (x' : ℂ)) = x) :
    x = x' ∧ (x' = 1 ∨ x' = 1 / 3) := by
  have h2 : (⇑slopingHalfTwist)^[2] (x' : ℂ) = x := h
  rcases le_or_gt (7 / 16) x' with hb | hb
  · rw [iterate_slopingHalfTwist_of_le 2 hb] at h2
    have hxx : x' = x := by
      have := congrArg norm h2
      rwa [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith [hx.1])] at this
    subst hxx
    refine ⟨rfl, .inl ?_⟩
    by_contra hne
    obtain ⟨ha, hb'⟩ := waistSlope_mem (t := x' ^ 2) (by nlinarith)
      (by nlinarith [lt_of_le_of_ne hx.2 hne])
    have hc : Real.cos (2 * waistSlope (x' ^ 2)) < 1 :=
      lt_of_le_of_ne (Real.cos_le_one _) fun hc => by
        linarith [(Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).1 hc]
    have := congrArg Complex.re h2
    rw [exp_mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Nat.cast_ofNat]
      at this
    nlinarith
  · obtain ⟨r, rfl⟩ : ∃ r, x' = 1 / 4 + r := ⟨x' - 1 / 4, by ring⟩
    rw [show ((1 / 4 + r : ℝ) : ℂ) = (1 / 4 : ℂ) + r by push_cast; ring] at h2
    rcases le_or_gt r (5 / 32) with hr | hr
    · have hr0 : 1 / 12 ≤ r := by linarith [hx'.1]
      rw [iterate_slopingHalfTwist_leg 2 (abs_le.2 ⟨by linarith, hr⟩)] at h2
      have him := congrArg Complex.im h2
      have hre := congrArg Complex.re h2
      rw [show (-1 : ℂ) ^ 2 = 1 by norm_num, one_mul, Complex.add_im, exp_mul_im] at him
      rw [show (-1 : ℂ) ^ 2 = 1 by norm_num, one_mul, Complex.add_re, exp_mul_re] at hre
      simp at him hre
      have hsin : Real.sin (2 * legSlope (r ^ 2)) = 0 := by
        rcases him with him | him
        · exact him
        · linarith
      rcases Real.sin_eq_zero_iff_cos_eq.1 hsin with hc | hc <;> rw [hc] at hre
      · rcases eq_or_lt_of_le hr0 with hr1 | hr1
        · subst hr1
          norm_num at hre ⊢
          exact hre.symm
        · obtain ⟨hg0, hg1⟩ := legSlope_mem (t := r ^ 2) (by nlinarith) (by nlinarith)
          linarith [(Real.cos_eq_one_iff_of_lt_of_lt (x := 2 * legSlope (r ^ 2)) (by linarith)
            (by linarith)).1 hc]
      · linarith [hx.1]
    · obtain ⟨y, hy, hy0, hy1, hy2, hy3⟩ := slopingHalfTwist_middle hr (by linarith)
      have := slopingHalfTwist_neg_im hy0 hy1 hy2 (hr.le.trans hy3)
      rw [← hy, show slopingHalfTwist (slopingHalfTwist ((1 / 4 : ℂ) + r)) = (x : ℂ) from h2,
        Complex.ofReal_im] at this
      exact absurd this (lt_irrefl 0)

/-- The parameter of the segment runs from `1` down to `1 / 3`. -/
theorem segmentPoint_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    1 - 2 / 3 * t ∈ Icc (1 / 3 : ℝ) 1 :=
  ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- The arcs are smooth. -/
theorem contDiff_braidArc (k : Fin 3) : ContDiff ℝ ∞ (braidArc k) := by
  unfold braidArc
  generalize (k : ℕ) = n
  induction n with
  | zero =>
    exact Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact isOrientedDiffeo_slopingHalfTwist.contDiff.comp ih

/-- The arcs are regular. -/
theorem deriv_braidArc_ne_zero (k : Fin 3) (t : ℝ) : deriv (braidArc k) t ≠ 0 := by
  unfold braidArc
  generalize (k : ℕ) = n
  suffices ∃ v ≠ 0, HasDerivAt
      (fun t : ℝ => (⇑slopingHalfTwist)^[n] ((1 - 2 / 3 * t : ℝ) : ℂ)) v t by
    obtain ⟨v, hv, hd⟩ := this
    rwa [hd.deriv]
  induction n with
  | zero =>
    refine ⟨((-(2 / 3) : ℝ) : ℂ), by simp, ?_⟩
    exact (by simpa using ((hasDerivAt_id t).const_mul (2 / 3 : ℝ)).const_sub 1 :
      HasDerivAt (fun t : ℝ => 1 - 2 / 3 * t) (-(2 / 3)) t).ofReal_comp
  | succ n ih =>
    obtain ⟨v, hv, hd⟩ := ih
    simp only [Function.iterate_succ_apply']
    have hq := isOrientedDiffeo_slopingHalfTwist
    refine ⟨_, fun h0 => hv ?_,
      (hq.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hd⟩
    exact (LinearMap.equivOfDetNeZero _ (hq.det_pos _).ne').injective
      (show _ = _ by simpa using h0)

/-- The tangents at the outer circle: their slopes are distinct multiples of one number. -/
theorem hasDerivAt_braidArc_start (k : Fin 3) :
    HasDerivAt (braidArc k)
      (-(2 / 3) * (1 + (k : ℕ) * ((2 * Real.pi / (1 - (13 / 32) ^ 2) : ℝ) : ℂ) * Complex.I)) 0 := by
  have hx : HasDerivAt (fun t : ℝ => 1 - 2 / 3 * t) (-(2 / 3)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 / 3 : ℝ)).const_sub 1
  have e1 : (1 - 2 / 3 * (0 : ℝ)) ^ 2 = 1 := by norm_num
  have hF : HasDerivAt waistSlope (Real.pi / (1 - (13 / 32) ^ 2)) ((1 - 2 / 3 * (0 : ℝ)) ^ 2) := by
    rw [e1]
    exact (((hasDerivAt_ramp (by norm_num)).const_sub 1).const_mul (-Real.pi)).congr_deriv
      (by ring)
  have h := (((hF.comp 0 (hx.fun_pow 2)).const_mul ((k : ℕ) : ℝ)).ofReal_comp.mul_const
    Complex.I).cexp.fun_mul hx.ofReal_comp
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp [waistSlope_one]
    ring
  · have : ∀ᶠ t : ℝ in 𝓝 0, 7 / 16 ≤ 1 - 2 / 3 * t :=
      hx.continuousAt.eventually (Ici_mem_nhds (by norm_num))
    filter_upwards [this] with t ht
    rw [braidArc, iterate_slopingHalfTwist_of_le _ ht]
    simp

/-- The tangents at the inner circles: their slopes are distinct multiples of one number. -/
theorem hasDerivAt_braidArc_end (k : Fin 3) :
    HasDerivAt (braidArc k) (-(2 / 3) *
      (1 + (k : ℕ) * ((2 / 144 * Real.pi / (1 / 144 - 9 / 256) : ℝ) : ℂ) * Complex.I)) 1 := by
  have hx : HasDerivAt (fun t : ℝ => 3 / 4 - 2 / 3 * t) (-(2 / 3)) 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).const_mul (2 / 3 : ℝ)).const_sub (3 / 4)
  have e1 : (3 / 4 - 2 / 3 * (1 : ℝ)) ^ 2 = 1 / 144 := by norm_num
  have hG : HasDerivAt legSlope (Real.pi / (1 / 144 - 9 / 256))
      ((3 / 4 - 2 / 3 * (1 : ℝ)) ^ 2) := by
    rw [e1]
    exact ((hasDerivAt_ramp (by norm_num)).const_mul Real.pi).congr_deriv (by ring)
  have h := (((((hG.comp 1 (hx.fun_pow 2)).const_mul ((k : ℕ) : ℝ)).ofReal_comp.mul_const
    Complex.I).cexp.fun_mul hx.ofReal_comp).const_add (1 / 4 : ℂ)).const_mul
      ((-1 : ℂ) ^ (k : ℕ))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [Function.comp_apply, e1, legSlope_inner]
    rw [show ((((k : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I = (k : ℕ) * (Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    push_cast
    rcases neg_one_pow_eq_or ℂ (k : ℕ) with e | e <;> rw [e] <;> ring
  · have : ∀ᶠ t : ℝ in 𝓝 1, |3 / 4 - 2 / 3 * t| ≤ 5 / 32 :=
      hx.continuousAt.abs.eventually (Iic_mem_nhds (by norm_num))
    filter_upwards [this] with t ht
    rw [braidArc, show ((1 - 2 / 3 * t : ℝ) : ℂ) = 1 / 4 + ((3 / 4 - 2 / 3 * t : ℝ) : ℂ) by
      push_cast; ring, iterate_slopingHalfTwist_leg _ ht]
    simp

/-- The arcs start at `1`. -/
theorem braidArc_start (k : Fin 3) : braidArc k 0 = 1 := by
  rw [braidArc, iterate_slopingHalfTwist_of_le _ (by norm_num)]
  simp [waistSlope_one]

/-- The arcs end on the inner circles, at the translates of `1 / 3`. -/
theorem braidArc_end (k : Fin 3) : braidArc k 1 = (-1) ^ (k : ℕ) * (1 / 4) + 1 / 12 := by
  rw [braidArc, show ((1 - 2 / 3 * 1 : ℝ) : ℂ) = 1 / 4 + ((1 / 12 : ℝ) : ℂ) by push_cast; ring,
    iterate_slopingHalfTwist_leg _ (by norm_num [abs_of_pos]),
    show ((1 : ℝ) / 12) ^ 2 = 1 / 144 by norm_num, legSlope_inner,
    show (((k : ℕ) * Real.pi : ℝ) : ℂ) * Complex.I = (k : ℕ) * (Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  rcases neg_one_pow_eq_or ℂ (k : ℕ) with e | e <;> rw [e] <;> push_cast <;> ring

/-- Between its ends an arc runs inside the pair of pants. -/
theorem braidArc_mem_interior (k : Fin 3) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    braidArc k t ∈ interior (pantsAt (1 / 4)) := by
  unfold braidArc
  generalize (k : ℕ) = n
  induction n with
  | zero =>
    have hsub : {z : ℂ | ‖z‖ < 1 ∧ 1 / 12 < ‖z + 1 / 4‖ ∧ 1 / 12 < ‖z - 1 / 4‖} ⊆
        interior (pantsAt (1 / 4)) :=
      interior_maximal (fun z hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩)
        ((isOpen_lt continuous_norm continuous_const).inter
          ((isOpen_lt continuous_const (continuous_norm.comp (continuous_add_const _))).inter
            (isOpen_lt continuous_const
              (continuous_norm.comp (continuous_id.sub continuous_const)))))
    refine hsub ?_
    have h1 := ht.1
    have h2 := ht.2
    simp only [Function.iterate_zero, id, mem_ofPred_eq,
      show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_add,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    refine ⟨abs_lt.2 ⟨?_, ?_⟩, ?_, ?_⟩ <;>
      first | linarith | (rw [abs_of_pos (by linarith)]; linarith)
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← mem_preimage, slopingHalfTwist.preimage_interior,
      show slopingHalfTwist ⁻¹' pantsAt (1 / 4) = pantsAt (1 / 4) from
        Set.ext slopingHalfTwist_mem_iff]
    exact ih

/-- Two of the arcs meet only at a common end, and a later arc meets no earlier one elsewhere. -/
theorem braidArc_eq_imp {i j : Fin 3} {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (hij : (i : ℕ) < j) (h : braidArc i s = braidArc j t) :
    s = t ∧ (s = 0 ∨ s = 1) := by
  have hxs := segmentPoint_mem hs
  have hxt := segmentPoint_mem ht
  have h1 : slopingHalfTwist ((1 - 2 / 3 * t : ℝ) : ℂ) = ((1 - 2 / 3 * s : ℝ) : ℂ) →
      s = t ∧ (s = 0 ∨ s = 1) := fun e => by
    obtain ⟨a, b⟩ := eq_of_slopingHalfTwist_eq hxs hxt e
    exact ⟨by linarith, .inl (by linarith)⟩
  have h2 : slopingHalfTwist (slopingHalfTwist ((1 - 2 / 3 * t : ℝ) : ℂ)) =
      ((1 - 2 / 3 * s : ℝ) : ℂ) → s = t ∧ (s = 0 ∨ s = 1) := fun e => by
    obtain ⟨a, b | b⟩ := eq_of_slopingHalfTwist_sq_eq hxs hxt e
    · exact ⟨by linarith, .inl (by linarith)⟩
    · exact ⟨by linarith, .inr (by linarith)⟩
  fin_cases i <;> fin_cases j <;> first | (exfalso; simp at hij; done) | skip
  · exact h1 h.symm
  · exact h2 h.symm
  · exact h1 (slopingHalfTwist.injective h.symm)

/-- **The arcs meet only in common ends, in distinct directions.** -/
theorem braidArc_meet (i j : Fin 3) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, braidArc i s = braidArc j t → (i, s) ≠ (j, t) →
      (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1) ∧ ∀ r : ℝ, 0 < r →
        (1 - 2 * s) • deriv (braidArc i) s ≠ r • ((1 - 2 * t) • deriv (braidArc j) t) := by
  intro s hs t ht h hne
  rcases eq_or_ne i j with rfl | hij
  · refine absurd ?_ hne
    have := (slopingHalfTwist.injective.iterate (i : ℕ)) h
    rw [Complex.ofReal_inj] at this
    rw [show s = t by linarith]
  obtain ⟨hst, he⟩ : s = t ∧ (s = 0 ∨ s = 1) := by
    rcases lt_or_gt_of_ne (Fin.val_ne_iff.2 hij) with hlt | hlt
    · exact braidArc_eq_imp hs ht hlt h
    · obtain ⟨a, b⟩ := braidArc_eq_imp ht hs hlt h.symm
      exact ⟨a.symm, a ▸ b⟩
  subst hst
  refine ⟨he, he, fun r _ hr => hij ?_⟩
  have key : ∀ A : ℝ, A ≠ 0 → deriv (braidArc i) s = -(2 / 3) * (1 + (i : ℕ) * A * Complex.I) →
      deriv (braidArc j) s = -(2 / 3) * (1 + (j : ℕ) * A * Complex.I) → i = j := by
    intro A hA ei ej
    have hs2 : (1 - 2 * s) ≠ 0 := by rcases he with rfl | rfl <;> norm_num
    rw [smul_comm, smul_right_inj hs2, ei, ej] at hr
    have hre := congrArg Complex.re hr
    have him := congrArg Complex.im hr
    simp [Complex.div_ofNat_re, Complex.div_ofNat_im] at hre him
    have hr1 : r = 1 := by linarith
    subst hr1
    refine Fin.ext (Nat.cast_injective (R := ℝ) ?_)
    simpa [hA] using him
  rcases he with rfl | rfl
  · refine key (2 * Real.pi / (1 - (13 / 32) ^ 2)) (by positivity) ?_ ?_ <;>
      rw [(hasDerivAt_braidArc_start _).deriv]
  · refine key (2 / 144 * Real.pi / (1 / 144 - 9 / 256))
      (div_ne_zero (by positivity) (by norm_num)) ?_ ?_ <;>
      rw [(hasDerivAt_braidArc_end _).deriv]

/-- The arcs cross the three circles, whose tangents at the ends are vertical. -/
theorem braidArc_transversal (k : Fin 3) :
    (deriv (braidArc k) 0).re ≠ 0 ∧ (deriv (braidArc k) 1).re ≠ 0 := by
  rw [(hasDerivAt_braidArc_start k).deriv, (hasDerivAt_braidArc_end k).deriv]
  simp [Complex.div_ofNat_re, Complex.div_ofNat_im, -Complex.ofReal_div]

end ShortProofs.TuraevViroExtended
