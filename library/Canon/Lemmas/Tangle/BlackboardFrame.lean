/-
Lemmas on the blackboard vector `(0, -1, 0)` and on turning frames along curves in `ℝ³`, used to
frame the elementary tangles: the blackboard vector is not tangent to a curve that stays in the
plane `y = 0` or whose height has non-zero derivative; the values of the turning frame, its
derivative, and the total angle by which it turns; a frame with two series of turns; and the
curl, a curve from the top line to the bottom line whose projection crosses itself once, with
the path of curves that straightens it, the frame that this path leaves on the straight strand,
and the times at which the curl passes the heights `1` and `2`.
-/
import Canon.Tangle.Basic
import Canon.Lemmas.Tangle.CollaredCurves
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set
open scoped ContDiff

namespace TangleB.Curve

/-- The blackboard vector `(0, -1, 0)` is not a multiple of a vector whose `y`-coordinate
vanishes. -/
theorem blackboard_ne_smul_of_snd_fst {v : ℝ × ℝ × ℝ} (hv : v.2.1 = 0) (c : ℝ) :
    ((0, -1, 0) : ℝ × ℝ × ℝ) ≠ c • v := by
  intro h
  have h2 : (-1 : ℝ) = c * v.2.1 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  rw [hv, mul_zero] at h2
  norm_num at h2

/-- The blackboard vector `(0, -1, 0)` is not a multiple of a vector whose `z`-coordinate does
not vanish. -/
theorem blackboard_ne_smul_of_snd_snd {v : ℝ × ℝ × ℝ} (hv : v.2.2 ≠ 0) (c : ℝ) :
    ((0, -1, 0) : ℝ × ℝ × ℝ) ≠ c • v := by
  intro h
  have h3 : (0 : ℝ) = c * v.2.2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  have h2 : (-1 : ℝ) = c * v.2.1 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  rcases mul_eq_zero.1 h3.symm with hc | hc
  · rw [hc, zero_mul] at h2
    norm_num at h2
  · exact hv hc

/-- The velocity of a differentiable curve in the plane `y = 0` has vanishing `y`-coordinate. -/
theorem deriv_snd_fst_eq_zero {γ : ℝ → ℝ × ℝ × ℝ} {t : ℝ} (hγ : DifferentiableAt ℝ γ t)
    (h0 : ∀ s, (γ s).2.1 = 0) : (deriv γ t).2.1 = 0 := by
  rw [deriv_snd_fst hγ]
  have : (fun s => (γ s).2.1) = fun _ => (0 : ℝ) := funext h0
  rw [this, deriv_const]

/-- The blackboard vector is never tangent to a vertical strand. -/
theorem blackboard_ne_smul_deriv_strand (x h : ℝ) (down : Bool) (t c : ℝ) :
    ((0, -1, 0) : ℝ × ℝ × ℝ) ≠ c • deriv (strand x h down) t :=
  blackboard_ne_smul_of_snd_fst (by rw [deriv_strand]) c

/-- The blackboard vector is never tangent to an arch, in whichever direction it is run. -/
theorem blackboard_ne_smul_deriv_bendArc (fwd : Bool) (a d : ℝ) (top : Bool) (t c : ℝ) :
    ((0, -1, 0) : ℝ × ℝ × ℝ) ≠ c • deriv (directed fwd (bendArc a d top)) t :=
  blackboard_ne_smul_of_snd_fst
    (deriv_snd_fst_eq_zero
      (((directed_contDiff fwd (bendArc_contDiff a d top)).differentiable (by simp)) t)
      fun _ => rfl) c

/-- The blackboard vector is never tangent to a sideways strand, in whichever direction it is
run. -/
theorem blackboard_ne_smul_deriv_crossArc (fwd : Bool) (a d e : ℝ) (t c : ℝ) :
    ((0, -1, 0) : ℝ × ℝ × ℝ) ≠ c • deriv (directed fwd (crossArc a d e)) t := by
  refine blackboard_ne_smul_of_snd_snd ?_ c
  rw [deriv_snd_snd (((directed_contDiff fwd (crossArc_contDiff a d e)).differentiable
    (by simp)) t)]
  cases fwd
  · have : (fun s => (directed false (crossArc a d e) s).2.2) = fun s : ℝ => 1 - s := rfl
    rw [this, deriv_const_sub, deriv_id'']
    norm_num
  · have : (fun s => (directed true (crossArc a d e) s).2.2) = fun s : ℝ => s := rfl
    rw [this, deriv_id'']
    norm_num

/-! ### The turning frame -/

/-- The horizontal unit vector that starts as the blackboard vector `(0, -1, 0)` and makes `n`
full turns as the parameter runs from `1/3` to `2/3`; it is constant near both ends of the unit
interval. Along a strand directed downwards the turns are right-handed for positive `n`. -/
noncomputable def turningFrame (n : ℤ) (t : ℝ) : ℝ × ℝ × ℝ :=
  (-Real.sin (2 * Real.pi * n * smoothStep t), -Real.cos (2 * Real.pi * n * smoothStep t), 0)

/-- The turning frame is smooth. -/
theorem turningFrame_contDiff (n : ℤ) : ContDiff ℝ ∞ (turningFrame n) := by
  have h : ContDiff ℝ ∞ fun t : ℝ => 2 * Real.pi * n * smoothStep t :=
    contDiff_const.mul smoothStep_contDiff
  exact (Real.contDiff_sin.comp h).neg.prodMk ((Real.contDiff_cos.comp h).neg.prodMk contDiff_const)

/-- The turning frame starts as the blackboard vector. -/
theorem turningFrame_zero (n : ℤ) : turningFrame n 0 = (0, -1, 0) := by
  simp [turningFrame, smoothStep_of_le (show (0 : ℝ) ≤ 1 / 3 by norm_num)]

/-- The turning frame ends as the blackboard vector. -/
theorem turningFrame_one (n : ℤ) : turningFrame n 1 = (0, -1, 0) := by
  have h : 2 * Real.pi * n * smoothStep 1 = n * (2 * Real.pi) := by
    rw [smoothStep_of_ge (show (2 : ℝ) / 3 ≤ 1 by norm_num)]
    ring
  have hs : Real.sin (n * (2 * Real.pi)) = 0 := by
    have := Real.sin_int_mul_pi (2 * n)
    rw [← this]
    push_cast
    ring_nf
  simp only [turningFrame, h, hs, Real.cos_int_mul_two_pi, neg_zero]

/-- The turning frame is never tangent to a vertical strand. -/
theorem turningFrame_ne_smul_deriv_strand (n : ℤ) (x h : ℝ) (down : Bool) (t c : ℝ) :
    turningFrame n t ≠ c • deriv (strand x h down) t := by
  intro hc
  rw [deriv_strand] at hc
  have h1 : -Real.sin (2 * Real.pi * n * smoothStep t) = c * 0 :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.1) hc
  have h2 : -Real.cos (2 * Real.pi * n * smoothStep t) = c * 0 :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hc
  have := Real.sin_sq_add_cos_sq (2 * Real.pi * n * smoothStep t)
  rw [mul_zero, neg_eq_zero] at h1 h2
  rw [h1, h2] at this
  norm_num at this

/-- Up to the parameter `1/3` the turning frame is the blackboard vector. -/
theorem turningFrame_of_le (n : ℤ) {t : ℝ} (ht : t ≤ 1 / 3) : turningFrame n t = (0, -1, 0) := by
  simp [turningFrame, smoothStep_of_le ht]

/-- From the parameter `2/3` on the turning frame is the blackboard vector. -/
theorem turningFrame_of_ge (n : ℤ) {t : ℝ} (ht : 2 / 3 ≤ t) : turningFrame n t = (0, -1, 0) := by
  have h : 2 * Real.pi * n * smoothStep t = n * (2 * Real.pi) := by
    rw [smoothStep_of_ge ht]
    ring
  have hs : Real.sin (n * (2 * Real.pi)) = 0 := by
    have := Real.sin_int_mul_pi (2 * n)
    rw [← this]
    push_cast
    ring_nf
  simp only [turningFrame, h, hs, Real.cos_int_mul_two_pi, neg_zero]

/-- The frame that makes no turn is the blackboard vector throughout. -/
theorem turningFrame_zero_turns (t : ℝ) : turningFrame 0 t = (0, -1, 0) := by
  simp [turningFrame]

/-- At the middle parameter the frame of one full turn has made half a turn: it is the opposite
`(0, 1, 0)` of the blackboard vector. -/
theorem turningFrame_one_half : turningFrame 1 (1 / 2) = (0, 1, 0) := by
  have h : smoothStep (1 / 2) = 1 / 2 := smoothStep_eq_half_iff.2 rfl
  have h2 : 2 * Real.pi * ((1 : ℤ) : ℝ) * (1 / 2) = Real.pi := by push_cast; ring
  rw [turningFrame, h, h2, Real.sin_pi, Real.cos_pi]
  simp

/-- The derivative of the turning frame. -/
theorem turningFrame_hasDerivAt (n : ℤ) (t : ℝ) :
    HasDerivAt (turningFrame n)
      (-(Real.cos (2 * Real.pi * n * smoothStep t) * (2 * Real.pi * n * deriv smoothStep t)),
        Real.sin (2 * Real.pi * n * smoothStep t) * (2 * Real.pi * n * deriv smoothStep t), 0)
      t := by
  have hφ : HasDerivAt (fun s : ℝ => 2 * Real.pi * n * smoothStep s)
      (2 * Real.pi * n * deriv smoothStep t) t :=
    (smoothStep_differentiableAt t).hasDerivAt.const_mul _
  have h1 := (hφ.sin).neg
  have h2 := (hφ.cos).neg
  have h3 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := hasDerivAt_const t 0
  have h := h1.prodMk (h2.prodMk h3)
  have e : (-(-Real.sin (2 * Real.pi * n * smoothStep t) * (2 * Real.pi * n * deriv smoothStep t)))
      = Real.sin (2 * Real.pi * n * smoothStep t) * (2 * Real.pi * n * deriv smoothStep t) := by
    ring
  rw [e] at h
  exact h

/-- The rate at which the turning frame `ν` turns about the downward direction `T = (0, 0, -1)`:
the component `ν_y ν'_x - ν_x ν'_y` of its derivative along `T × ν`. -/
theorem turningFrame_rate (n : ℤ) (t : ℝ) :
    (turningFrame n t).2.1 * (deriv (turningFrame n) t).1 -
        (turningFrame n t).1 * (deriv (turningFrame n) t).2.1 =
      2 * Real.pi * n * deriv smoothStep t := by
  rw [(turningFrame_hasDerivAt n t).deriv]
  simp only [turningFrame]
  have := Real.sin_sq_add_cos_sq (2 * Real.pi * n * smoothStep t)
  linear_combination (2 * Real.pi * n * deriv smoothStep t) * this

/-- The turning frame never turns left-handedly about the downward direction when `n ≥ 0`. -/
theorem turningFrame_rate_nonneg {n : ℤ} (hn : 0 ≤ n) (t : ℝ) :
    0 ≤ (turningFrame n t).2.1 * (deriv (turningFrame n) t).1 -
        (turningFrame n t).1 * (deriv (turningFrame n) t).2.1 := by
  rw [turningFrame_rate]
  have h1 : (0 : ℝ) ≤ n := by exact_mod_cast hn
  have := deriv_smoothStep_nonneg t
  positivity

/-- The total angle by which the turning frame turns about the downward direction is `2πn`:
it makes `n` full right-handed turns. -/
theorem integral_turningFrame_rate (n : ℤ) :
    ∫ t in (0 : ℝ)..1, ((turningFrame n t).2.1 * (deriv (turningFrame n) t).1 -
        (turningFrame n t).1 * (deriv (turningFrame n) t).2.1) = 2 * Real.pi * n := by
  have hφ : ContDiff ℝ ∞ fun s : ℝ => 2 * Real.pi * n * smoothStep s :=
    contDiff_const.mul smoothStep_contDiff
  have hd : ∀ t, deriv (fun s : ℝ => 2 * Real.pi * n * smoothStep s) t =
      2 * Real.pi * n * deriv smoothStep t := fun t =>
    ((smoothStep_differentiableAt t).hasDerivAt.const_mul _).deriv
  simp_rw [turningFrame_rate, ← hd]
  rw [intervalIntegral.integral_deriv_eq_sub
    (fun x _ => (hφ.differentiable (by simp)).differentiableAt)
    ((hφ.continuous_deriv (by simp)).intervalIntegrable _ _)]
  rw [smoothStep_of_ge (show (2 : ℝ) / 3 ≤ 1 by norm_num),
    smoothStep_of_le (show (0 : ℝ) ≤ 1 / 3 by norm_num)]
  ring

/-- At the middle parameter the frame of one full turn, which is then `(0, 1, 0)`, moves in the
direction of the positive `x`-axis. -/
theorem deriv_turningFrame_one_half : deriv (turningFrame 1) (1 / 2) = (12 * Real.pi, 0, 0) := by
  rw [(turningFrame_hasDerivAt 1 (1 / 2)).deriv, smoothStep_hasDerivAt_half.deriv]
  have h : smoothStep (1 / 2) = 1 / 2 := smoothStep_eq_half_iff.2 rfl
  have h2 : 2 * Real.pi * ((1 : ℤ) : ℝ) * (1 / 2) = Real.pi := by push_cast; ring
  rw [h, h2]
  simp
  ring

/-- The horizontal unit vector that starts as the blackboard vector and makes `m` full turns
during the first half of the unit interval and `n` full turns during the second half. -/
noncomputable def twoTurnFrame (m n : ℤ) (t : ℝ) : ℝ × ℝ × ℝ :=
  (-Real.sin (2 * Real.pi * m * smoothStep (2 * t) + 2 * Real.pi * n * smoothStep (2 * t - 1)),
    -Real.cos (2 * Real.pi * m * smoothStep (2 * t) + 2 * Real.pi * n * smoothStep (2 * t - 1)),
    0)

/-- The angle of the frame with two series of turns is smooth. -/
theorem twoTurnAngle_contDiff (m n : ℤ) : ContDiff ℝ ∞ fun t : ℝ =>
    2 * Real.pi * m * smoothStep (2 * t) + 2 * Real.pi * n * smoothStep (2 * t - 1) :=
  (contDiff_const.mul (smoothStep_contDiff.comp (contDiff_const.mul contDiff_id))).add
    (contDiff_const.mul (smoothStep_contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)))

/-- The frame with two series of turns is smooth. -/
theorem twoTurnFrame_contDiff (m n : ℤ) : ContDiff ℝ ∞ (twoTurnFrame m n) :=
  (Real.contDiff_sin.comp (twoTurnAngle_contDiff m n)).neg.prodMk
    ((Real.contDiff_cos.comp (twoTurnAngle_contDiff m n)).neg.prodMk contDiff_const)

/-- During the first half of the unit interval the frame with two series of turns is the frame
with `m` turns, run at twice the speed. -/
theorem twoTurnFrame_of_le (m n : ℤ) {t : ℝ} (ht : t ≤ 1 / 2) :
    twoTurnFrame m n t = turningFrame m (2 * t) := by
  have h : smoothStep (2 * t - 1) = 0 := smoothStep_of_le (by linarith)
  rw [twoTurnFrame, turningFrame, h, mul_zero, add_zero]

/-- During the second half of the unit interval the frame with two series of turns is the frame
with `n` turns, run at twice the speed. -/
theorem twoTurnFrame_of_ge (m n : ℤ) {t : ℝ} (ht : 1 / 2 ≤ t) :
    twoTurnFrame m n t = turningFrame n (2 * t - 1) := by
  have h : smoothStep (2 * t) = 1 := smoothStep_of_ge (by linarith)
  have e : 2 * Real.pi * m * 1 + 2 * Real.pi * n * smoothStep (2 * t - 1) =
      2 * Real.pi * n * smoothStep (2 * t - 1) + m * (2 * Real.pi) := by ring
  rw [twoTurnFrame, turningFrame, h, e, Real.sin_add_int_mul_two_pi,
    Real.cos_add_int_mul_two_pi]

/-! ### The smooth step near its ends -/

/-- The derivative of the smooth step vanishes up to `1/3`. -/
theorem deriv_smoothStep_of_le {t : ℝ} (h : t ≤ 1 / 3) : deriv smoothStep t = 0 :=
  IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun s => by
    rw [smoothStep_of_le h]
    exact smoothStep_nonneg s)

/-- The derivative of the smooth step vanishes from `2/3` on. -/
theorem deriv_smoothStep_of_ge {t : ℝ} (h : 2 / 3 ≤ t) : deriv smoothStep t = 0 :=
  IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun s => by
    rw [smoothStep_of_ge h]
    exact smoothStep_le_one s)

/-- The derivative of the smooth step is smooth. -/
theorem deriv_smoothStep_contDiff : ContDiff ℝ ∞ (deriv smoothStep) :=
  (contDiff_infty_iff_deriv.1 smoothStep_contDiff).2

/-! ### The curl -/

/-- The first coordinate of the curl. -/
noncomputable def posCurlX (τ : ℝ) : ℝ :=
  1 / 2 + smoothStep (τ - 1) + smoothStep (τ - 2) - smoothStep (τ - 4) - smoothStep (τ - 5)

/-- The second coordinate of the curl. -/
noncomputable def posCurlY (τ : ℝ) : ℝ :=
  smoothStep (τ - 1) * (1 - smoothStep (τ - 1)) - smoothStep (τ - 5) * (1 - smoothStep (τ - 5))

/-- The third coordinate of the curl. -/
noncomputable def posCurlZ (τ : ℝ) : ℝ :=
  3 - τ + (2 * τ - 5) * smoothStep (τ - 2) - (2 * τ - 9) * smoothStep (τ - 4)

/-- The curl, over the parameters from `0` to `7`: it comes down from `(1/2, 0, 3)`, crosses
over to the right behind the plane `y = 0`, runs through a lower arch, up again and through an
upper arch, crosses back in front of the plane, and goes down to `(1/2, 0, 0)`. -/
noncomputable def posCurl (τ : ℝ) : ℝ × ℝ × ℝ :=
  (posCurlX τ, posCurlY τ, posCurlZ τ)

/-- The derivative of the first coordinate of the curl. -/
noncomputable def posCurlDX (τ : ℝ) : ℝ :=
  deriv smoothStep (τ - 1) + deriv smoothStep (τ - 2) - deriv smoothStep (τ - 4) -
    deriv smoothStep (τ - 5)

/-- The derivative of the third coordinate of the curl. -/
noncomputable def posCurlDZ (τ : ℝ) : ℝ :=
  -1 + (2 * smoothStep (τ - 2) + (2 * τ - 5) * deriv smoothStep (τ - 2)) -
    (2 * smoothStep (τ - 4) + (2 * τ - 9) * deriv smoothStep (τ - 4))

/-- A shifted smooth step is smooth. -/
theorem smoothStep_sub_contDiff (k : ℝ) : ContDiff ℝ ∞ fun τ : ℝ => smoothStep (τ - k) :=
  smoothStep_contDiff.comp (contDiff_id.sub contDiff_const)

/-- The derivative of a shifted smooth step is smooth. -/
theorem deriv_smoothStep_sub_contDiff (k : ℝ) :
    ContDiff ℝ ∞ fun τ : ℝ => deriv smoothStep (τ - k) :=
  deriv_smoothStep_contDiff.comp (contDiff_id.sub contDiff_const)

/-- The first coordinate of the curl is smooth. -/
theorem posCurlX_contDiff : ContDiff ℝ ∞ posCurlX :=
  (((contDiff_const.add (smoothStep_sub_contDiff 1)).add (smoothStep_sub_contDiff 2)).sub
    (smoothStep_sub_contDiff 4)).sub (smoothStep_sub_contDiff 5)

/-- The second coordinate of the curl is smooth. -/
theorem posCurlY_contDiff : ContDiff ℝ ∞ posCurlY :=
  ((smoothStep_sub_contDiff 1).mul (contDiff_const.sub (smoothStep_sub_contDiff 1))).sub
    ((smoothStep_sub_contDiff 5).mul (contDiff_const.sub (smoothStep_sub_contDiff 5)))

/-- The third coordinate of the curl is smooth. -/
theorem posCurlZ_contDiff : ContDiff ℝ ∞ posCurlZ :=
  ((contDiff_const.sub contDiff_id).add
    (((contDiff_const.mul contDiff_id).sub contDiff_const).mul (smoothStep_sub_contDiff 2))).sub
    (((contDiff_const.mul contDiff_id).sub contDiff_const).mul (smoothStep_sub_contDiff 4))

/-- The curl is smooth. -/
theorem posCurl_contDiff : ContDiff ℝ ∞ posCurl :=
  posCurlX_contDiff.prodMk (posCurlY_contDiff.prodMk posCurlZ_contDiff)

/-- The derivative of the first coordinate of the curl is smooth. -/
theorem posCurlDX_contDiff : ContDiff ℝ ∞ posCurlDX :=
  (((deriv_smoothStep_sub_contDiff 1).add (deriv_smoothStep_sub_contDiff 2)).sub
    (deriv_smoothStep_sub_contDiff 4)).sub (deriv_smoothStep_sub_contDiff 5)

/-- The derivative of the third coordinate of the curl is smooth. -/
theorem posCurlDZ_contDiff : ContDiff ℝ ∞ posCurlDZ :=
  (contDiff_const.add ((contDiff_const.mul (smoothStep_sub_contDiff 2)).add
    (((contDiff_const.mul contDiff_id).sub contDiff_const).mul
      (deriv_smoothStep_sub_contDiff 2)))).sub
    ((contDiff_const.mul (smoothStep_sub_contDiff 4)).add
      (((contDiff_const.mul contDiff_id).sub contDiff_const).mul
        (deriv_smoothStep_sub_contDiff 4)))

/-- The derivative of a shifted smooth step. -/
theorem smoothStep_sub_hasDerivAt (k τ : ℝ) :
    HasDerivAt (fun τ : ℝ => smoothStep (τ - k)) (deriv smoothStep (τ - k)) τ := by
  have h := (smoothStep_differentiableAt (τ - k)).hasDerivAt.comp τ
    ((hasDerivAt_id τ).sub_const k)
  rw [mul_one] at h
  exact h

/-- The first coordinate of the curl has the derivative `posCurlDX`. -/
theorem posCurlX_hasDerivAt (τ : ℝ) : HasDerivAt posCurlX (posCurlDX τ) τ := by
  have h := ((((hasDerivAt_const τ (1 / 2 : ℝ)).add (smoothStep_sub_hasDerivAt 1 τ)).add
    (smoothStep_sub_hasDerivAt 2 τ)).sub (smoothStep_sub_hasDerivAt 4 τ)).sub
    (smoothStep_sub_hasDerivAt 5 τ)
  rw [zero_add] at h
  exact h

/-- The third coordinate of the curl has the derivative `posCurlDZ`. -/
theorem posCurlZ_hasDerivAt (τ : ℝ) : HasDerivAt posCurlZ (posCurlDZ τ) τ := by
  have h1 : HasDerivAt (fun τ : ℝ => 2 * τ - 5) 2 τ := by
    simpa using ((hasDerivAt_id τ).const_mul 2).sub_const 5
  have h2 : HasDerivAt (fun τ : ℝ => 2 * τ - 9) 2 τ := by
    simpa using ((hasDerivAt_id τ).const_mul 2).sub_const 9
  have h3 : HasDerivAt (fun τ : ℝ => 3 - τ) (-1) τ := by
    simpa using (hasDerivAt_id τ).const_sub 3
  exact (h3.add (h1.mul (smoothStep_sub_hasDerivAt 2 τ))).sub
    (h2.mul (smoothStep_sub_hasDerivAt 4 τ))

/-! ### The four parts of the curl -/

/-- Up to the time `7/3` the curl comes down and moves to the right behind the plane `y = 0`. -/
theorem posCurl_of_le {τ : ℝ} (h : τ ≤ 7 / 3) :
    posCurlX τ = 1 / 2 + smoothStep (τ - 1) ∧
      posCurlY τ = smoothStep (τ - 1) * (1 - smoothStep (τ - 1)) ∧ posCurlZ τ = 3 - τ := by
  have h2 : smoothStep (τ - 2) = 0 := smoothStep_of_le (by linarith)
  have h4 : smoothStep (τ - 4) = 0 := smoothStep_of_le (by linarith)
  have h5 : smoothStep (τ - 5) = 0 := smoothStep_of_le (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [posCurlX, h2, h4, h5]; ring
  · rw [posCurlY, h5]; ring
  · rw [posCurlZ, h2, h4]; ring

/-- Between the times `5/3` and `13/3` the curl runs through the lower arch. -/
theorem posCurl_lower {τ : ℝ} (h : 5 / 3 ≤ τ) (h' : τ ≤ 13 / 3) :
    posCurlX τ = 3 / 2 + smoothStep (τ - 2) ∧ posCurlY τ = 0 ∧
      posCurlZ τ = 1 - smoothHump (τ - 2) := by
  have h1 : smoothStep (τ - 1) = 1 := smoothStep_of_ge (by linarith)
  have h4 : smoothStep (τ - 4) = 0 := smoothStep_of_le (by linarith)
  have h5 : smoothStep (τ - 5) = 0 := smoothStep_of_le (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [posCurlX, h1, h4, h5]; ring
  · rw [posCurlY, h1, h5]; ring
  · rw [posCurlZ, h4, smoothHump]; ring

/-- Between the times `8/3` and `16/3` the curl runs through the upper arch. -/
theorem posCurl_upper {τ : ℝ} (h : 8 / 3 ≤ τ) (h' : τ ≤ 16 / 3) :
    posCurlX τ = 5 / 2 - smoothStep (τ - 4) ∧ posCurlY τ = 0 ∧
      posCurlZ τ = 2 + smoothHump (τ - 4) := by
  have h1 : smoothStep (τ - 1) = 1 := smoothStep_of_ge (by linarith)
  have h2 : smoothStep (τ - 2) = 1 := smoothStep_of_ge (by linarith)
  have h5 : smoothStep (τ - 5) = 0 := smoothStep_of_le (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [posCurlX, h1, h2, h5]; ring
  · rw [posCurlY, h1, h5]; ring
  · rw [posCurlZ, h2, smoothHump]; ring

/-- From the time `14/3` on the curl comes down and moves to the left in front of the plane
`y = 0`. -/
theorem posCurl_of_ge {τ : ℝ} (h : 14 / 3 ≤ τ) :
    posCurlX τ = 3 / 2 - smoothStep (τ - 5) ∧
      posCurlY τ = -(smoothStep (τ - 5) * (1 - smoothStep (τ - 5))) ∧
      posCurlZ τ = 7 - τ := by
  have h1 : smoothStep (τ - 1) = 1 := smoothStep_of_ge (by linarith)
  have h2 : smoothStep (τ - 2) = 1 := smoothStep_of_ge (by linarith)
  have h4 : smoothStep (τ - 4) = 1 := smoothStep_of_ge (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [posCurlX, h1, h2, h4]; ring
  · rw [posCurlY, h1]; ring
  · rw [posCurlZ, h2, h4]; ring

/-- Up to the time `7/3` the curl comes down at unit rate. -/
theorem posCurlD_of_le {τ : ℝ} (h : τ ≤ 7 / 3) :
    posCurlDX τ = deriv smoothStep (τ - 1) ∧ posCurlDZ τ = -1 := by
  have h2 : smoothStep (τ - 2) = 0 := smoothStep_of_le (by linarith)
  have h4 : smoothStep (τ - 4) = 0 := smoothStep_of_le (by linarith)
  have d2 : deriv smoothStep (τ - 2) = 0 := deriv_smoothStep_of_le (by linarith)
  have d4 : deriv smoothStep (τ - 4) = 0 := deriv_smoothStep_of_le (by linarith)
  have d5 : deriv smoothStep (τ - 5) = 0 := deriv_smoothStep_of_le (by linarith)
  refine ⟨?_, ?_⟩
  · rw [posCurlDX, d2, d4, d5]; ring
  · rw [posCurlDZ, h2, h4, d2, d4]; ring

/-- The velocity of the curl in the lower arch. -/
theorem posCurlD_lower {τ : ℝ} (h : 5 / 3 ≤ τ) (h' : τ ≤ 13 / 3) :
    posCurlDX τ = deriv smoothStep (τ - 2) ∧ posCurlDZ τ = -deriv smoothHump (τ - 2) := by
  have h4 : smoothStep (τ - 4) = 0 := smoothStep_of_le (by linarith)
  have d1 : deriv smoothStep (τ - 1) = 0 := deriv_smoothStep_of_ge (by linarith)
  have d4 : deriv smoothStep (τ - 4) = 0 := deriv_smoothStep_of_le (by linarith)
  have d5 : deriv smoothStep (τ - 5) = 0 := deriv_smoothStep_of_le (by linarith)
  refine ⟨?_, ?_⟩
  · rw [posCurlDX, d1, d4, d5]; ring
  · rw [posCurlDZ, h4, d4, (smoothHump_hasDerivAt (τ - 2)).deriv]; ring

/-- The velocity of the curl in the upper arch. -/
theorem posCurlD_upper {τ : ℝ} (h : 8 / 3 ≤ τ) (h' : τ ≤ 16 / 3) :
    posCurlDX τ = -deriv smoothStep (τ - 4) ∧ posCurlDZ τ = deriv smoothHump (τ - 4) := by
  have h2 : smoothStep (τ - 2) = 1 := smoothStep_of_ge (by linarith)
  have d1 : deriv smoothStep (τ - 1) = 0 := deriv_smoothStep_of_ge (by linarith)
  have d2 : deriv smoothStep (τ - 2) = 0 := deriv_smoothStep_of_ge (by linarith)
  have d5 : deriv smoothStep (τ - 5) = 0 := deriv_smoothStep_of_le (by linarith)
  refine ⟨?_, ?_⟩
  · rw [posCurlDX, d1, d2, d5]; ring
  · rw [posCurlDZ, h2, d2, (smoothHump_hasDerivAt (τ - 4)).deriv]; ring

/-- From the time `14/3` on the curl comes down at unit rate. -/
theorem posCurlD_of_ge {τ : ℝ} (h : 14 / 3 ≤ τ) :
    posCurlDX τ = -deriv smoothStep (τ - 5) ∧ posCurlDZ τ = -1 := by
  have h2 : smoothStep (τ - 2) = 1 := smoothStep_of_ge (by linarith)
  have h4 : smoothStep (τ - 4) = 1 := smoothStep_of_ge (by linarith)
  have d1 : deriv smoothStep (τ - 1) = 0 := deriv_smoothStep_of_ge (by linarith)
  have d2 : deriv smoothStep (τ - 2) = 0 := deriv_smoothStep_of_ge (by linarith)
  have d4 : deriv smoothStep (τ - 4) = 0 := deriv_smoothStep_of_ge (by linarith)
  refine ⟨?_, ?_⟩
  · rw [posCurlDX, d1, d2, d4]; ring
  · rw [posCurlDZ, h2, h4, d2, d4]; ring

/-- The projection of the curl to the plane of `x` and `z` is a regular curve. -/
theorem posCurlD_ne_zero (τ : ℝ) : posCurlDX τ ≠ 0 ∨ posCurlDZ τ ≠ 0 := by
  rcases le_or_gt τ (7 / 3) with h | h
  · exact Or.inr (by rw [(posCurlD_of_le h).2]; norm_num)
  rcases le_or_gt τ (13 / 3) with h' | h'
  · obtain ⟨e1, e2⟩ := posCurlD_lower (by linarith) h'
    rw [e1, e2, neg_ne_zero]
    exact deriv_smoothStep_or_smoothHump_ne_zero _
  rcases le_or_gt τ (16 / 3) with h'' | h''
  · obtain ⟨e1, e2⟩ := posCurlD_upper (by linarith) h''
    rw [e1, e2, neg_ne_zero]
    exact deriv_smoothStep_or_smoothHump_ne_zero _
  · exact Or.inr (by rw [(posCurlD_of_ge (by linarith)).2]; norm_num)

/-- Between its end points the curl stays in the open box of width and height `3`. -/
theorem posCurl_mem_openBox {τ : ℝ} (h0 : 0 < τ) (h7 : τ < 7) :
    posCurl τ ∈ openBox 3 3 := by
  show 0 < posCurlX τ ∧ posCurlX τ < 3 ∧ -1 < posCurlY τ ∧ posCurlY τ < 1 ∧ 0 < posCurlZ τ ∧
    posCurlZ τ < 3
  rcases le_or_gt τ (7 / 3) with h | h
  · obtain ⟨e1, e2, e3⟩ := posCurl_of_le h
    have a := smoothStep_nonneg (τ - 1)
    have b := smoothStep_le_one (τ - 1)
    rw [e1, e2, e3]
    refine ⟨by linarith, by linarith, by nlinarith, by nlinarith, by linarith, by linarith⟩
  rcases le_or_gt τ (13 / 3) with h' | h'
  · obtain ⟨e1, e2, e3⟩ := posCurl_lower (by linarith) h'
    have a := smoothStep_nonneg (τ - 2)
    have b := smoothStep_le_one (τ - 2)
    rw [e1, e2, e3]
    refine ⟨by linarith, by linarith, by norm_num, by norm_num, ?_, ?_⟩
    · rcases le_or_gt (τ - 2) (2 / 3) with hm | hm
      · linarith [smoothHump_lt_one (t := τ - 2) (by linarith) (by linarith)]
      · rw [smoothHump_of_ge hm.le]; linarith
    · rcases le_or_gt (τ - 2) (2 / 3) with hm | hm
      · linarith [smoothHump_pos (t := τ - 2) (by linarith) (by linarith)]
      · rw [smoothHump_of_ge hm.le]; linarith
  rcases le_or_gt τ (16 / 3) with h'' | h''
  · obtain ⟨e1, e2, e3⟩ := posCurl_upper (by linarith) h''
    have a := smoothStep_nonneg (τ - 4)
    have b := smoothStep_le_one (τ - 4)
    rw [e1, e2, e3]
    refine ⟨by linarith, by linarith, by norm_num, by norm_num, ?_, ?_⟩
    · rcases le_or_gt (τ - 4) (2 / 3) with hm | hm
      · linarith [smoothHump_pos (t := τ - 4) (by linarith) (by linarith)]
      · rw [smoothHump_of_ge hm.le]; linarith
    · rcases le_or_gt (τ - 4) (2 / 3) with hm | hm
      · linarith [smoothHump_lt_one (t := τ - 4) (by linarith) (by linarith)]
      · rw [smoothHump_of_ge hm.le]; linarith
  · obtain ⟨e1, e2, e3⟩ := posCurl_of_ge (show 14 / 3 ≤ τ by linarith)
    have a := smoothStep_nonneg (τ - 5)
    have b := smoothStep_le_one (τ - 5)
    rw [e1, e2, e3]
    refine ⟨by linarith, by linarith, by nlinarith, by nlinarith, by linarith, by linarith⟩

/-- The step is positive after `1/3`. -/
theorem smoothStep_pos {t : ℝ} (h : 1 / 3 < t) : 0 < smoothStep t :=
  (smoothStep_nonneg t).lt_of_ne' fun h0 => by
    rw [smoothStep_eq_zero_iff] at h0
    linarith

/-- The step is below `1` before `2/3`. -/
theorem smoothStep_lt_one {t : ℝ} (h : t < 2 / 3) : smoothStep t < 1 :=
  (smoothStep_le_one t).lt_of_ne fun h1 => by
    rw [smoothStep_eq_one_iff] at h1
    linarith

/-- The projection of the curl to the plane of `x` and `z` has a single double point: it passes
the same point at the times `3/2` and `11/2` only. -/
theorem posCurl_proj_eq {τ τ' : ℝ} (hlt : τ < τ') (hx : posCurlX τ = posCurlX τ')
    (hz : posCurlZ τ = posCurlZ τ') : τ = 3 / 2 ∧ τ' = 11 / 2 := by
  rcases le_or_gt τ (7 / 3) with h | h
  · obtain ⟨e1, -, e3⟩ := posCurl_of_le h
    have a := smoothStep_nonneg (τ - 1)
    have b := smoothStep_le_one (τ - 1)
    rcases le_or_gt τ' (7 / 3) with k | k
    · rw [e3, (posCurl_of_le k).2.2] at hz
      linarith
    rcases le_or_gt τ' (13 / 3) with k' | k'
    · rw [e1, (posCurl_lower (by linarith) k').1] at hx
      have := smoothStep_pos (t := τ' - 2) (by linarith)
      linarith
    rcases le_or_gt τ' (16 / 3) with k'' | k''
    · obtain ⟨f1, -, f3⟩ := posCurl_upper (by linarith) k''
      rw [e1, f1] at hx
      have c := smoothStep_le_one (τ' - 4)
      have h1 : smoothStep (τ - 1) = 1 := by linarith
      have h4 : smoothStep (τ' - 4) = 1 := by linarith
      rw [smoothStep_eq_one_iff] at h1 h4
      rw [e3, f3, smoothHump_of_ge h4] at hz
      linarith
    · obtain ⟨f1, -, f3⟩ := posCurl_of_ge (show 14 / 3 ≤ τ' by linarith)
      rw [e3, f3] at hz
      have e : τ' - 5 = τ - 1 := by linarith
      rw [e1, f1, e] at hx
      have h1 : smoothStep (τ - 1) = 1 / 2 := by linarith
      rw [smoothStep_eq_half_iff] at h1
      exact ⟨by linarith, by linarith⟩
  rcases le_or_gt τ (13 / 3) with h' | h'
  · obtain ⟨e1, -, e3⟩ := posCurl_lower (by linarith) h'
    have a := smoothStep_pos (t := τ - 2) (by linarith)
    rcases le_or_gt τ' (13 / 3) with k' | k'
    · obtain ⟨f1, -, f3⟩ := posCurl_lower (by linarith) k'
      rw [e1, f1] at hx
      rw [e3, f3] at hz
      have := smoothStep_smoothHump_injective (s := τ - 2) (t := τ' - 2) (by linarith)
        (by linarith)
      linarith
    rcases le_or_gt τ' (16 / 3) with k'' | k''
    · obtain ⟨f1, -, f3⟩ := posCurl_upper (by linarith) k''
      rcases le_or_gt (8 / 3) τ with m | m
      · obtain ⟨g1, -, g3⟩ := posCurl_upper m (by linarith)
        rw [g1, f1] at hx
        rw [g3, f3] at hz
        have := smoothStep_smoothHump_injective (s := τ - 4) (t := τ' - 4) (by linarith)
          (by linarith)
        linarith
      · have p1 := smoothHump_pos (t := τ - 2) (by linarith) (by linarith)
        rw [e3, f3] at hz
        rcases le_or_gt (τ' - 4) (2 / 3) with n | n
        · have := smoothHump_pos (t := τ' - 4) (by linarith) (by linarith)
          linarith
        · rw [smoothHump_of_ge n.le] at hz
          linarith
    · rw [e1, (posCurl_of_ge (show 14 / 3 ≤ τ' by linarith)).1] at hx
      have := smoothStep_nonneg (τ' - 5)
      linarith
  rcases le_or_gt τ (16 / 3) with h'' | h''
  · obtain ⟨e1, -, e3⟩ := posCurl_upper (by linarith) h''
    rcases le_or_gt τ' (16 / 3) with k'' | k''
    · obtain ⟨f1, -, f3⟩ := posCurl_upper (by linarith) k''
      rw [e1, f1] at hx
      rw [e3, f3] at hz
      have := smoothStep_smoothHump_injective (s := τ - 4) (t := τ' - 4) (by linarith)
        (by linarith)
      linarith
    · obtain ⟨f1, -, f3⟩ := posCurl_of_ge (show 14 / 3 ≤ τ' by linarith)
      rcases le_or_gt (14 / 3) τ with m | m
      · rw [(posCurl_of_ge m).2.2, f3] at hz
        linarith
      · rw [e1, f1] at hx
        have := smoothStep_lt_one (t := τ - 4) (by linarith)
        have := smoothStep_nonneg (τ' - 5)
        linarith
  · rw [(posCurl_of_ge (show 14 / 3 ≤ τ by linarith)).2.2,
      (posCurl_of_ge (show 14 / 3 ≤ τ' by linarith)).2.2] at hz
    linarith

/-- At the time `3/2` the curl passes behind the plane `y = 0`. -/
theorem posCurlY_three_halves : posCurlY (3 / 2) = 1 / 4 := by
  have h : smoothStep (3 / 2 - 1) = 1 / 2 := smoothStep_eq_half_iff.2 (by norm_num)
  rw [(posCurl_of_le (show (3 / 2 : ℝ) ≤ 7 / 3 by norm_num)).2.1, h]
  norm_num

/-- At the time `11/2` the curl passes in front of the plane `y = 0`. -/
theorem posCurlY_eleven_halves : posCurlY (11 / 2) = -(1 / 4) := by
  have h : smoothStep (11 / 2 - 5) = 1 / 2 := smoothStep_eq_half_iff.2 (by norm_num)
  rw [(posCurl_of_ge (show (14 / 3 : ℝ) ≤ 11 / 2 by norm_num)).2.1, h]
  norm_num

/-- The curl has no double point. -/
theorem posCurl_injective {τ τ' : ℝ} (h : posCurl τ = posCurl τ') : τ = τ' := by
  have hx : posCurlX τ = posCurlX τ' := congrArg Prod.fst h
  have hy : posCurlY τ = posCurlY τ' := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  have hz : posCurlZ τ = posCurlZ τ' := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  rcases lt_trichotomy τ τ' with hlt | heq | hgt
  · obtain ⟨rfl, rfl⟩ := posCurl_proj_eq hlt hx hz
    rw [posCurlY_three_halves, posCurlY_eleven_halves] at hy
    norm_num at hy
  · exact heq
  · obtain ⟨rfl, rfl⟩ := posCurl_proj_eq hgt hx.symm hz.symm
    rw [posCurlY_three_halves, posCurlY_eleven_halves] at hy
    norm_num at hy

/-! ### Straightening the curl -/

/-- A point between two points of an open interval lies in the interval. -/
theorem lerp_mem_Ioo {l h a b u : ℝ} (ha : a ∈ Ioo l h) (hb : b ∈ Ioo l h)
    (hu : u ∈ Icc (0 : ℝ) 1) : (1 - u) * a + u * b ∈ Ioo l h :=
  (convex_Ioo l h) ha hb (sub_nonneg.2 hu.2) hu.1 (by ring)

/-- The derivative of the first coordinate of the curl run at seven times the speed. -/
theorem posCurlX_comp_hasDerivAt (t : ℝ) :
    HasDerivAt (fun t : ℝ => posCurlX (7 * t)) (7 * posCurlDX (7 * t)) t := by
  have h := (posCurlX_hasDerivAt (7 * t)).comp t ((hasDerivAt_id t).const_mul 7)
  rw [mul_one, mul_comm] at h
  exact h

/-- The derivative of the third coordinate of the curl run at seven times the speed. -/
theorem posCurlZ_comp_hasDerivAt (t : ℝ) :
    HasDerivAt (fun t : ℝ => posCurlZ (7 * t)) (7 * posCurlDZ (7 * t)) t := by
  have h := (posCurlZ_hasDerivAt (7 * t)).comp t ((hasDerivAt_id t).const_mul 7)
  rw [mul_one, mul_comm] at h
  exact h

/-- The curl in the box of width and height `1`, pushed away from the plane `y = 0`: for `r = 0`
it is the curl rescaled, and for `r = 1` the sum of its second and third coordinates is `1 - t`.
The projection to the plane of `x` and `z` does not depend on `r`. -/
noncomputable def posCurlPush (r t : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 3 * posCurlX (7 * t), (1 - r) * posCurlY (7 * t) + r * (1 - t - 1 / 3 * posCurlZ (7 * t)),
    1 / 3 * posCurlZ (7 * t))

/-- The pushed curls are jointly smooth in the parameter of the push and the time. -/
theorem posCurlPush_contDiff : ContDiff ℝ ∞ fun p : ℝ × ℝ => posCurlPush p.1 p.2 := by
  have h7 : ContDiff ℝ ∞ fun p : ℝ × ℝ => 7 * p.2 := contDiff_const.mul contDiff_snd
  have hX : ContDiff ℝ ∞ fun p : ℝ × ℝ => posCurlX (7 * p.2) := posCurlX_contDiff.comp h7
  have hY : ContDiff ℝ ∞ fun p : ℝ × ℝ => posCurlY (7 * p.2) := posCurlY_contDiff.comp h7
  have hZ : ContDiff ℝ ∞ fun p : ℝ × ℝ => posCurlZ (7 * p.2) := posCurlZ_contDiff.comp h7
  exact (contDiff_const.mul hX).prodMk ((((contDiff_const.sub contDiff_fst).mul hY).add
    (contDiff_fst.mul ((contDiff_const.sub contDiff_snd).sub (contDiff_const.mul hZ)))).prodMk
    (contDiff_const.mul hZ))

/-- A pushed curl is differentiable. -/
theorem posCurlPush_differentiable (r : ℝ) : Differentiable ℝ (posCurlPush r) :=
  (posCurlPush_contDiff.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)

/-- The first coordinate of the velocity of a pushed curl. -/
theorem deriv_posCurlPush_fst (r t : ℝ) :
    (deriv (posCurlPush r) t).1 = 1 / 3 * (7 * posCurlDX (7 * t)) := by
  rw [deriv_fst (posCurlPush_differentiable r t)]
  exact ((posCurlX_comp_hasDerivAt t).const_mul (1 / 3)).deriv

/-- The third coordinate of the velocity of a pushed curl. -/
theorem deriv_posCurlPush_snd_snd (r t : ℝ) :
    (deriv (posCurlPush r) t).2.2 = 1 / 3 * (7 * posCurlDZ (7 * t)) := by
  rw [deriv_snd_snd (posCurlPush_differentiable r t)]
  exact ((posCurlZ_comp_hasDerivAt t).const_mul (1 / 3)).deriv

/-- The velocity of a pushed curl is nowhere parallel to the `y`-axis. -/
theorem deriv_posCurlPush_ne (r t : ℝ) :
    (deriv (posCurlPush r) t).1 ≠ 0 ∨ (deriv (posCurlPush r) t).2.2 ≠ 0 := by
  rw [deriv_posCurlPush_fst, deriv_posCurlPush_snd_snd]
  rcases posCurlD_ne_zero (7 * t) with h | h
  · exact Or.inl (by positivity)
  · exact Or.inr (by positivity)

/-- The pushed curls have no double points. -/
theorem posCurlPush_injective {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {t t' : ℝ}
    (h : posCurlPush r t = posCurlPush r t') : t = t' := by
  have hx : posCurlX (7 * t) = posCurlX (7 * t') := by
    have := congrArg Prod.fst h
    simp only [posCurlPush] at this
    linarith
  have hz : posCurlZ (7 * t) = posCurlZ (7 * t') := by
    have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
    simp only [posCurlPush] at this
    linarith
  have hy : (1 - r) * posCurlY (7 * t) + r * (1 - t - 1 / 3 * posCurlZ (7 * t)) =
      (1 - r) * posCurlY (7 * t') + r * (1 - t' - 1 / 3 * posCurlZ (7 * t')) :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  rw [hz] at hy
  rcases lt_trichotomy t t' with hlt | heq | hgt
  · obtain ⟨e1, e2⟩ := posCurl_proj_eq (show 7 * t < 7 * t' by linarith) hx hz
    rw [e1, e2, posCurlY_three_halves, posCurlY_eleven_halves] at hy
    nlinarith [hr.1, hr.2]
  · exact heq
  · obtain ⟨e1, e2⟩ := posCurl_proj_eq (show 7 * t' < 7 * t by linarith) hx.symm hz.symm
    rw [e1, e2, posCurlY_three_halves, posCurlY_eleven_halves] at hy
    nlinarith [hr.1, hr.2]

/-- Between their end points the pushed curls stay in the open box of width and height `1`. -/
theorem posCurlPush_mem_openBox {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : posCurlPush r t ∈ openBox 1 1 := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ : 0 < posCurlX (7 * t) ∧ posCurlX (7 * t) < 3 ∧
      -1 < posCurlY (7 * t) ∧ posCurlY (7 * t) < 1 ∧ 0 < posCurlZ (7 * t) ∧
      posCurlZ (7 * t) < 3 :=
    posCurl_mem_openBox (by linarith [ht.1]) (by linarith [ht.2])
  have hy := lerp_mem_Ioo (l := -1) (h := 1) (a := posCurlY (7 * t))
    (b := 1 - t - 1 / 3 * posCurlZ (7 * t)) ⟨b3, b4⟩
    ⟨by linarith [ht.2], by linarith [ht.1]⟩ hr
  exact ⟨by show 0 < 1 / 3 * posCurlX (7 * t); linarith,
    by show 1 / 3 * posCurlX (7 * t) < 1; linarith, hy.1, hy.2,
    by show 0 < 1 / 3 * posCurlZ (7 * t); linarith,
    by show 1 / 3 * posCurlZ (7 * t) < 1; linarith⟩

/-- The curl starts at the point `(1/2, 0, 3)`. -/
theorem posCurl_zero : posCurl 0 = (1 / 2, 0, 3) := by
  obtain ⟨e1, e2, e3⟩ := posCurl_of_le (show (0 : ℝ) ≤ 7 / 3 by norm_num)
  have h : smoothStep (0 - 1) = 0 := smoothStep_of_le (by norm_num)
  rw [posCurl, e1, e2, e3, h]
  norm_num

/-- The curl ends at the point `(1/2, 0, 0)`. -/
theorem posCurl_seven : posCurl 7 = (1 / 2, 0, 0) := by
  obtain ⟨e1, e2, e3⟩ := posCurl_of_ge (show (14 / 3 : ℝ) ≤ 7 by norm_num)
  have h : smoothStep (7 - 5) = 1 := smoothStep_of_ge (by norm_num)
  rw [posCurl, e1, e2, e3, h]
  norm_num

/-- The pushed curls start at the point `(1/6, 0, 1)`. -/
theorem posCurlPush_zero (r : ℝ) : posCurlPush r 0 = (1 / 6, 0, 1) := by
  have h := posCurl_zero
  simp only [posCurl, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  simp only [posCurlPush, mul_zero, h1, h2, h3]
  norm_num

/-- The pushed curls end at the point `(1/6, 0, 0)`. -/
theorem posCurlPush_one (r : ℝ) : posCurlPush r 1 = (1 / 6, 0, 0) := by
  have h := posCurl_seven
  simp only [posCurl, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  simp only [posCurlPush, mul_one, h1, h2, h3]
  norm_num

/-- The path from the pushed curl, at `u = 0`, to the vertical strand over the point `x = 1/2`,
at `u = 1`: along every curve of the path the sum of the second and third coordinates is
`1 - t`. -/
noncomputable def posCurlSlide (u t : ℝ) : ℝ × ℝ × ℝ :=
  ((1 - u) * (1 / 3 * posCurlX (7 * t)) + u * (1 / 2), (1 - u) * (1 - t - 1 / 3 * posCurlZ (7 * t)),
    (1 - u) * (1 / 3 * posCurlZ (7 * t)) + u * (1 - t))

/-- The path is jointly smooth in its parameter and the time. -/
theorem posCurlSlide_contDiff : ContDiff ℝ ∞ fun p : ℝ × ℝ => posCurlSlide p.1 p.2 := by
  have h7 : ContDiff ℝ ∞ fun p : ℝ × ℝ => 7 * p.2 := contDiff_const.mul contDiff_snd
  have hX : ContDiff ℝ ∞ fun p : ℝ × ℝ => 1 / 3 * posCurlX (7 * p.2) :=
    contDiff_const.mul (posCurlX_contDiff.comp h7)
  have hZ : ContDiff ℝ ∞ fun p : ℝ × ℝ => 1 / 3 * posCurlZ (7 * p.2) :=
    contDiff_const.mul (posCurlZ_contDiff.comp h7)
  have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ => 1 - p.1 := contDiff_const.sub contDiff_fst
  have ht : ContDiff ℝ ∞ fun p : ℝ × ℝ => 1 - p.2 := contDiff_const.sub contDiff_snd
  exact ((hu.mul hX).add (contDiff_fst.mul contDiff_const)).prodMk
    ((hu.mul (ht.sub hZ)).prodMk ((hu.mul hZ).add (contDiff_fst.mul ht)))

/-- Every curve of the path is smooth. -/
theorem posCurlSlide_contDiff_right (u : ℝ) : ContDiff ℝ ∞ (posCurlSlide u) :=
  posCurlSlide_contDiff.comp (contDiff_const.prodMk contDiff_id)

/-- The velocity of a curve of the path. -/
theorem posCurlSlide_hasDerivAt (u t : ℝ) :
    HasDerivAt (posCurlSlide u)
      ((1 - u) * (1 / 3 * (7 * posCurlDX (7 * t))),
        (1 - u) * (-1 - 1 / 3 * (7 * posCurlDZ (7 * t))),
        (1 - u) * (1 / 3 * (7 * posCurlDZ (7 * t))) + u * (-1)) t := by
  have hX := (posCurlX_comp_hasDerivAt t).const_mul (1 / 3 : ℝ)
  have hZ := (posCurlZ_comp_hasDerivAt t).const_mul (1 / 3 : ℝ)
  have ht : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 1
  have h1 := (hX.const_mul (1 - u)).add_const (u * (1 / 2))
  have h2 := (ht.sub hZ).const_mul (1 - u)
  have h3 := (hZ.const_mul (1 - u)).add (ht.const_mul u)
  exact h1.prodMk (h2.prodMk h3)

/-- Along every curve of the path the sum of the second and third coordinates is `1 - t`. -/
theorem posCurlSlide_sum (u t : ℝ) : (posCurlSlide u t).2.1 + (posCurlSlide u t).2.2 = 1 - t := by
  simp only [posCurlSlide]
  ring

/-- The curves of the path have no double points. -/
theorem posCurlSlide_injective (u : ℝ) {t t' : ℝ} (h : posCurlSlide u t = posCurlSlide u t') :
    t = t' := by
  have h1 := posCurlSlide_sum u t
  have h2 := posCurlSlide_sum u t'
  rw [h] at h1
  linarith

/-- The velocity of a curve of the path never vanishes. -/
theorem deriv_posCurlSlide_ne_zero (u t : ℝ) : deriv (posCurlSlide u) t ≠ 0 := by
  rw [(posCurlSlide_hasDerivAt u t).deriv]
  intro h
  have h2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  have h3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  simp only [Prod.snd_zero, Prod.fst_zero] at h2 h3
  linarith

/-- Between their end points the curves of the path stay in the open box of width and height `1`. -/
theorem posCurlSlide_mem_openBox {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : posCurlSlide u t ∈ openBox 1 1 := by
  obtain ⟨b1, b2, -, -, b5, b6⟩ : 0 < posCurlX (7 * t) ∧ posCurlX (7 * t) < 3 ∧
      -1 < posCurlY (7 * t) ∧ posCurlY (7 * t) < 1 ∧ 0 < posCurlZ (7 * t) ∧
      posCurlZ (7 * t) < 3 :=
    posCurl_mem_openBox (by linarith [ht.1]) (by linarith [ht.2])
  have hx := lerp_mem_Ioo (l := 0) (h := 1) (a := 1 / 3 * posCurlX (7 * t)) (b := 1 / 2)
    ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ hu
  have hy := lerp_mem_Ioo (l := -1) (h := 1) (a := 1 - t - 1 / 3 * posCurlZ (7 * t)) (b := 0)
    ⟨by linarith [ht.2], by linarith [ht.1]⟩ ⟨by norm_num, by norm_num⟩ hu
  have hz := lerp_mem_Ioo (l := 0) (h := 1) (a := 1 / 3 * posCurlZ (7 * t)) (b := 1 - t)
    ⟨by linarith, by linarith⟩ ⟨by linarith [ht.2], by linarith [ht.1]⟩ hu
  rw [mul_zero, add_zero] at hy
  exact ⟨hx.1, hx.2, hy.1, hy.2, hz.1, hz.2⟩

/-- The curves of the path start on the top line. -/
theorem posCurlSlide_zero (u : ℝ) :
    posCurlSlide u 0 = ((1 - u) * (1 / 6) + u * (1 / 2), 0, 1) := by
  have h := posCurl_zero
  simp only [posCurl, Prod.mk.injEq] at h
  obtain ⟨h1, -, h3⟩ := h
  simp only [posCurlSlide, mul_zero, h1, h3, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- The curves of the path end on the bottom line. -/
theorem posCurlSlide_one (u : ℝ) :
    posCurlSlide u 1 = ((1 - u) * (1 / 6) + u * (1 / 2), 0, 0) := by
  have h := posCurl_seven
  simp only [posCurl, Prod.mk.injEq] at h
  obtain ⟨h1, -, h3⟩ := h
  simp only [posCurlSlide, mul_one, h1, h3, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- The path starts at the pushed curl. -/
theorem posCurlSlide_param_zero (t : ℝ) : posCurlSlide 0 t = posCurlPush 1 t := by
  simp only [posCurlSlide, posCurlPush, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- The path ends at the vertical strand over the point `x = 1/2`, directed downwards. -/
theorem posCurlSlide_param_one (t : ℝ) : posCurlSlide 1 t = strand (1 / 2) 1 true t := by
  simp only [posCurlSlide, strand, Prod.mk.injEq]
  refine ⟨by ring, by ring, by simp⟩

/-- A cut-off that vanishes at the two ends of the unit interval and is `1` on its middle
part. -/
noncomputable def posCurlCut (t : ℝ) : ℝ :=
  smoothStep (7 * t) * (1 - smoothStep (7 * t - 6))

/-- The cut-off is smooth. -/
theorem posCurlCut_contDiff : ContDiff ℝ ∞ posCurlCut :=
  (smoothStep_contDiff.comp (contDiff_const.mul contDiff_id)).mul
    (contDiff_const.sub (smoothStep_contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)))

/-- The cut-off is non-negative. -/
theorem posCurlCut_nonneg (t : ℝ) : 0 ≤ posCurlCut t :=
  mul_nonneg (smoothStep_nonneg _) (sub_nonneg.2 (smoothStep_le_one _))

/-- The cut-off is `1` between the times `1/3` and `2/3`. -/
theorem posCurlCut_eq_one {t : ℝ} (h : 1 / 3 ≤ t) (h' : t ≤ 2 / 3) : posCurlCut t = 1 := by
  rw [posCurlCut, smoothStep_of_ge (by linarith), smoothStep_of_le (by linarith)]
  norm_num

/-- The cut-off vanishes at the time `0`. -/
theorem posCurlCut_zero : posCurlCut 0 = 0 := by
  rw [posCurlCut, smoothStep_of_le (by norm_num)]
  simp

/-- The cut-off vanishes at the time `1`. -/
theorem posCurlCut_one : posCurlCut 1 = 0 := by
  rw [posCurlCut, smoothStep_of_ge (t := 7 * 1 - 6) (by norm_num)]
  simp

/-- Where the cut-off is not `1`, the curl comes down at unit rate. -/
theorem posCurlCut_eq_one_or (t : ℝ) : posCurlCut t = 1 ∨ posCurlDZ (7 * t) = -1 := by
  rcases le_or_gt t (1 / 3) with h | h
  · exact Or.inr (posCurlD_of_le (by linarith)).2
  rcases le_or_gt t (2 / 3) with h' | h'
  · exact Or.inl (posCurlCut_eq_one h.le h')
  · exact Or.inr (posCurlD_of_ge (by linarith)).2

/-- The frame that is carried from the pushed curl to the vertical strand: the blackboard
vector minus the velocity of the pushed curl, cut off near the two ends. -/
noncomputable def posCurlFrame (t : ℝ) : ℝ × ℝ × ℝ :=
  (-(posCurlCut t * (1 / 3 * (7 * posCurlDX (7 * t)))),
    -1 + posCurlCut t * (1 + 1 / 3 * (7 * posCurlDZ (7 * t))),
    -(posCurlCut t * (1 / 3 * (7 * posCurlDZ (7 * t)))))

/-- The carried frame is smooth. -/
theorem posCurlFrame_contDiff : ContDiff ℝ ∞ posCurlFrame := by
  have h7 : ContDiff ℝ ∞ fun t : ℝ => 7 * t := contDiff_const.mul contDiff_id
  have hP : ContDiff ℝ ∞ fun t : ℝ => 1 / 3 * (7 * posCurlDX (7 * t)) :=
    contDiff_const.mul (contDiff_const.mul (posCurlDX_contDiff.comp h7))
  have hQ : ContDiff ℝ ∞ fun t : ℝ => 1 / 3 * (7 * posCurlDZ (7 * t)) :=
    contDiff_const.mul (contDiff_const.mul (posCurlDZ_contDiff.comp h7))
  exact (posCurlCut_contDiff.mul hP).neg.prodMk
    ((contDiff_const.add (posCurlCut_contDiff.mul (contDiff_const.add hQ))).prodMk
      (posCurlCut_contDiff.mul hQ).neg)

/-- The carried frame starts as the blackboard vector. -/
theorem posCurlFrame_zero : posCurlFrame 0 = (0, -1, 0) := by
  simp [posCurlFrame, posCurlCut_zero]

/-- The carried frame ends as the blackboard vector. -/
theorem posCurlFrame_one : posCurlFrame 1 = (0, -1, 0) := by
  simp [posCurlFrame, posCurlCut_one]

/-- The frame differs from the blackboard vector by a multiple of the velocity of the pushed
curl. -/
theorem posCurlFrame_eq (t : ℝ) :
    posCurlFrame t =
      (1 : ℝ) • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) + (-posCurlCut t) • deriv (posCurlSlide 0) t := by
  rw [(posCurlSlide_hasDerivAt 0 t).deriv]
  simp only [posCurlFrame, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- The frame is tangent to no curve of the path from the pushed curl to the vertical strand. -/
theorem posCurlFrame_ne_smul {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (t r : ℝ) :
    posCurlFrame t ≠ r • deriv (posCurlSlide u) t := by
  rw [(posCurlSlide_hasDerivAt u t).deriv]
  intro h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  have h3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  simp only [posCurlFrame, Prod.smul_mk, smul_eq_mul] at h1 h2 h3
  have c0 := posCurlCut_nonneg t
  rcases posCurlCut_eq_one_or t with hc | hq
  · rw [hc] at h1 h2 h3
    have hr : r = 0 := by linear_combination h2 + h3
    rw [hr] at h1 h2
    rcases posCurlD_ne_zero (7 * t) with hP | hQ
    · exact hP (by linarith)
    · exact hQ (by linarith)
  · rw [hq] at h2 h3
    have hru : r * u = 7 / 4 := by linear_combination (7 / 4) * h2 + h3
    have hr : r = 1 - posCurlCut t := by linear_combination h2 + h3
    rw [hr] at hru
    nlinarith [mul_nonneg c0 hu.1, hu.2]

/-- On the vertical strand, no vector between the carried frame and the frame that makes one
full turn is vertical. -/
theorem posCurlFrame_segment_ne (t : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (r : ℝ) :
    posCurlFrame t + s • (turningFrame 1 t - posCurlFrame t) ≠
      r • deriv (posCurlSlide 1) t := by
  rw [(posCurlSlide_hasDerivAt 1 t).deriv]
  intro h
  have c0 := posCurlCut_nonneg t
  rcases le_or_gt t (1 / 3) with k | k
  · have h2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
    rw [turningFrame_of_le 1 k] at h2
    simp only [posCurlFrame, Prod.smul_mk, smul_eq_mul, Prod.mk_sub_mk, Prod.mk_add_mk,
      (posCurlD_of_le (show 7 * t ≤ 7 / 3 by linarith)).2] at h2
    nlinarith [mul_nonneg c0 (sub_nonneg.2 hs.2), hs.1, hs.2]
  rcases le_or_gt (2 / 3) t with k' | k'
  · have h2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
    rw [turningFrame_of_ge 1 k'] at h2
    simp only [posCurlFrame, Prod.smul_mk, smul_eq_mul, Prod.mk_sub_mk, Prod.mk_add_mk,
      (posCurlD_of_ge (show 14 / 3 ≤ 7 * t by linarith)).2] at h2
    nlinarith [mul_nonneg c0 (sub_nonneg.2 hs.2), hs.1, hs.2]
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  simp only [posCurlFrame, turningFrame, Int.cast_one, mul_one, Prod.smul_mk, smul_eq_mul,
    Prod.mk_sub_mk, Prod.mk_add_mk, posCurlCut_eq_one k.le k'.le, sub_self, zero_mul, mul_zero,
    one_mul] at h1 h2
  have S0 := smoothStep_pos k
  have S1 := smoothStep_lt_one k'
  have hpi := Real.pi_pos
  rcases le_or_gt t (3 / 7) with m | m
  · obtain ⟨e1, -⟩ := posCurlD_lower (show 5 / 3 ≤ 7 * t by linarith)
      (show 7 * t ≤ 13 / 3 by linarith)
    have hP : 0 ≤ posCurlDX (7 * t) := by rw [e1]; exact deriv_smoothStep_nonneg _
    have hS := smoothStep_lt_half (show t < 1 / 2 by linarith)
    have hsin : 0 < Real.sin (2 * Real.pi * smoothStep t) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
    have hs0 : s = 0 := by
      by_contra hne
      have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hne)
      nlinarith [mul_pos hspos hsin, mul_nonneg (sub_nonneg.2 hs.2) hP]
    rw [hs0] at h1 h2
    rcases posCurlD_ne_zero (7 * t) with hP' | hQ'
    · exact hP' (by linarith)
    · exact hQ' (by linarith)
  rcases le_or_gt t (4 / 7) with m' | m'
  · obtain ⟨e1, e2⟩ := posCurlD_lower (show 5 / 3 ≤ 7 * t by linarith)
      (show 7 * t ≤ 13 / 3 by linarith)
    have d0 : deriv smoothStep (7 * t - 2) = 0 := deriv_smoothStep_of_ge (by linarith)
    have s1 : smoothStep (7 * t - 2) = 1 := smoothStep_of_ge (by linarith)
    rw [(smoothHump_hasDerivAt (7 * t - 2)).deriv, d0, s1] at e2
    rw [e1, d0] at h1
    rw [e2] at h2
    have hss : s * Real.sin (2 * Real.pi * smoothStep t) = 0 := by linarith
    rcases mul_eq_zero.1 hss with hs0 | hsin
    · rw [hs0] at h2
      norm_num at h2
    · have hθ : 2 * Real.pi * smoothStep t - Real.pi = 0 := by
        refine (Real.sin_eq_zero_iff_of_lt_of_lt (by nlinarith) (by nlinarith)).1 ?_
        rw [Real.sin_sub_pi, hsin, neg_zero]
      have hcos : Real.cos (2 * Real.pi * smoothStep t) = -1 := by
        rw [show 2 * Real.pi * smoothStep t = Real.pi by linarith, Real.cos_pi]
      rw [hcos] at h2
      nlinarith [hs.1, hs.2]
  · obtain ⟨e1, -⟩ := posCurlD_upper (show 8 / 3 ≤ 7 * t by linarith)
      (show 7 * t ≤ 16 / 3 by linarith)
    have hP : posCurlDX (7 * t) ≤ 0 := by
      rw [e1]
      linarith [deriv_smoothStep_nonneg (7 * t - 4)]
    have hS := half_lt_smoothStep (show 1 / 2 < t by linarith)
    have hsin : Real.sin (2 * Real.pi * smoothStep t) < 0 := by
      have h' : 0 < Real.sin (2 * Real.pi * smoothStep t - Real.pi) :=
        Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
      rw [Real.sin_sub_pi] at h'
      linarith
    have hs0 : s = 0 := by
      by_contra hne
      have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hne)
      nlinarith [mul_pos hspos (neg_pos.2 hsin), mul_nonneg (sub_nonneg.2 hs.2) (neg_nonneg.2 hP)]
    rw [hs0] at h1 h2
    rcases posCurlD_ne_zero (7 * t) with hP' | hQ'
    · exact hP' (by linarith)
    · exact hQ' (by linarith)

/-- The curl run at seven times the speed is differentiable. -/
theorem posCurl_comp_differentiable : Differentiable ℝ fun t : ℝ => posCurl (7 * t) :=
  (posCurl_contDiff.comp (contDiff_const.mul contDiff_id)).differentiable (by simp)

/-- The first coordinate of the velocity of the curl run at seven times the speed. -/
theorem deriv_posCurl_comp_fst (t : ℝ) :
    (deriv (fun t : ℝ => posCurl (7 * t)) t).1 = 7 * posCurlDX (7 * t) := by
  rw [deriv_fst (posCurl_comp_differentiable t)]
  exact (posCurlX_comp_hasDerivAt t).deriv

/-- The third coordinate of the velocity of the curl run at seven times the speed. -/
theorem deriv_posCurl_comp_snd_snd (t : ℝ) :
    (deriv (fun t : ℝ => posCurl (7 * t)) t).2.2 = 7 * posCurlDZ (7 * t) := by
  rw [deriv_snd_snd (posCurl_comp_differentiable t)]
  exact (posCurlZ_comp_hasDerivAt t).deriv

/-- The velocity of the curl is nowhere parallel to the `y`-axis. -/
theorem deriv_posCurl_comp_ne (t : ℝ) :
    (deriv (fun t : ℝ => posCurl (7 * t)) t).1 ≠ 0 ∨
      (deriv (fun t : ℝ => posCurl (7 * t)) t).2.2 ≠ 0 := by
  rw [deriv_posCurl_comp_fst, deriv_posCurl_comp_snd_snd]
  rcases posCurlD_ne_zero (7 * t) with h | h
  · exact Or.inl (by positivity)
  · exact Or.inr (by positivity)

/-! ### The levels of the curl -/

/-- The curl passes the height `2` at the times `1`, `4` and `5` only. -/
theorem posCurlZ_eq_two_iff {τ : ℝ} :
    posCurlZ τ = 2 ↔ τ = 1 ∨ τ = 4 ∨ τ = 5 := by
  rcases le_or_gt τ (7 / 3) with h | h
  · rw [(posCurl_of_le h).2.2]
    constructor
    · intro e
      exact Or.inl (by linarith)
    · rintro (rfl | rfl | rfl) <;> norm_num at *
  rcases le_or_gt τ (11 / 3) with h' | h'
  · rw [(posCurl_lower (by linarith) (by linarith)).2.2]
    constructor
    · intro e
      exfalso
      rcases le_or_gt (8 / 3) τ with k | k
      · rw [smoothHump_of_ge (show 2 / 3 ≤ τ - 2 by linarith)] at e
        linarith
      · have := smoothHump_pos (show 0 < τ - 2 by linarith) (show τ - 2 < 1 by linarith)
        linarith
    · rintro (rfl | rfl | rfl) <;> norm_num at *
  rcases le_or_gt τ (14 / 3) with h'' | h''
  · rw [(posCurl_upper (by linarith) (by linarith)).2.2]
    constructor
    · intro e
      rcases le_or_gt τ (13 / 3) with k | k
      · rw [smoothHump_of_le (show τ - 4 ≤ 1 / 3 by linarith)] at e
        exact Or.inr (Or.inl (by linarith))
      · have := smoothHump_pos (show 0 < τ - 4 by linarith) (show τ - 4 < 1 by linarith)
        linarith
    · rintro (rfl | rfl | rfl)
      · norm_num at h
      · rw [smoothHump_of_le (by norm_num)]
        norm_num
      · norm_num at h''
  · rw [(posCurl_of_ge h''.le).2.2]
    constructor
    · intro e
      exact Or.inr (Or.inr (by linarith))
    · rintro (rfl | rfl | rfl) <;> norm_num at *

/-- The curl passes the height `1` at the times `2`, `3` and `6` only. -/
theorem posCurlZ_eq_one_iff {τ : ℝ} :
    posCurlZ τ = 1 ↔ τ = 2 ∨ τ = 3 ∨ τ = 6 := by
  rcases le_or_gt τ (7 / 3) with h | h
  · rw [(posCurl_of_le h).2.2]
    constructor
    · intro e
      exact Or.inl (by linarith)
    · rintro (rfl | rfl | rfl) <;> norm_num at *
  rcases le_or_gt τ (11 / 3) with h' | h'
  · rw [(posCurl_lower (by linarith) (by linarith)).2.2]
    constructor
    · intro e
      rcases le_or_gt (8 / 3) τ with k | k
      · rw [smoothHump_of_ge (show 2 / 3 ≤ τ - 2 by linarith)] at e
        exact Or.inr (Or.inl (by linarith))
      · have := smoothHump_pos (show 0 < τ - 2 by linarith) (show τ - 2 < 1 by linarith)
        linarith
    · rintro (rfl | rfl | rfl)
      · norm_num at h
      · rw [smoothHump_of_ge (by norm_num)]
        norm_num
      · norm_num at h'
  rcases le_or_gt τ (14 / 3) with h'' | h''
  · rw [(posCurl_upper (by linarith) (by linarith)).2.2]
    constructor
    · intro e
      exfalso
      rcases le_or_gt τ (13 / 3) with k | k
      · rw [smoothHump_of_le (show τ - 4 ≤ 1 / 3 by linarith)] at e
        linarith
      · have := smoothHump_pos (show 0 < τ - 4 by linarith) (show τ - 4 < 1 by linarith)
        linarith
    · rintro (rfl | rfl | rfl) <;> norm_num at *
  · rw [(posCurl_of_ge h''.le).2.2]
    constructor
    · intro e
      exact Or.inr (Or.inr (by linarith))
    · rintro (rfl | rfl | rfl) <;> norm_num at *

/-- On the stretches of the curl below its upper arch the height is less than `2`. -/
theorem posCurlZ_lt_two {τ : ℝ} (h : 1 < τ ∧ τ < 4 ∨ 5 < τ) : posCurlZ τ < 2 := by
  rcases h with ⟨h1, h4⟩ | h5
  · rcases le_or_gt τ (7 / 3) with k | k
    · rw [(posCurl_of_le k).2.2]
      linarith
    · rw [(posCurl_lower (by linarith) (by linarith)).2.2]
      rcases le_or_gt (8 / 3) τ with k' | k'
      · rw [smoothHump_of_ge (show 2 / 3 ≤ τ - 2 by linarith)]
        linarith
      · have := smoothHump_pos (show 0 < τ - 2 by linarith) (show τ - 2 < 1 by linarith)
        linarith
  · rw [(posCurl_of_ge (by linarith)).2.2]
    linarith

/-- At the time `1` the curl is at the point `(1/2, 0, 2)`. -/
theorem posCurl_one : posCurl 1 = (1 / 2, 0, 2) := by
  obtain ⟨e1, e2, e3⟩ := posCurl_of_le (show (1 : ℝ) ≤ 7 / 3 by norm_num)
  have h : smoothStep (1 - 1) = 0 := smoothStep_of_le (by norm_num)
  rw [posCurl, e1, e2, e3, h]
  norm_num

/-- At the time `4` the curl is at the point `(5/2, 0, 2)`. -/
theorem posCurl_four : posCurl 4 = (5 / 2, 0, 2) := by
  obtain ⟨e1, e2, e3⟩ := posCurl_lower (show (5 / 3 : ℝ) ≤ 4 by norm_num)
    (show (4 : ℝ) ≤ 13 / 3 by norm_num)
  have h : smoothStep (4 - 2) = 1 := smoothStep_of_ge (by norm_num)
  have h' : smoothHump (4 - 2) = 1 - (4 - 2) := smoothHump_of_ge (by norm_num)
  rw [posCurl, e1, e2, e3, h, h']
  norm_num

/-- At the time `5` the curl is at the point `(3/2, 0, 2)`. -/
theorem posCurl_five : posCurl 5 = (3 / 2, 0, 2) := by
  obtain ⟨e1, e2, e3⟩ := posCurl_of_ge (show (14 / 3 : ℝ) ≤ 5 by norm_num)
  have h : smoothStep (5 - 5) = 0 := smoothStep_of_le (by norm_num)
  rw [posCurl, e1, e2, e3, h]
  norm_num

/-- The velocity of the curl, run at an affine time, is nowhere parallel to the `y`-axis. -/
theorem deriv_posCurl_comp_affine_ne {m : ℝ} (hm : m ≠ 0) (b t : ℝ) :
    (deriv (fun t : ℝ => posCurl (m * t + b)) t).1 ≠ 0 ∨
      (deriv (fun t : ℝ => posCurl (m * t + b)) t).2.2 ≠ 0 := by
  have hd : Differentiable ℝ fun t : ℝ => posCurl (m * t + b) :=
    (posCurl_contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)).differentiable
      (by simp)
  have hx : HasDerivAt (fun t : ℝ => posCurlX (m * t + b)) (m * posCurlDX (m * t + b)) t := by
    have h := (posCurlX_hasDerivAt (m * t + b)).comp t
      (((hasDerivAt_id t).const_mul m).add_const b)
    rw [mul_one, mul_comm] at h
    exact h
  have hz : HasDerivAt (fun t : ℝ => posCurlZ (m * t + b)) (m * posCurlDZ (m * t + b)) t := by
    have h := (posCurlZ_hasDerivAt (m * t + b)).comp t
      (((hasDerivAt_id t).const_mul m).add_const b)
    rw [mul_one, mul_comm] at h
    exact h
  rw [deriv_fst (hd t), deriv_snd_snd (hd t)]
  have ex : deriv (fun s : ℝ => (posCurl (m * s + b)).1) t = m * posCurlDX (m * t + b) :=
    hx.deriv
  have ez : deriv (fun s : ℝ => (posCurl (m * s + b)).2.2) t = m * posCurlDZ (m * t + b) :=
    hz.deriv
  rw [ex, ez]
  rcases posCurlD_ne_zero (m * t + b) with h | h
  · exact Or.inl (mul_ne_zero hm h)
  · exact Or.inr (mul_ne_zero hm h)

end TangleB.Curve
