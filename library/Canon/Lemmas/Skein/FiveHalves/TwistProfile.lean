/-
The periodic profile of two half twists of the zigzag band in the torus chart.
-/
import Canon.Lemmas.Skein.HopfQuadruple
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Skein.Kauffman

/-!
# The profile of two half twists

The band of the knot `L₀` of `Canon.Lemmas.Skein.HopfTriple` runs, before the torus chart, along
the zigzag `y - x = zig (x + y)` in the plane `z = 0`.  In the cube `[-3, 3]³` about the origin
and its translates this is the standard `0`-smoothing: the arc `v = smoothAbs u` and, coming
from the neighbouring period, the arc `v = -smoothAbs u`, in the coordinates `u = x + y`,
`v = y - x`.

Here are the two functions which turn these two arcs about each other by a full turn: with
`r = smoothAbs u` and `θ = twistAngle u`, the first arc becomes `v = r cos θ`, `z = r sin θ` and
the second `v = -r cos θ`, `z = -r sin θ`.  The displacement `(r (cos θ - 1), r sin θ)` vanishes
for `u² ≥ 1`; `Skein.HopfTriple.twist` repeats it with period `20` in `u`, with the opposite sign
after half a period.

## Main definitions and results

* `Skein.HopfTriple.twistArc`: the displacement `(r (cos θ - 1), r sin θ)`.
* `Skein.HopfTriple.twist`: its periodic repetition, a smooth function with
  `twist (u + 10) = -twist u` (`Skein.HopfTriple.twist_add_ten`), equal to `twistArc u` for
  `|u| ≤ 17/2` (`Skein.HopfTriple.twist_of_abs_le`).
* `Skein.HopfTriple.one_le_abs_zig_add_twist_sub`: where the second coordinate of `twist`
  vanishes, the twisted zigzag stays at distance at least `1` from the multiples of `10`.
-/

open scoped ContDiff

noncomputable section

namespace Skein.HopfTriple

/-- Outside the interval `(-1, 1)` the twisted strip has turned by a multiple of a full turn. -/
theorem cos_sin_twistAngle_of_one_le {t : ℝ} (h : 1 ≤ |t|) :
    Real.cos (twistAngle t) = 1 ∧ Real.sin (twistAngle t) = 0 := by
  rcases le_abs'.1 h with h | h
  · have e : twistAngle t = 0 := by
      unfold twistAngle
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
    rw [e, Real.cos_zero, Real.sin_zero]
    exact ⟨rfl, rfl⟩
  · have e : twistAngle t = 2 * Real.pi := by
      unfold twistAngle
      rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]
    rw [e, Real.cos_two_pi, Real.sin_two_pi]
    exact ⟨rfl, rfl⟩

/-- The angle of the twisted strip is a smooth function. -/
theorem contDiff_twistAngle : ContDiff ℝ ∞ twistAngle :=
  contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2))

/-- The angles of the twisted strip at `t` and at `-t` add up to a full turn. -/
theorem twistAngle_neg (t : ℝ) : twistAngle (-t) = 2 * Real.pi - twistAngle t := by
  unfold twistAngle
  rw [show (-t + 1) / 2 = 1 - (t + 1) / 2 by ring, Real.smoothTransition_one_sub]
  ring

/-- The cosine of the angle of the twisted strip is an even function. -/
theorem cos_twistAngle_neg (t : ℝ) : Real.cos (twistAngle (-t)) = Real.cos (twistAngle t) := by
  rw [twistAngle_neg, Real.cos_two_pi_sub]

/-- The sine of the angle of the twisted strip is an odd function. -/
theorem sin_twistAngle_neg (t : ℝ) : Real.sin (twistAngle (-t)) = -Real.sin (twistAngle t) := by
  rw [twistAngle_neg, Real.sin_two_pi_sub]

/-- The rounded absolute value is an even function. -/
theorem smoothAbs_neg (u : ℝ) : smoothAbs (-u) = smoothAbs u := by
  unfold smoothAbs
  rw [neg_mul_neg]

/-- The rounded absolute value is at least `1`. -/
theorem one_le_smoothAbs (u : ℝ) : 1 ≤ smoothAbs u :=
  Real.one_le_sqrt_mul_self_add_smoothTransition u

/-- The rounded absolute value exceeds the absolute value by at most `1`. -/
theorem smoothAbs_le (u : ℝ) : smoothAbs u ≤ |u| + 1 :=
  Real.sqrt_mul_self_add_smoothTransition_le u

/-- The rounded absolute value is smooth. -/
theorem contDiff_smoothAbs : ContDiff ℝ ∞ smoothAbs :=
  Real.contDiff_sqrt_mul_self_add_smoothTransition

/-- The displacement of the arc `v = smoothAbs u`, `z = 0` when it is turned about the line
`v = z = 0` by the angle `twistAngle u`: its first coordinate is the displacement of `v`, its
second the displacement of `z`. -/
def twistArc (u : ℝ) : ℝ × ℝ :=
  (smoothAbs u * (Real.cos (twistAngle u) - 1), smoothAbs u * Real.sin (twistAngle u))

/-- The displacement vanishes outside the interval `(-1, 1)`. -/
theorem twistArc_of_one_le {u : ℝ} (h : 1 ≤ |u|) : twistArc u = 0 := by
  obtain ⟨hc, hs⟩ := cos_sin_twistAngle_of_one_le h
  unfold twistArc
  rw [hc, hs, sub_self, mul_zero]
  rfl

/-- The displacement is smooth. -/
theorem contDiff_twistArc : ContDiff ℝ ∞ twistArc :=
  (contDiff_smoothAbs.mul ((Real.contDiff_cos.comp contDiff_twistAngle).sub contDiff_const)).prodMk
    (contDiff_smoothAbs.mul (Real.contDiff_sin.comp contDiff_twistAngle))

/-- The first coordinate of the displacement is at most `4` in absolute value. -/
theorem abs_twistArc_fst_le (u : ℝ) : |(twistArc u).1| ≤ 4 := by
  rcases le_or_gt 1 |u| with h | h
  · rw [twistArc_of_one_le h]
    simp
  · have h1 := smoothAbs_le u
    have h2 := one_le_smoothAbs u
    have h3 := Real.neg_one_le_cos (twistAngle u)
    have h4 := Real.cos_le_one (twistAngle u)
    show |smoothAbs u * (Real.cos (twistAngle u) - 1)| ≤ 4
    rw [abs_le]
    constructor <;> nlinarith

/-- One period of the twist: the displacement near `u = 0` and its opposite near `u = 10`. -/
def twistProfile (u : ℝ) : ℝ × ℝ :=
  twistArc u - twistArc (u - 10)

/-- For `u ≤ 9` the twist profile is the displacement. -/
theorem twistProfile_of_le {u : ℝ} (h : u ≤ 9) : twistProfile u = twistArc u := by
  rw [twistProfile, twistArc_of_one_le (u := u - 10), sub_zero]
  rw [abs_of_nonpos (by linarith)]
  linarith

/-- For `u ≥ 1` the twist profile is the opposite of the displacement, moved by `10`. -/
theorem twistProfile_of_ge {u : ℝ} (h : 1 ≤ u) : twistProfile u = -twistArc (u - 10) := by
  rw [twistProfile, twistArc_of_one_le (u := u), zero_sub]
  rw [abs_of_nonneg (by linarith)]
  exact h

/-- The twist profile is smooth. -/
theorem contDiff_twistProfile : ContDiff ℝ ∞ twistProfile :=
  contDiff_twistArc.sub (contDiff_twistArc.comp (contDiff_id.sub contDiff_const))

/-- The twist of period `20`: the displacement `twistArc` near `u = 0`, its opposite near
`u = 10`, and zero in between. -/
def twist (u : ℝ) : ℝ × ℝ :=
  twistProfile (20 * ((u - 5) / 20 - round ((u - 5) / 20)) + 5)

/-- The twist profile and its translate by one period agree where two consecutive periods
overlap: both vanish there. -/
theorem twist_compat (x : ℝ) (h1 : 13 / 40 ≤ x) (h2 : x ≤ 1 - 13 / 40) :
    twistProfile (20 * (x - 1) + 5) = twistProfile (20 * x + 5) := by
  rw [twistProfile_of_le (by linarith), twistProfile_of_ge (by linarith),
    twistArc_of_one_le, twistArc_of_one_le, neg_zero]
  · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonpos (by linarith)]; linarith

/-- The twist is smooth. -/
theorem contDiff_twist : ContDiff ℝ ∞ twist :=
  (Real.contDiff_comp_sub_round (f := fun x => twistProfile (20 * x + 5))
    (contDiff_twistProfile.comp ((contDiff_const.mul contDiff_id).add contDiff_const))
    (by norm_num) twist_compat).comp ((contDiff_id.sub contDiff_const).div_const 20)

/-- On the interval `[-5, 15]` the twist is the twist profile. -/
theorem twist_of_mem {u : ℝ} (h1 : -5 ≤ u) (h2 : u ≤ 15) : twist u = twistProfile u := by
  have h : |(u - 5) / 20| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> linarith
  have := Real.comp_sub_round_eq_self (fun x => twistProfile (20 * x + 5)) (by norm_num)
    twist_compat h
  rw [twist, this]
  congr 1
  ring

/-- The twist has period `20`. -/
theorem twist_add_int (u : ℝ) (k : ℤ) : twist (u + 20 * k) = twist u := by
  have := Real.comp_sub_round_add_int (fun x => twistProfile (20 * x + 5)) ((u - 5) / 20) k
  rw [twist, twist, ← this]
  have e : (u + 20 * k - 5) / 20 = (u - 5) / 20 + k := by ring
  rw [e]

/-- Near `u = 0` the twist is the displacement. -/
theorem twist_of_abs_le {u : ℝ} (h : |u| ≤ 17 / 2) : twist u = twistArc u := by
  rw [abs_le] at h
  rcases le_or_gt (-5) u with h5 | h5
  · rw [twist_of_mem h5 (by linarith), twistProfile_of_le (by linarith)]
  · have := twist_add_int u 1
    simp only [Int.cast_one, mul_one] at this
    rw [← this, twist_of_mem (by linarith) (by linarith), twistProfile_of_ge (by linarith),
      twistArc_of_one_le (u := u), twistArc_of_one_le, neg_zero]
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith)]; linarith

/-- Shifting by half a period changes the sign of the twist. -/
theorem twist_add_ten (u : ℝ) : twist (u + 10) = -twist u := by
  obtain ⟨k, hk1, hk2⟩ := exists_int_mem u
  have e1 : twist u = twist (u - 20 * k) := by
    have := twist_add_int (u - 20 * k) k
    rw [← this]; congr 1; ring
  have e2 : twist (u + 10) = twist (u - 20 * k + 10) := by
    have := twist_add_int (u - 20 * k + 10) k
    rw [← this]; congr 1; ring
  rw [e1, e2]
  set w := u - 20 * k
  rcases le_or_gt w 5 with h5 | h5
  · rw [twist_of_mem (u := w + 10) (by linarith) (by linarith), twist_of_mem hk1 hk2,
      twistProfile_of_ge (u := w + 10) (by linarith), twistProfile_of_le (u := w) (by linarith),
      add_sub_cancel_right]
  · have := twist_add_int (w - 10) 1
    simp only [Int.cast_one, mul_one] at this
    rw [show w + 10 = w - 10 + 20 by ring, this,
      twist_of_mem (u := w - 10) (by linarith) (by linarith), twist_of_mem hk1 hk2,
      twistProfile_of_le (u := w - 10) (by linarith), twistProfile_of_ge (u := w) (by linarith),
      neg_neg]

/-- Shifting by an even multiple of `10` does not change the twist; shifting by an odd multiple
changes its sign. -/
theorem twist_add_ten_mul (u : ℝ) (k : ℤ) :
    twist (u + 10 * k) = if Even k then twist u else -twist u := by
  rcases Int.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
  · rw [if_pos ⟨j, hj⟩, hj]
    have := twist_add_int u j
    rw [← this]; congr 1; push_cast; ring
  · rw [if_neg (Int.not_even_iff_odd.2 ⟨j, hj⟩), hj]
    have h1 := twist_add_int (u + 10) j
    have h2 := twist_add_ten u
    rw [← h2, ← h1]; congr 1; push_cast; ring

/-- The first coordinate of the twist is at most `4` in absolute value. -/
theorem abs_twist_fst_le (u : ℝ) : |(twist u).1| ≤ 4 := by
  obtain ⟨k, hk1, hk2⟩ := exists_int_mem u
  have e1 : twist u = twist (u - 20 * k) := by
    have := twist_add_int (u - 20 * k) k
    rw [← this]; congr 1; ring
  rw [e1, twist_of_mem hk1 hk2]
  set w := u - 20 * k
  rcases le_or_gt w 5 with h5 | h5
  · rw [twistProfile_of_le (by linarith)]
    exact abs_twistArc_fst_le w
  · rw [twistProfile_of_ge (by linarith), Prod.fst_neg, abs_neg]
    exact abs_twistArc_fst_le (w - 10)

end Skein.HopfTriple
