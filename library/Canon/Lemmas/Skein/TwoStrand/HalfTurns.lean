/-
Two half turns: the angle function of the normal form of the two-strand twist.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Two half turns

The angle function `Skein.TwoStrand.halfTurns` makes one full turn in two halves: it is `0` up
to `-9/8`, rises to `π` in the window `|u + 1| < 1/8`, stays `π` up to `7/8`, and rises to `2π`
in the window `|u - 1| < 1/8`.  The flat two-braid whose strands run at the angles
`halfTurns u` and `halfTurns u + π` about the axis therefore has its two crossings in the two
windows, the first strand on top in the first window and below in the second.
-/

open Real
open scoped ContDiff

noncomputable section

namespace Skein.TwoStrand

/-- The angle function of two half turns, one in each of the windows `|u + 1| < 1/8` and
`|u - 1| < 1/8`. -/
def halfTurns (u : ℝ) : ℝ :=
  π * smoothTransition (4 * (u + 1) + 1 / 2) + π * smoothTransition (4 * (u - 1) + 1 / 2)

/-- The angle function of two half turns is smooth. -/
theorem contDiff_halfTurns : ContDiff ℝ ∞ halfTurns := by
  unfold halfTurns
  exact (contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop))).add
    (contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop)))

/-- Below the first window the angle is `0`. -/
theorem halfTurns_of_le {u : ℝ} (h : u ≤ -9 / 8) : halfTurns u = 0 := by
  unfold halfTurns
  rw [smoothTransition.zero_of_nonpos (by linarith), smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- Between the two windows the angle is a half turn. -/
theorem halfTurns_of_mem {u : ℝ} (h₁ : -7 / 8 ≤ u) (h₂ : u ≤ 7 / 8) : halfTurns u = π := by
  unfold halfTurns
  rw [smoothTransition.one_of_one_le (by linarith), smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- Above the second window the angle is a full turn. -/
theorem halfTurns_of_ge {u : ℝ} (h : 9 / 8 ≤ u) : halfTurns u = 2 * π := by
  unfold halfTurns
  rw [smoothTransition.one_of_one_le (by linarith), smoothTransition.one_of_one_le (by linarith)]
  ring

/-- In the first window the angle lies strictly between `0` and `π`. -/
theorem halfTurns_mem_of_abs_add_lt {u : ℝ} (h : |u + 1| < 1 / 8) :
    0 < halfTurns u ∧ halfTurns u < π := by
  rw [abs_lt] at h
  unfold halfTurns
  rw [smoothTransition.zero_of_nonpos (x := 4 * (u - 1) + 1 / 2) (by linarith)]
  have h0 := smoothTransition.pos_of_pos (x := 4 * (u + 1) + 1 / 2) (by linarith)
  have h1 := smoothTransition.lt_one_of_lt_one (x := 4 * (u + 1) + 1 / 2) (by linarith)
  have hπ := pi_pos
  constructor <;> nlinarith

/-- In the second window the angle lies strictly between `π` and `2π`. -/
theorem halfTurns_mem_of_abs_sub_lt {u : ℝ} (h : |u - 1| < 1 / 8) :
    π < halfTurns u ∧ halfTurns u < 2 * π := by
  rw [abs_lt] at h
  unfold halfTurns
  rw [smoothTransition.one_of_one_le (x := 4 * (u + 1) + 1 / 2) (by linarith)]
  have h0 := smoothTransition.pos_of_pos (x := 4 * (u - 1) + 1 / 2) (by linarith)
  have h1 := smoothTransition.lt_one_of_lt_one (x := 4 * (u - 1) + 1 / 2) (by linarith)
  have hπ := pi_pos
  constructor <;> nlinarith

/-- Off the two windows the angle is a multiple of `π`: the cosine is `1` outside and `-1`
between the windows, the sine vanishes. -/
theorem cos_halfTurns_of_le {u : ℝ} (h : u ≤ -9 / 8) : cos (halfTurns u) = 1 := by
  rw [halfTurns_of_le h, cos_zero]

/-- Between the two windows the cosine of the angle is `-1`. -/
theorem cos_halfTurns_of_mem {u : ℝ} (h₁ : -7 / 8 ≤ u) (h₂ : u ≤ 7 / 8) :
    cos (halfTurns u) = -1 := by
  rw [halfTurns_of_mem h₁ h₂, cos_pi]

/-- Above the second window the cosine of the angle is `1`. -/
theorem cos_halfTurns_of_ge {u : ℝ} (h : 9 / 8 ≤ u) : cos (halfTurns u) = 1 := by
  rw [halfTurns_of_ge h, cos_two_pi]

/-- Below the first window the sine of the angle vanishes. -/
theorem sin_halfTurns_of_le {u : ℝ} (h : u ≤ -9 / 8) : sin (halfTurns u) = 0 := by
  rw [halfTurns_of_le h, sin_zero]

/-- Between the two windows the sine of the angle vanishes. -/
theorem sin_halfTurns_of_mem {u : ℝ} (h₁ : -7 / 8 ≤ u) (h₂ : u ≤ 7 / 8) :
    sin (halfTurns u) = 0 := by
  rw [halfTurns_of_mem h₁ h₂, sin_pi]

/-- Above the second window the sine of the angle vanishes. -/
theorem sin_halfTurns_of_ge {u : ℝ} (h : 9 / 8 ≤ u) : sin (halfTurns u) = 0 := by
  rw [halfTurns_of_ge h, sin_two_pi]

/-- In the first window the sine of the angle is positive. -/
theorem sin_halfTurns_pos {u : ℝ} (h : |u + 1| < 1 / 8) : 0 < sin (halfTurns u) :=
  sin_pos_of_pos_of_lt_pi (halfTurns_mem_of_abs_add_lt h).1 (halfTurns_mem_of_abs_add_lt h).2

/-- In the second window the sine of the angle is negative. -/
theorem sin_halfTurns_neg {u : ℝ} (h : |u - 1| < 1 / 8) : sin (halfTurns u) < 0 := by
  have h1 := halfTurns_mem_of_abs_sub_lt h
  have h2 : sin (halfTurns u - π) = -sin (halfTurns u) := sin_sub_pi _
  have h3 : 0 < sin (halfTurns u - π) :=
    sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  linarith

/-- Off the interval `[-5/2, 5/2]` the angle is `0` or a full turn. -/
theorem cos_halfTurns_of_abs_ge {u : ℝ} (h : 9 / 8 ≤ |u|) : cos (halfTurns u) = 1 := by
  rcases le_abs.1 h with h | h
  · exact cos_halfTurns_of_ge h
  · exact cos_halfTurns_of_le (by linarith)

/-- Outside both windows, for `9 / 8 ≤ |u|`, the sine of the angle vanishes. -/
theorem sin_halfTurns_of_abs_ge {u : ℝ} (h : 9 / 8 ≤ |u|) : sin (halfTurns u) = 0 := by
  rcases le_abs.1 h with h | h
  · exact sin_halfTurns_of_ge h
  · exact sin_halfTurns_of_le (by linarith)

end Skein.TwoStrand
