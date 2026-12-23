/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.TwistCurl
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# An explicit curl

The curl used to carry a full turn through the wall is given by explicit formulas: its first
coordinate is the cubic `4 s³ / 3 - s / 4` near the origin, cut off to the identity, with the
two turning points `∓ 1 / 4`; its second coordinate is `|s|` near the turning points; its height
is linear on `[-3 / 2, 3 / 2]`.

## Main definitions

* `Skein.KRel.curlBump a b`: a smooth even function, `1` on `[-a, a]`, `0` off `(-b, b)`,
  nonincreasing on the positive half-line.
* `Skein.KRel.curlFst`, `Skein.KRel.curlSnd`, `Skein.KRel.curlHeight η`: the three coordinates
  of the curl.
-/

open scoped ContDiff
open Set

noncomputable section

namespace Skein.KRel

/-! ### The plateau function -/

/-- A smooth even function which is `1` on `[-a, a]` and `0` off `(-b, b)`, for `a < b`. -/
def curlBump (a b s : ℝ) : ℝ :=
  Real.smoothTransition ((b - s) / (b - a)) * Real.smoothTransition ((b + s) / (b - a))

theorem contDiff_curlBump (a b : ℝ) : ContDiff ℝ ∞ (curlBump a b) := by
  unfold curlBump
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem curlBump_neg (a b s : ℝ) : curlBump a b (-s) = curlBump a b s := by
  unfold curlBump
  rw [mul_comm, sub_neg_eq_add, ← sub_eq_add_neg]

theorem curlBump_nonneg (a b s : ℝ) : 0 ≤ curlBump a b s :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem curlBump_le_one (a b s : ℝ) : curlBump a b s ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

theorem curlBump_eq_one {a b s : ℝ} (hab : a < b) (hs : |s| ≤ a) : curlBump a b s = 1 := by
  have hba : 0 < b - a := sub_pos.2 hab
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  unfold curlBump
  rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, one_mul]
  · rw [le_div_iff₀ hba]
    linarith
  · rw [le_div_iff₀ hba]
    linarith

theorem curlBump_eq_zero {a b s : ℝ} (hab : a < b) (hs : b ≤ |s|) : curlBump a b s = 0 := by
  have hba : 0 < b - a := sub_pos.2 hab
  unfold curlBump
  rcases le_abs.1 hs with h | h
  · rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le
  · rw [Real.smoothTransition.zero_of_nonpos (x := (b + s) / (b - a)), mul_zero]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le

/-- On the positive half-line the plateau function is the smooth transition of the first
factor. -/
theorem curlBump_of_nonneg {a b s : ℝ} (ha : 0 ≤ a) (hab : a < b) (hs : 0 ≤ s) :
    curlBump a b s = Real.smoothTransition ((b - s) / (b - a)) := by
  have hba : 0 < b - a := sub_pos.2 hab
  unfold curlBump
  rw [Real.smoothTransition.one_of_one_le (x := (b + s) / (b - a)), mul_one]
  rw [le_div_iff₀ hba]
  linarith

/-- The derivative of the plateau function is nonpositive on the positive half-line. -/
theorem deriv_curlBump_nonpos {a b s : ℝ} (ha : 0 ≤ a) (hab : a < b) (hs : 0 < s) :
    deriv (curlBump a b) s ≤ 0 := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hev : curlBump a b =ᶠ[nhds s] fun s => Real.smoothTransition ((b - s) / (b - a)) := by
    filter_upwards [Ioi_mem_nhds hs] with x hx
    exact curlBump_of_nonneg ha hab (le_of_lt hx)
  rw [hev.deriv_eq]
  refine Antitone.deriv_nonpos fun x y hxy => Real.smoothTransition.monotone ?_
  exact div_le_div_of_nonneg_right (by linarith) hba.le

/-- The derivative of the plateau function is nonnegative on the negative half-line. -/
theorem deriv_curlBump_nonneg {a b s : ℝ} (ha : 0 ≤ a) (hab : a < b) (hs : s < 0) :
    0 ≤ deriv (curlBump a b) s := by
  have h : curlBump a b = fun x => curlBump a b (-x) := funext fun x => (curlBump_neg a b x).symm
  rw [h, deriv_comp_neg]
  have := deriv_curlBump_nonpos ha hab (neg_pos.2 hs)
  linarith

/-! ### The coordinates of the curl -/

/-- The cubic `4 s³ / 3 - s / 4`, with the critical points `∓ 1 / 4`. -/
def curlCubic (s : ℝ) : ℝ :=
  4 / 3 * s ^ 3 - s / 4

/-- The first coordinate of the curl: the cubic on `[-5 / 8, 5 / 8]`, the identity off
`(-3 / 4, 3 / 4)`. -/
def curlFst (s : ℝ) : ℝ :=
  s + curlBump (5 / 8) (3 / 4) s * (curlCubic s - s)

/-- The second coordinate of the curl: `|s|` for `1 / 8 ≤ |s| ≤ 5 / 8`, zero off
`(-3 / 4, 3 / 4)`. -/
def curlSnd (s : ℝ) : ℝ :=
  curlBump (5 / 8) (3 / 4) s * ((2 * Real.smoothTransition (4 * s + 1 / 2) - 1) * s)

/-- The height of the curl: `η s / 2` on `[-3 / 2, 3 / 2]`, zero off `(-2, 2)`. -/
def curlHeight (η s : ℝ) : ℝ :=
  η / 2 * (curlBump (3 / 2) 2 s * s)

theorem contDiff_curlCubic : ContDiff ℝ ∞ curlCubic := by
  unfold curlCubic
  fun_prop

theorem contDiff_curlFst : ContDiff ℝ ∞ curlFst := by
  unfold curlFst
  exact contDiff_id.add ((contDiff_curlBump _ _).mul (contDiff_curlCubic.sub contDiff_id))

theorem contDiff_curlSnd : ContDiff ℝ ∞ curlSnd := by
  unfold curlSnd
  have h : ContDiff ℝ ∞ fun s : ℝ => Real.smoothTransition (4 * s + 1 / 2) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  exact (contDiff_curlBump _ _).mul (((contDiff_const.mul h).sub contDiff_const).mul contDiff_id)

theorem contDiff_curlHeight (η : ℝ) : ContDiff ℝ ∞ (curlHeight η) := by
  unfold curlHeight
  exact contDiff_const.mul ((contDiff_curlBump _ _).mul contDiff_id)

/-! ### Values on the pieces -/

theorem curlFst_of_abs_le {s : ℝ} (hs : |s| ≤ 5 / 8) : curlFst s = curlCubic s := by
  unfold curlFst
  rw [curlBump_eq_one (by norm_num) hs]
  ring

theorem curlFst_of_le_abs {s : ℝ} (hs : 3 / 4 ≤ |s|) : curlFst s = s := by
  unfold curlFst
  rw [curlBump_eq_zero (by norm_num) hs]
  ring

theorem curlSnd_of_le_abs {s : ℝ} (hs : 3 / 4 ≤ |s|) : curlSnd s = 0 := by
  unfold curlSnd
  rw [curlBump_eq_zero (by norm_num) hs, zero_mul]

theorem curlSnd_of_mem_neg {s : ℝ} (h1 : -(5 / 8) ≤ s) (h2 : s ≤ -(1 / 8)) : curlSnd s = -s := by
  unfold curlSnd
  rw [curlBump_eq_one (by norm_num) (abs_le.2 ⟨h1, by linarith⟩),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem curlSnd_of_mem_pos {s : ℝ} (h1 : 1 / 8 ≤ s) (h2 : s ≤ 5 / 8) : curlSnd s = s := by
  unfold curlSnd
  rw [curlBump_eq_one (by norm_num) (abs_le.2 ⟨by linarith, h2⟩),
    Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem curlHeight_of_abs_le (η : ℝ) {s : ℝ} (hs : |s| ≤ 3 / 2) : curlHeight η s = η / 2 * s := by
  unfold curlHeight
  rw [curlBump_eq_one (by norm_num) hs, one_mul]

theorem curlHeight_of_le_abs (η : ℝ) {s : ℝ} (hs : 2 ≤ |s|) : curlHeight η s = 0 := by
  unfold curlHeight
  rw [curlBump_eq_zero (by norm_num) hs, zero_mul, mul_zero]

theorem abs_curlHeight_le {η : ℝ} (hη : 0 ≤ η) (s : ℝ) : |curlHeight η s| ≤ η := by
  by_cases hs : 2 ≤ |s|
  · rw [curlHeight_of_le_abs η hs, abs_zero]
    exact hη
  · unfold curlHeight
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ η / 2),
      abs_of_nonneg (curlBump_nonneg _ _ _)]
    have h1 : curlBump (3 / 2) 2 s * |s| ≤ 1 * 2 :=
      mul_le_mul (curlBump_le_one _ _ _) (not_le.1 hs).le (abs_nonneg _) zero_le_one
    nlinarith

end Skein.KRel
