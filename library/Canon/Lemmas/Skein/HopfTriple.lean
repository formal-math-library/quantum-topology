/-
Explicit framed links in Euclidean three-space: the Hopf link with its two smoothings.
-/
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Skein.TorusChart
import Canon.Manifold.Orientation.Euclidean
import Canon.Skein.FramedLink
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The Hopf link and its two smoothings

This file constructs explicit framed links in `ℝ³` which differ only inside an embedded cube,
where they are standard pictures.  All of them are drawn on a torus of revolution, through the
periodic chart `Skein.TorusChart.torusChart`.

The three links `L₊`, `L₀`, `L∞` are in the cube the standard crossing, its `0`-smoothing and
its `∞`-smoothing:

* `L₊` is the union of a band around a meridian of the torus and a band around its outer
  equator; at the point where the two bands cross, the meridian band is pushed off the torus to
  the outside and the equator band to the inside.  The two core circles form a Hopf link.
* `L₀` is a band in the torus which winds once around the torus in each direction, and `L∞` is
  its mirror image in the plane of the meridian.

The standard pictures are written out in coordinates `(x, y, z) = (p 0, p 1, p 2)`, with the
hill `x ↦ smoothTransition (1 - x²)` and the rounded absolute value
`u ↦ √(u² + smoothTransition (2 - u²))`, so that this file does not depend on a particular
packaging of them.

## Main definitions and results

* `Skein.HopfTriple.plusBands`, `Skein.HopfTriple.zeroBands`, `Skein.HopfTriple.inftyBands`:
  the band parametrisations, and `Skein.HopfTriple.isBandFamily_plusBands` and its two
  companions: they are families of pairwise disjoint embedded annuli.
* `Skein.HopfTriple.plusLink`, `Skein.HopfTriple.zeroLink`, `Skein.HopfTriple.inftyLink`: the
  three framed links.
* `Skein.HopfTriple.contMDiff_torusChart`, `Skein.HopfTriple.preserves_torusChart`,
  `Skein.HopfTriple.injOn_torusChart`: the chart is smooth, preserves the standard orientation of
  `ℝ³` and is injective on the cube `[-3, 3]³`.
* `Skein.HopfTriple.bandSet_plusBands_inter`, `Skein.HopfTriple.bandSet_zeroBands_inter`,
  `Skein.HopfTriple.bandSet_inftyBands_inter`: inside the image of the cube the three links are
  the images of the three standard pictures.
* `Skein.HopfTriple.bandSet_plusBands_diff_eq_zeroBands`,
  `Skein.HopfTriple.bandSet_plusBands_diff_eq_inftyBands`: outside the image of the cube the
  three links coincide.
* `Skein.HopfTriple.plusBands_zero_apply`, `Skein.HopfTriple.plusBands_one_apply`: the two bands
  of the standard crossing are, through the chart, pieces of the two bands of `L₊`, run through
  lengthwise.
-/

open scoped ContDiff Manifold Real

noncomputable section

/-! ### Two profile functions -/

namespace Real

/-- The smooth hill `x ↦ smoothTransition (1 - x²)` vanishes for `|x| ≥ 1`. -/
theorem smoothTransition_one_sub_mul_self_eq_zero {x : ℝ} (h : 1 ≤ |x|) :
    Real.smoothTransition (1 - x * x) = 0 := by
  rw [Real.smoothTransition.zero_iff_nonpos, sub_nonpos, ← abs_mul_abs_self]
  nlinarith [abs_nonneg x]

/-- The smooth hill `x ↦ smoothTransition (1 - x²)` is positive for `|x| < 1`. -/
theorem smoothTransition_one_sub_mul_self_pos {x : ℝ} (h : |x| < 1) :
    0 < Real.smoothTransition (1 - x * x) := by
  refine Real.smoothTransition.pos_of_pos ?_
  rw [← abs_mul_abs_self]
  nlinarith [abs_nonneg x]

/-- The smooth hill `x ↦ smoothTransition (1 - x²)` is smooth. -/
theorem contDiff_smoothTransition_one_sub_mul_self :
    ContDiff ℝ ∞ fun x : ℝ => Real.smoothTransition (1 - x * x) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.mul contDiff_id))

/-- The radicand of the rounded absolute value `u ↦ √(u² + smoothTransition (2 - u²))` is
positive. -/
theorem mul_self_add_smoothTransition_pos (u : ℝ) :
    0 < u * u + Real.smoothTransition (2 - u * u) := by
  rcases le_or_gt 1 (u * u) with h | h
  · linarith [Real.smoothTransition.nonneg (2 - u * u)]
  · have : Real.smoothTransition (2 - u * u) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    rw [this]
    nlinarith [mul_self_nonneg u]

/-- The rounded absolute value `u ↦ √(u² + smoothTransition (2 - u²))` is the absolute value
where `u² ≥ 2`. -/
theorem sqrt_mul_self_add_smoothTransition_of_two_le {u : ℝ} (h : 2 ≤ u * u) :
    Real.sqrt (u * u + Real.smoothTransition (2 - u * u)) = |u| := by
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), add_zero, Real.sqrt_mul_self_eq_abs]

/-- The rounded absolute value `u ↦ √(u² + smoothTransition (2 - u²))` is the absolute value
where `|u| ≥ 3/2`. -/
theorem sqrt_mul_self_add_smoothTransition_of_le_abs {u : ℝ} (h : 3 / 2 ≤ |u|) :
    Real.sqrt (u * u + Real.smoothTransition (2 - u * u)) = |u| := by
  refine sqrt_mul_self_add_smoothTransition_of_two_le ?_
  rw [← abs_mul_abs_self]
  nlinarith

/-- The rounded absolute value `u ↦ √(u² + smoothTransition (2 - u²))` is at least `1`. -/
theorem one_le_sqrt_mul_self_add_smoothTransition (u : ℝ) :
    1 ≤ Real.sqrt (u * u + Real.smoothTransition (2 - u * u)) := by
  rw [Real.one_le_sqrt]
  rcases le_or_gt 1 (u * u) with h | h
  · linarith [Real.smoothTransition.nonneg (2 - u * u)]
  · have : Real.smoothTransition (2 - u * u) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    rw [this]
    nlinarith [mul_self_nonneg u]

/-- The rounded absolute value `u ↦ √(u² + smoothTransition (2 - u²))` exceeds the absolute
value by at most `1`. -/
theorem sqrt_mul_self_add_smoothTransition_le (u : ℝ) :
    Real.sqrt (u * u + Real.smoothTransition (2 - u * u)) ≤ |u| + 1 := by
  have h0 := Real.sqrt_nonneg (u * u + Real.smoothTransition (2 - u * u))
  have h1 := Real.mul_self_sqrt (mul_self_add_smoothTransition_pos u).le
  have h2 := Real.smoothTransition.le_one (2 - u * u)
  have h3 := abs_mul_abs_self u
  nlinarith [abs_nonneg u]

/-- The rounded absolute value `u ↦ √(u² + smoothTransition (2 - u²))` is less than `7/4` where
`u² < 2`. -/
theorem sqrt_mul_self_add_smoothTransition_lt {u : ℝ} (h : u * u < 2) :
    Real.sqrt (u * u + Real.smoothTransition (2 - u * u)) < 7 / 4 := by
  have h0 := Real.sqrt_nonneg (u * u + Real.smoothTransition (2 - u * u))
  have h1 := Real.mul_self_sqrt (mul_self_add_smoothTransition_pos u).le
  have h2 := Real.smoothTransition.le_one (2 - u * u)
  nlinarith

/-- The rounded absolute value `u ↦ √(u² + smoothTransition (2 - u²))` is smooth. -/
theorem contDiff_sqrt_mul_self_add_smoothTransition :
    ContDiff ℝ ∞ fun u : ℝ => Real.sqrt (u * u + Real.smoothTransition (2 - u * u)) := by
  have h : ContDiff ℝ ∞ fun u : ℝ => u * u + Real.smoothTransition (2 - u * u) :=
    (contDiff_id.mul contDiff_id).add
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.mul contDiff_id)))
  exact h.sqrt fun u => (mul_self_add_smoothTransition_pos u).ne'

end Real

namespace Skein.HopfTriple

open Skein.TorusChart

/-! ### The periodic hill -/

/-- The hill `x ↦ smoothTransition (1 - x²)`, rescaled by `10` and repeated with period `1`:
`hillP τ = smoothTransition (1 - (10 τ)²)` for `|τ| ≤ 1/2`. -/
def hillP (τ : ℝ) : ℝ :=
  Real.smoothTransition (1 - 10 * (τ - round τ) * (10 * (τ - round τ)))

/-- Between two consecutive hills the rescaled hill and its translate by one period agree: both
vanish there. -/
theorem hillP_compat (x : ℝ) (h1 : 1 / 10 ≤ x) (h2 : x ≤ 1 - 1 / 10) :
    Real.smoothTransition (1 - 10 * (x - 1) * (10 * (x - 1))) =
      Real.smoothTransition (1 - 10 * x * (10 * x)) := by
  rw [Real.smoothTransition_one_sub_mul_self_eq_zero,
    Real.smoothTransition_one_sub_mul_self_eq_zero]
  · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonpos (by linarith)]; linarith

/-- The periodic hill is smooth. -/
theorem contDiff_hillP : ContDiff ℝ ∞ hillP :=
  Real.contDiff_comp_sub_round (f := fun x => Real.smoothTransition (1 - 10 * x * (10 * x)))
    (Real.contDiff_smoothTransition_one_sub_mul_self.comp (contDiff_const.mul contDiff_id))
    (by norm_num) hillP_compat

/-- On `[-1/2, 1/2]` the periodic hill is the rescaled hill. -/
theorem hillP_of_abs_le {τ : ℝ} (h : |τ| ≤ 1 / 2) :
    hillP τ = Real.smoothTransition (1 - 10 * τ * (10 * τ)) :=
  Real.comp_sub_round_eq_self (fun x => Real.smoothTransition (1 - 10 * x * (10 * x)))
    (by norm_num) hillP_compat h

/-- In the variable `x = 10 τ`, for `|x| ≤ 5`, the periodic hill is the hill. -/
theorem hillP_div_ten {x : ℝ} (h : |x| ≤ 5) :
    hillP (x / 10) = Real.smoothTransition (1 - x * x) := by
  rw [hillP_of_abs_le (by rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10)]; linarith),
    mul_div_cancel₀ x (by norm_num : (10 : ℝ) ≠ 0)]

/-- The periodic hill is invariant under the integer translations. -/
theorem hillP_add_int (τ : ℝ) (k : ℤ) : hillP (τ + k) = hillP τ :=
  Real.comp_sub_round_add_int (fun x => Real.smoothTransition (1 - 10 * x * (10 * x))) τ k

/-- The periodic hill has period `1`. -/
theorem hillP_add_one (τ : ℝ) : hillP (τ + 1) = hillP τ :=
  Real.comp_sub_round_add_one (fun x => Real.smoothTransition (1 - 10 * x * (10 * x))) τ

/-- The periodic hill is nonnegative. -/
theorem hillP_nonneg (τ : ℝ) : 0 ≤ hillP τ :=
  Real.smoothTransition.nonneg _

/-! ### The zigzag -/

/-- One period of the zigzag.  With `a u = √(u² + smoothTransition (2 - u²))` the rounded
absolute value, `zigProfile u = a u - a (u - 10) + 10 - u`; it is `a u` for `u ≤ 17/2` and
`10 - a (u - 10)` for `u ≥ 3/2`. -/
def zigProfile (u : ℝ) : ℝ :=
  Real.sqrt (u * u + Real.smoothTransition (2 - u * u)) -
    Real.sqrt ((u - 10) * (u - 10) + Real.smoothTransition (2 - (u - 10) * (u - 10))) + 10 - u

/-- For `u ≤ 17/2` the zigzag profile is the rounded absolute value of `u`. -/
theorem zigProfile_of_le {u : ℝ} (h : u ≤ 17 / 2) :
    zigProfile u = Real.sqrt (u * u + Real.smoothTransition (2 - u * u)) := by
  rw [zigProfile, Real.sqrt_mul_self_add_smoothTransition_of_le_abs (u := u - 10),
    abs_of_nonpos (by linarith)]
  · ring
  · rw [abs_of_nonpos (by linarith)]; linarith

/-- For `u ≥ 3/2` the zigzag profile is `10` minus the rounded absolute value of `u - 10`. -/
theorem zigProfile_of_ge {u : ℝ} (h : 3 / 2 ≤ u) :
    zigProfile u =
      10 - Real.sqrt ((u - 10) * (u - 10) + Real.smoothTransition (2 - (u - 10) * (u - 10))) := by
  rw [zigProfile, Real.sqrt_mul_self_add_smoothTransition_of_le_abs (u := u),
    abs_of_nonneg (by linarith)]
  · ring
  · rw [abs_of_nonneg (by linarith)]; exact h

/-- For `u ≤ -3/2` the zigzag profile is `-u`. -/
theorem zigProfile_of_le_neg {u : ℝ} (h : u ≤ -(3 / 2)) : zigProfile u = -u := by
  rw [zigProfile_of_le (by linarith), Real.sqrt_mul_self_add_smoothTransition_of_le_abs,
    abs_of_nonpos (by linarith)]
  rw [abs_of_nonpos (by linarith)]; linarith

/-- For `u ≥ 23/2` the zigzag profile is `20 - u`. -/
theorem zigProfile_of_ge_big {u : ℝ} (h : 23 / 2 ≤ u) : zigProfile u = 20 - u := by
  rw [zigProfile_of_ge (by linarith), Real.sqrt_mul_self_add_smoothTransition_of_le_abs,
    abs_of_nonneg (by linarith)]
  · ring
  · rw [abs_of_nonneg (by linarith)]; linarith

/-- The zigzag profile is smooth. -/
theorem contDiff_zigProfile : ContDiff ℝ ∞ zigProfile :=
  ((Real.contDiff_sqrt_mul_self_add_smoothTransition.sub
    (Real.contDiff_sqrt_mul_self_add_smoothTransition.comp (contDiff_id.sub contDiff_const))).add
    contDiff_const).sub contDiff_id

/-- The smoothed zigzag of period `20`.  With `a u = √(u² + smoothTransition (2 - u²))` the
rounded absolute value, it equals `a u` near `u = 0` and `10 - a (u - 10)` near `u = 10`, and
has slope `1` or `-1` in between. -/
def zig (u : ℝ) : ℝ :=
  zigProfile (20 * ((u - 5) / 20 - round ((u - 5) / 20)) + 5)

/-- The zigzag profile and its translate by one period agree where two consecutive periods
overlap. -/
theorem zig_compat (x : ℝ) (h1 : 13 / 40 ≤ x) (h2 : x ≤ 1 - 13 / 40) :
    zigProfile (20 * (x - 1) + 5) = zigProfile (20 * x + 5) := by
  rw [zigProfile_of_le_neg (by linarith), zigProfile_of_ge_big (by linarith)]
  ring

/-- The zigzag is smooth. -/
theorem contDiff_zig : ContDiff ℝ ∞ zig :=
  (Real.contDiff_comp_sub_round (f := fun x => zigProfile (20 * x + 5))
    (contDiff_zigProfile.comp ((contDiff_const.mul contDiff_id).add contDiff_const))
    (by norm_num) zig_compat).comp ((contDiff_id.sub contDiff_const).div_const 20)

/-- On the interval `[-5, 15]` the zigzag is the zigzag profile. -/
theorem zig_of_mem {u : ℝ} (h1 : -5 ≤ u) (h2 : u ≤ 15) : zig u = zigProfile u := by
  have h : |(u - 5) / 20| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> linarith
  have := Real.comp_sub_round_eq_self (fun x => zigProfile (20 * x + 5)) (by norm_num) zig_compat h
  rw [zig, this]
  congr 1
  ring

/-- The zigzag has period `20`. -/
theorem zig_add_int (u : ℝ) (k : ℤ) : zig (u + 20 * k) = zig u := by
  have := Real.comp_sub_round_add_int (fun x => zigProfile (20 * x + 5)) ((u - 5) / 20) k
  rw [zig, zig, ← this]
  have e : (u + 20 * k - 5) / 20 = (u - 5) / 20 + k := by ring
  rw [e]

/-- The zigzag has period `20`. -/
theorem zig_add_twenty (u : ℝ) : zig (u + 20) = zig u := by
  simpa using zig_add_int u 1

/-- Every real number is congruent modulo `20` to a number in `[-5, 15]`. -/
theorem exists_int_mem (u : ℝ) : ∃ k : ℤ, -5 ≤ u - 20 * k ∧ u - 20 * k ≤ 15 := by
  refine ⟨round ((u - 5) / 20), ?_, ?_⟩ <;>
  · have := abs_sub_round ((u - 5) / 20)
    rw [abs_le] at this
    linarith [this.1, this.2]

/-- Near `u = 0` the zigzag is the rounded absolute value. -/
theorem zig_of_abs_le {u : ℝ} (h : |u| ≤ 17 / 2) :
    zig u = Real.sqrt (u * u + Real.smoothTransition (2 - u * u)) := by
  rw [abs_le] at h
  rcases le_or_gt (-5) u with h5 | h5
  · rw [zig_of_mem h5 (by linarith), zigProfile_of_le h.2]
  · have := zig_add_int u 1
    simp only [Int.cast_one, mul_one] at this
    rw [← this, zig_of_mem (by linarith) (by linarith), zigProfile_of_ge_big (by linarith),
      Real.sqrt_mul_self_add_smoothTransition_of_le_abs, abs_of_nonpos (by linarith)]
    · ring
    · rw [abs_of_nonpos (by linarith)]; linarith

/-- Shifting by half a period reflects the zigzag: `zig (u + 10) = 10 - zig u`. -/
theorem zig_add_ten (u : ℝ) : zig (u + 10) = 10 - zig u := by
  obtain ⟨k, hk1, hk2⟩ := exists_int_mem u
  have e1 : zig u = zig (u - 20 * k) := by
    have := zig_add_int (u - 20 * k) k
    rw [← this]; congr 1; ring
  have e2 : zig (u + 10) = zig (u - 20 * k + 10) := by
    have := zig_add_int (u - 20 * k + 10) k
    rw [← this]; congr 1; ring
  rw [e1, e2]
  set w := u - 20 * k
  rcases le_or_gt w 5 with h5 | h5
  · rw [zig_of_mem (u := w + 10) (by linarith) (by linarith), zig_of_mem hk1 hk2,
      zigProfile_of_ge (u := w + 10) (by linarith), zigProfile_of_le (u := w) (by linarith),
      add_sub_cancel_right]
  · have := zig_add_int (w - 10) 1
    simp only [Int.cast_one, mul_one] at this
    rw [show w + 10 = w - 10 + 20 by ring, this,
      zig_of_mem (u := w - 10) (by linarith) (by linarith), zig_of_mem hk1 hk2,
      zigProfile_of_le (u := w - 10) (by linarith), zigProfile_of_ge (u := w) (by linarith)]
    ring

/-- The zigzag is at least `1` everywhere. -/
theorem one_le_zig (u : ℝ) : 1 ≤ zig u := by
  obtain ⟨k, hk1, hk2⟩ := exists_int_mem u
  have e1 : zig u = zig (u - 20 * k) := by
    have := zig_add_int (u - 20 * k) k
    rw [← this]; congr 1; ring
  rw [e1, zig_of_mem hk1 hk2]
  set w := u - 20 * k
  rcases le_or_gt w (17 / 2) with h | h
  · rw [zigProfile_of_le h]
    exact Real.one_le_sqrt_mul_self_add_smoothTransition w
  · rw [zigProfile_of_ge (by linarith)]
    have h1 := Real.sqrt_mul_self_add_smoothTransition_le (w - 10)
    have h2 : |w - 10| ≤ 5 := by
      rw [abs_le]; constructor <;> linarith
    linarith

/-- The zigzag is at most `9` everywhere. -/
theorem zig_le_nine (u : ℝ) : zig u ≤ 9 := by
  have h1 := zig_add_ten (u - 10)
  have h2 := one_le_zig (u - 10)
  rw [sub_add_cancel] at h1
  linarith

/-- Shifting by an even multiple of `10` does not change the zigzag; shifting by an odd multiple
reflects it. -/
theorem zig_add_ten_mul (u : ℝ) (k : ℤ) :
    zig (u + 10 * k) = if Even k then zig u else 10 - zig u := by
  rcases Int.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
  · rw [if_pos ⟨j, hj⟩, hj]
    have := zig_add_int u j
    rw [← this]; congr 1; push_cast; ring
  · rw [if_neg (Int.not_even_iff_odd.2 ⟨j, hj⟩), hj]
    have h1 := zig_add_int (u + 10) j
    have h2 := zig_add_ten u
    rw [← h2, ← h1]; congr 1; push_cast; ring

/-- For `|u| ≤ 10` the zigzag is at least `|u| - 1`. -/
theorem abs_sub_one_le_zig {u : ℝ} (h : |u| ≤ 10) : |u| - 1 ≤ zig u := by
  rcases le_or_gt |u| (17 / 2) with h' | h'
  · rw [zig_of_abs_le h', ← Real.sqrt_mul_self_eq_abs]
    have := Real.sqrt_le_sqrt (show u * u ≤ u * u + Real.smoothTransition (2 - u * u) by
      linarith [Real.smoothTransition.nonneg (2 - u * u)])
    linarith
  · rw [abs_le] at h
    rcases le_or_gt 0 u with h0 | h0
    · rw [abs_of_nonneg h0] at h' ⊢
      rw [zig_of_mem (by linarith) (by linarith), zigProfile_of_ge (by linarith)]
      have h1 := Real.sqrt_mul_self_add_smoothTransition_le (u - 10)
      rw [abs_of_nonpos (by linarith)] at h1
      linarith
    · rw [abs_of_neg h0] at h' ⊢
      have := zig_add_int u 1
      simp only [Int.cast_one, mul_one] at this
      rw [← this, zig_of_mem (by linarith) (by linarith), zigProfile_of_ge (by linarith)]
      have h1 := Real.sqrt_mul_self_add_smoothTransition_le (u + 20 - 10)
      rw [abs_of_nonneg (by linarith)] at h1
      linarith


/-! ### The standard pictures away from the crossing

The three standard pictures, written out in coordinates `(x, y, z)`: outside the cube
`[-3, 3]³` each of them consists of the two flat bands of half-width `1/4` around the first two
coordinate axes. -/

/-- The closed cube `[-c, c]³` in coordinates. -/
theorem forall_abs_le_iff {p : EuclideanSpace ℝ (Fin 3)} {c : ℝ} :
    (∀ k, |p k| ≤ c) ↔ |p 0| ≤ c ∧ |p 1| ≤ c ∧ |p 2| ≤ c := by
  simp [Fin.forall_fin_succ]

/-- Outside the cube `[-3, 3]³` the standard crossing consists of the two flat bands around the
coordinate axes. -/
theorem crossing_iff_axis {x y z : ℝ} (h : ¬(|x| ≤ 3 ∧ |y| ≤ 3 ∧ |z| ≤ 3)) :
    (|y| ≤ 1 / 4 ∧ z = Real.smoothTransition (1 - x * x)) ∨
        (|x| ≤ 1 / 4 ∧ z = -Real.smoothTransition (1 - y * y)) ↔
      z = 0 ∧ (|y| ≤ 1 / 4 ∨ |x| ≤ 1 / 4) := by
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have h3 : 3 < |x| := by
        by_contra hc
        refine h ⟨not_lt.1 hc, by linarith, ?_⟩
        rw [h2, abs_of_nonneg (Real.smoothTransition.nonneg _)]
        linarith [Real.smoothTransition.le_one (1 - x * x)]
      exact ⟨by rw [h2, Real.smoothTransition_one_sub_mul_self_eq_zero (by linarith)], Or.inl h1⟩
    · have h3 : 3 < |y| := by
        by_contra hc
        refine h ⟨by linarith, not_lt.1 hc, ?_⟩
        rw [h2, abs_neg, abs_of_nonneg (Real.smoothTransition.nonneg _)]
        linarith [Real.smoothTransition.le_one (1 - y * y)]
      exact ⟨by rw [h2, Real.smoothTransition_one_sub_mul_self_eq_zero (by linarith), neg_zero],
        Or.inr h1⟩
  · rintro ⟨h2, h1 | h1⟩
    · have h3 : 3 < |x| := by
        by_contra hc
        exact h ⟨not_lt.1 hc, by linarith, by rw [h2, abs_zero]; norm_num⟩
      exact Or.inl ⟨h1, by rw [h2, Real.smoothTransition_one_sub_mul_self_eq_zero (by linarith)]⟩
    · have h3 : 3 < |y| := by
        by_contra hc
        exact h ⟨by linarith, not_lt.1 hc, by rw [h2, abs_zero]; norm_num⟩
      exact Or.inr ⟨h1, by
        rw [h2, Real.smoothTransition_one_sub_mul_self_eq_zero (by linarith), neg_zero]⟩

/-- For real numbers `a`, `b`: the difference of `|b - a|` and `|a + b|` is at most `1/2` in
absolute value exactly when one of `a`, `b` is at most `1/4` in absolute value. -/
theorem abs_abs_sub_abs_add_le_iff (a b : ℝ) :
    abs (|b - a| - |a + b|) ≤ 1 / 2 ↔ |b| ≤ 1 / 4 ∨ |a| ≤ 1 / 4 := by
  rcases abs_cases (b - a) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
  rcases abs_cases (a + b) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
  rcases abs_cases a with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;>
  rcases abs_cases b with ⟨h4, h4'⟩ | ⟨h4, h4'⟩ <;>
  rw [h1, h2, h3, h4, abs_le] <;>
  constructor
  all_goals first
    | (rintro ⟨hl, hr⟩
       by_cases hb : b ≤ 1 / 4
       · first | exact Or.inl hb | exact Or.inl (by linarith) | exact Or.inr (by linarith)
       · exact Or.inr (by linarith [not_le.1 hb]))
    | (rintro (h | h) <;> constructor <;> linarith)

/-- For `a ≥ 1`, the number `|w|` is within `1/2` of `a` exactly when `w` is within `1/2` of `a`
or of `-a`. -/
theorem abs_abs_sub_le_iff {w a : ℝ} (ha : 1 ≤ a) :
    abs (|w| - a) ≤ 1 / 2 ↔ |w - a| ≤ 1 / 2 ∨ |w + a| ≤ 1 / 2 := by
  rcases abs_cases w with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1]
    refine ⟨Or.inl, ?_⟩
    rintro (h | h)
    · exact h
    · rw [abs_le] at h
      linarith [h.2]
  · rw [h1, show -w - a = -(w + a) by ring, abs_neg]
    refine ⟨Or.inr, ?_⟩
    rintro (h | h)
    · rw [abs_le] at h
      linarith [h.1]
    · exact h

/-- A point `(a, b)` of a smoothing picture at which the rounded corner is felt, `(a + b)² < 2`,
lies well inside the cube `[-3, 3]³`. -/
theorem abs_lt_two_of_smoothing {a b : ℝ} (hu : (a + b) * (a + b) < 2)
    (h : abs (|b - a| -
      Real.sqrt ((a + b) * (a + b) + Real.smoothTransition (2 - (a + b) * (a + b)))) ≤ 1 / 2) :
    |a| < 2 ∧ |b| < 2 := by
  have h1 := Real.sqrt_mul_self_add_smoothTransition_lt hu
  have h2 := Real.one_le_sqrt_mul_self_add_smoothTransition (a + b)
  rw [abs_le] at h
  have hv : |b - a| ≤ 9 / 4 := by linarith
  have hu' : |a + b| < 3 / 2 := by
    rw [abs_lt]
    constructor <;> nlinarith
  rw [abs_le] at hv
  rw [abs_lt] at hu'
  constructor <;> rw [abs_lt] <;> constructor <;> linarith

/-- Outside the cube `[-3, 3]³` the standard `0`-smoothing consists of the two flat bands around
the coordinate axes. -/
theorem zeroSmoothing_iff_axis {x y z : ℝ} (h : ¬(|x| ≤ 3 ∧ |y| ≤ 3 ∧ |z| ≤ 3)) :
    (z = 0 ∧ abs (|y - x| -
        Real.sqrt ((x + y) * (x + y) + Real.smoothTransition (2 - (x + y) * (x + y)))) ≤ 1 / 2) ↔
      z = 0 ∧ (|y| ≤ 1 / 4 ∨ |x| ≤ 1 / 4) := by
  refine and_congr_right fun h2 => ?_
  have hbig : 3 < |x| ∨ 3 < |y| := by
    by_contra hc
    rw [not_or, not_lt, not_lt] at hc
    exact h ⟨hc.1, hc.2, by rw [h2, abs_zero]; norm_num⟩
  constructor
  · intro h'
    have hu : 2 ≤ (x + y) * (x + y) := by
      by_contra hc
      obtain ⟨ha, hb⟩ := abs_lt_two_of_smoothing (not_le.1 hc) h'
      rcases hbig with hb' | hb' <;> linarith
    rwa [Real.sqrt_mul_self_add_smoothTransition_of_two_le hu, abs_abs_sub_abs_add_le_iff] at h'
  · intro h'
    have hu : 2 ≤ (x + y) * (x + y) := by
      have : 11 / 4 ≤ |x + y| := by
        rcases h' with h' | h' <;> rcases hbig with hb | hb
        · have := abs_sub_abs_le_abs_add x y
          linarith
        · linarith
        · linarith
        · have := abs_sub_abs_le_abs_add y x
          rw [add_comm] at this
          linarith
      rw [← abs_mul_abs_self]
      nlinarith
    rwa [Real.sqrt_mul_self_add_smoothTransition_of_two_le hu, abs_abs_sub_abs_add_le_iff]

/-! ### Bands through the torus chart -/

/-- Maps `g i : ℝ × ℝ → ℝ³` followed by the torus chart form a family of bands as soon as they
are smooth immersions, periodic up to the periods of the chart, and injective up to these
periods in the required sense. -/
theorem isBandFamily_torusChart_comp {n : ℕ} (g : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (hper : ∀ i τ s, torusChart (g i (τ + 1, s)) = torusChart (g i (τ, s)))
    (himm : ∀ i τ s, Function.Injective (fderiv ℝ (g i) (τ, s)))
    (hinj : ∀ i j τ s τ' s', |s| ≤ 1 → |s'| ≤ 1 →
      torusChart (g i (τ, s)) = torusChart (g j (τ', s')) → i = j ∧ s = s' ∧ ∃ k : ℤ, τ' = τ + k) :
    IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) fun i => torusChart ∘ g i := by
  refine ⟨fun i => (contDiff_torusChart.comp (hg i)).contMDiff, fun i s t => hper i s t,
    fun i s t _ => ?_, fun i j s t s' t' ht ht' h => hinj i j s t s' t' ht ht' h,
    fun i s t _ => BoundarylessManifold.isInteriorPoint⟩
  rw [mfderiv_eq_fderiv, fderiv_comp _ (differentiableAt_torusChart _)
    ((hg i).differentiable (by simp) _)]
  exact (injective_fderiv_torusChart _).comp (himm i s t)

/-- The mirror image of a family of bands in `ℝ³` is a family of bands. -/
theorem isBandFamily_mirror_comp {n : ℕ} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) :
    IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) fun i => mirror ∘ b i := by
  obtain ⟨h1, h2, h3, h4, -⟩ := hb
  refine ⟨fun i => mirror.contDiff.contMDiff.comp (h1 i), fun i s t => ?_, fun i s t ht => ?_,
    fun i j s t s' t' ht ht' h => h4 i j s t s' t' ht ht' (mirror.injective h),
    fun i s t _ => BoundarylessManifold.isInteriorPoint⟩
  · simp only [Function.comp_apply, h2]
  · have := h3 i s t ht
    rw [mfderiv_eq_fderiv] at this ⊢
    rw [ContinuousLinearEquiv.comp_fderiv]
    exact mirror.injective.comp this

/-- The mirror image of a family of bands sweeps out the mirror image of the set swept out by
the family. -/
theorem bandSet_mirror_comp {n : ℕ} (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    bandSet (fun i => mirror ∘ b i) = mirror '' bandSet b := by
  ext x
  simp only [bandSet, Set.mem_ofPred_eq, Set.mem_image, Function.comp_apply]
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨b i (s, t), ⟨i, s, t, ht, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨i, s, t, ht, rfl⟩, rfl⟩
    exact ⟨i, s, t, ht, rfl⟩

/-! ### The bands before the chart -/

/-- The upper band of the periodic crossing: it runs along the first coordinate axis at height
`hillP`. -/
def overCore (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[10 * p.1, p.2 / 4, hillP p.1]

/-- The lower band of the periodic crossing: it runs along the second coordinate axis at height
`-hillP`. -/
def underCore (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p.2 / 4, 10 * p.1, -hillP p.1]

/-- The band around the zigzag `y - x = zig (x + y)` in the plane where the third coordinate
vanishes, parametrised by `x + y = 20 τ + 5` and `y - x = zig (x + y) + s / 2`. -/
def zeroCore (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(20 * p.1 + 5 - (zig (20 * p.1 + 5) + p.2 / 2)) / 2,
    (20 * p.1 + 5 + (zig (20 * p.1 + 5) + p.2 / 2)) / 2, 0]

/-- The first coordinate of a point of the upper band. -/
@[simp] theorem overCore_apply_zero (p : ℝ × ℝ) : overCore p 0 = 10 * p.1 := rfl

/-- The second coordinate of a point of the upper band. -/
@[simp] theorem overCore_apply_one (p : ℝ × ℝ) : overCore p 1 = p.2 / 4 := rfl

/-- The third coordinate of a point of the upper band. -/
@[simp] theorem overCore_apply_two (p : ℝ × ℝ) : overCore p 2 = hillP p.1 := rfl

/-- The first coordinate of a point of the lower band. -/
@[simp] theorem underCore_apply_zero (p : ℝ × ℝ) : underCore p 0 = p.2 / 4 := rfl

/-- The second coordinate of a point of the lower band. -/
@[simp] theorem underCore_apply_one (p : ℝ × ℝ) : underCore p 1 = 10 * p.1 := rfl

/-- The third coordinate of a point of the lower band. -/
@[simp] theorem underCore_apply_two (p : ℝ × ℝ) : underCore p 2 = -hillP p.1 := rfl

/-- The first coordinate of a point of the band around the zigzag. -/
@[simp] theorem zeroCore_apply_zero (p : ℝ × ℝ) :
    zeroCore p 0 = (20 * p.1 + 5 - (zig (20 * p.1 + 5) + p.2 / 2)) / 2 := rfl

/-- The second coordinate of a point of the band around the zigzag. -/
@[simp] theorem zeroCore_apply_one (p : ℝ × ℝ) :
    zeroCore p 1 = (20 * p.1 + 5 + (zig (20 * p.1 + 5) + p.2 / 2)) / 2 := rfl

/-- The third coordinate of a point of the band around the zigzag. -/
@[simp] theorem zeroCore_apply_two (p : ℝ × ℝ) : zeroCore p 2 = 0 := rfl

/-- The upper band is smooth. -/
theorem contDiff_overCore : ContDiff ℝ ∞ overCore := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact contDiff_const.mul contDiff_fst
  · exact contDiff_snd.div_const 4
  · exact contDiff_hillP.comp contDiff_fst

/-- The lower band is smooth. -/
theorem contDiff_underCore : ContDiff ℝ ∞ underCore := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact contDiff_snd.div_const 4
  · exact contDiff_const.mul contDiff_fst
  · exact (contDiff_hillP.comp contDiff_fst).neg

/-- The band around the zigzag is smooth. -/
theorem contDiff_zeroCore : ContDiff ℝ ∞ zeroCore := by
  have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ => 20 * p.1 + 5 :=
    (contDiff_const.mul contDiff_fst).add contDiff_const
  have hv : ContDiff ℝ ∞ fun p : ℝ × ℝ => zig (20 * p.1 + 5) + p.2 / 2 :=
    (contDiff_zig.comp hu).add (contDiff_snd.div_const 2)
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact (hu.sub hv).div_const 2
  · exact (hu.add hv).div_const 2
  · exact contDiff_const

/-- The upper band is an immersion. -/
theorem injective_fderiv_overCore (p : ℝ × ℝ) : Function.Injective (fderiv ℝ overCore p) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hd : DifferentiableAt ℝ overCore p := contDiff_overCore.differentiable (by simp) p
  have h0 := hasDerivAt_line_apply hd v 0
  have h1 := hasDerivAt_line_apply hd v 1
  simp only [hv, overCore_apply_zero, overCore_apply_one, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, PiLp.zero_apply] at h0 h1
  have e0 : HasDerivAt (fun t : ℝ => 10 * (p.1 + t * v.1)) (10 * v.1) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add p.1).const_mul 10
  have e1 : HasDerivAt (fun t : ℝ => (p.2 + t * v.2) / 4) (v.2 / 4) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add p.2).div_const 4
  have a0 := h0.unique e0
  have a1 := h1.unique e1
  ext <;> simp <;> linarith

/-- The lower band is an immersion. -/
theorem injective_fderiv_underCore (p : ℝ × ℝ) : Function.Injective (fderiv ℝ underCore p) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hd : DifferentiableAt ℝ underCore p := contDiff_underCore.differentiable (by simp) p
  have h0 := hasDerivAt_line_apply hd v 0
  have h1 := hasDerivAt_line_apply hd v 1
  simp only [hv, underCore_apply_zero, underCore_apply_one, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, PiLp.zero_apply] at h0 h1
  have e1 : HasDerivAt (fun t : ℝ => 10 * (p.1 + t * v.1)) (10 * v.1) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add p.1).const_mul 10
  have e0 : HasDerivAt (fun t : ℝ => (p.2 + t * v.2) / 4) (v.2 / 4) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add p.2).div_const 4
  have a0 := h0.unique e0
  have a1 := h1.unique e1
  ext <;> simp <;> linarith

/-- The band around the zigzag is an immersion. -/
theorem injective_fderiv_zeroCore (p : ℝ × ℝ) : Function.Injective (fderiv ℝ zeroCore p) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hd : DifferentiableAt ℝ zeroCore p := contDiff_zeroCore.differentiable (by simp) p
  have h0 := hasDerivAt_line_apply hd v 0
  have h1 := hasDerivAt_line_apply hd v 1
  simp only [hv, zeroCore_apply_zero, zeroCore_apply_one, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, PiLp.zero_apply] at h0 h1
  have hsum := h0.add h1
  have e0 : HasDerivAt (fun t : ℝ => 20 * (p.1 + t * v.1) + 5) (20 * v.1) 0 := by
    simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add p.1).const_mul 20).add_const 5
  have hsum' : HasDerivAt (fun t : ℝ => 20 * (p.1 + t * v.1) + 5) (0 + 0) 0 := by
    refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp only [Pi.add_apply]
    ring
  have a0 : v.1 = 0 := by
    have := hsum'.unique e0
    linarith
  have hdiff := h1.sub h0
  have e1 : HasDerivAt (fun t : ℝ => zig (20 * p.1 + 5) + (p.2 + t * v.2) / 2) (v.2 / 2) 0 := by
    simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add p.2).div_const 2).const_add
      (zig (20 * p.1 + 5))
  have hdiff' : HasDerivAt (fun t : ℝ => zig (20 * p.1 + 5) + (p.2 + t * v.2) / 2) (0 - 0) 0 := by
    refine hdiff.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp only [Pi.sub_apply, a0, mul_zero, add_zero]
    ring
  have a1 : v.2 = 0 := by
    have := hdiff'.unique e1
    linarith
  ext <;> simp [a0, a1]

/-! ### The band families -/

/-- An integer strictly between `-1` and `1` is zero. -/
theorem int_eq_zero {n : ℤ} (h1 : (-1 : ℝ) < n) (h2 : (n : ℝ) < 1) : n = 0 := by
  have h1' : -1 < n := by exact_mod_cast h1
  have h2' : n < 1 := by exact_mod_cast h2
  omega

/-- Two points of the upper band with the same image under the torus chart have the same transverse
parameter, and their lengthwise parameters differ by an integer. -/
theorem torusChart_overCore_eq {τ s τ' s' : ℝ} (hs : |s| ≤ 1) (hs' : |s'| ≤ 1)
    (h : torusChart (overCore (τ, s)) = torusChart (overCore (τ', s'))) :
    s = s' ∧ ∃ k : ℤ, τ' = τ + k := by
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩, -⟩ := torusChart_eq_iff.1 h
  simp only [overCore_apply_zero, overCore_apply_one] at hm hn
  rw [abs_le] at hs hs'
  have hn0 : n = 0 := int_eq_zero (by linarith) (by linarith)
  rw [hn0] at hn
  exact ⟨by simp at hn; linarith, m, by linarith⟩

/-- Two points of the lower band with the same image under the torus chart have the same transverse
parameter, and their lengthwise parameters differ by an integer. -/
theorem torusChart_underCore_eq {τ s τ' s' : ℝ} (hs : |s| ≤ 1) (hs' : |s'| ≤ 1)
    (h : torusChart (underCore (τ, s)) = torusChart (underCore (τ', s'))) :
    s = s' ∧ ∃ k : ℤ, τ' = τ + k := by
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩, -⟩ := torusChart_eq_iff.1 h
  simp only [underCore_apply_zero, underCore_apply_one] at hm hn
  rw [abs_le] at hs hs'
  have hm0 : m = 0 := int_eq_zero (by linarith) (by linarith)
  rw [hm0] at hm
  exact ⟨by simp at hm; linarith, n, by linarith⟩

/-- The upper and the lower band of the periodic crossing have disjoint images under the
chart: where their projections meet, the upper band is at positive height. -/
theorem torusChart_overCore_ne_underCore {τ s τ' s' : ℝ} (hs' : |s'| ≤ 1) :
    torusChart (overCore (τ, s)) ≠ torusChart (underCore (τ', s')) := by
  intro h
  obtain ⟨⟨m, hm⟩, -, h2⟩ := torusChart_eq_iff.1 h
  simp only [overCore_apply_zero, underCore_apply_zero, overCore_apply_two,
    underCore_apply_two] at hm h2
  rw [abs_le] at hs'
  have hτ : τ + m = s' / 4 / 10 := by linarith
  have h3 : hillP τ = Real.smoothTransition (1 - s' / 4 * (s' / 4)) := by
    rw [← hillP_add_int τ m, hτ, hillP_div_ten (by rw [abs_le]; constructor <;> linarith)]
  have h4 : 0 < Real.smoothTransition (1 - s' / 4 * (s' / 4)) :=
    Real.smoothTransition_one_sub_mul_self_pos (by rw [abs_lt]; constructor <;> linarith)
  have h5 := hillP_nonneg τ'
  linarith

/-- Two points of the band around the zigzag with the same image under the torus chart have the same
transverse parameter, and their lengthwise parameters differ by an integer. -/
theorem torusChart_zeroCore_eq {τ s τ' s' : ℝ} (hs : |s| ≤ 1) (hs' : |s'| ≤ 1)
    (h : torusChart (zeroCore (τ, s)) = torusChart (zeroCore (τ', s'))) :
    s = s' ∧ ∃ k : ℤ, τ' = τ + k := by
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩, -⟩ := torusChart_eq_iff.1 h
  simp only [zeroCore_apply_zero, zeroCore_apply_one] at hm hn
  rw [abs_le] at hs hs'
  have hu : 20 * τ' + 5 = 20 * τ + 5 + 10 * ((m + n : ℤ) : ℝ) := by push_cast; linarith
  have hv : zig (20 * τ' + 5) + s' / 2 = zig (20 * τ + 5) + s / 2 + 10 * ((n - m : ℤ) : ℝ) := by
    push_cast; linarith
  rw [hu, zig_add_ten_mul] at hv
  have h1 := one_le_zig (20 * τ + 5)
  have h9 := zig_le_nine (20 * τ + 5)
  by_cases hev : Even (m + n)
  · rw [if_pos hev] at hv
    have hnm : n - m = 0 := int_eq_zero (by linarith) (by linarith)
    have hnm' : n = m := by omega
    refine ⟨by rw [hnm] at hv; simp at hv; linarith, m, ?_⟩
    rw [hnm'] at hu
    push_cast at hu
    linarith
  · exfalso
    rw [if_neg hev] at hv
    have hnm : m - n = 0 := by
      refine int_eq_zero ?_ ?_ <;> push_cast <;> push_cast at hv <;> linarith
    exact hev ⟨m, by omega⟩

/-- The two bands of the link `L₊` before the chart. -/
def plusCores : Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := ![overCore, underCore]

/-- The two bands of the link `L₊`: a band around a meridian of the torus, pushed outwards
where it crosses the other band, and a band around the outer equator, pushed inwards there. -/
def plusBands : Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun i => torusChart ∘ plusCores i

/-- The band of the link `L₀`: a band on the torus winding once around it in each direction. -/
def zeroBands : Fin 1 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun _ => torusChart ∘ zeroCore

/-- The band of the link `L∞`, the mirror image of the band of `L₀`. -/
def inftyBands : Fin 1 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun i => mirror ∘ zeroBands i

/-- The two bands of the link `L₊` form a family of bands. -/
theorem isBandFamily_plusBands : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) plusBands := by
  refine isBandFamily_torusChart_comp plusCores (fun i => ?_) (fun i τ s => ?_) (fun i τ s => ?_)
    (fun i j τ s τ' s' hs hs' h => ?_)
  · fin_cases i
    · exact contDiff_overCore
    · exact contDiff_underCore
  · fin_cases i
    · refine torusChart_eq_of_lattice (m := 1) (n := 0) ?_ ?_ ?_
      · simp [plusCores]
        ring
      · simp [plusCores]
      · simp [plusCores, hillP_add_one]
    · refine torusChart_eq_of_lattice (m := 0) (n := 1) ?_ ?_ ?_
      · simp [plusCores]
      · simp [plusCores]
        ring
      · simp [plusCores, hillP_add_one]
  · fin_cases i
    · exact injective_fderiv_overCore _
    · exact injective_fderiv_underCore _
  · fin_cases i <;> fin_cases j
    · obtain ⟨h1, h2⟩ := torusChart_overCore_eq hs hs' h
      exact ⟨rfl, h1, h2⟩
    · exact absurd h (torusChart_overCore_ne_underCore hs')
    · exact absurd h.symm (torusChart_overCore_ne_underCore hs)
    · obtain ⟨h1, h2⟩ := torusChart_underCore_eq hs hs' h
      exact ⟨rfl, h1, h2⟩

/-- The band of the link `L₀` is a family of bands. -/
theorem isBandFamily_zeroBands : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) zeroBands := by
  refine isBandFamily_torusChart_comp (fun _ => zeroCore) (fun _ => contDiff_zeroCore)
    (fun _ τ s => ?_) (fun _ τ s => injective_fderiv_zeroCore _)
    (fun i j τ s τ' s' hs hs' h => ?_)
  · have hz : zig (20 * (τ + 1) + 5) = zig (20 * τ + 5) := by
      rw [← zig_add_twenty (20 * τ + 5)]
      congr 1
      ring
    refine torusChart_eq_of_lattice (m := 1) (n := 1) ?_ ?_ ?_
    · simp [hz]
      ring
    · simp [hz]
      ring
    · simp
  · obtain ⟨h1, h2⟩ := torusChart_zeroCore_eq hs hs' h
    exact ⟨Subsingleton.elim _ _, h1, h2⟩

/-- The band of the link `L∞` is a family of bands. -/
theorem isBandFamily_inftyBands : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) inftyBands :=
  isBandFamily_mirror_comp isBandFamily_zeroBands


/-! ### The periodic pictures of the links in the chart -/

/-- Every point of `ℝ³` has the same image under the chart as a point of the cell
`[-5, 5] × [-5, 5] × ℝ`. -/
theorem exists_cell (p : EuclideanSpace ℝ (Fin 3)) :
    ∃ q : EuclideanSpace ℝ (Fin 3), |q 0| ≤ 5 ∧ |q 1| ≤ 5 ∧ torusChart q = torusChart p := by
  have h0 := abs_sub_round (p 0 / 10)
  have h1 := abs_sub_round (p 1 / 10)
  rw [abs_le] at h0 h1
  refine ⟨!₂[p 0 - 10 * round (p 0 / 10), p 1 - 10 * round (p 1 / 10), p 2], ?_, ?_, ?_⟩
  · change |p 0 - 10 * round (p 0 / 10)| ≤ 5
    rw [abs_le]
    constructor <;> linarith
  · change |p 1 - 10 * round (p 1 / 10)| ≤ 5
    rw [abs_le]
    constructor <;> linarith
  · refine torusChart_eq_of_lattice (m := -round (p 0 / 10)) (n := -round (p 1 / 10)) ?_ ?_ rfl
    · change p 0 - 10 * round (p 0 / 10) = p 0 + 10 * ((-round (p 0 / 10) : ℤ) : ℝ)
      push_cast
      ring
    · change p 1 - 10 * round (p 1 / 10) = p 1 + 10 * ((-round (p 1 / 10) : ℤ) : ℝ)
      push_cast
      ring

/-- A number of absolute value at most `5` is within `1/4` of a multiple of `10` only if it is
within `1/4` of `0`. -/
theorem exists_int_abs_sub_le_iff {x : ℝ} (h : |x| ≤ 5) :
    (∃ n : ℤ, |x - 10 * n| ≤ 1 / 4) ↔ |x| ≤ 1 / 4 := by
  constructor
  · rintro ⟨n, hn⟩
    rw [abs_le] at h hn
    have hn0 : n = 0 := int_eq_zero (by linarith) (by linarith)
    rw [hn0] at hn
    rw [abs_le]
    simpa using hn
  · intro hx
    exact ⟨0, by simpa using hx⟩

/-- The periodic picture of the link `L₊`: the point `torusChart q` lies on the link exactly
when `q` lies on a translate of the upper band or of the lower band of the periodic crossing. -/
theorem torusChart_mem_bandSet_plusBands {q : EuclideanSpace ℝ (Fin 3)} :
    torusChart q ∈ bandSet plusBands ↔
      ((∃ n : ℤ, |q 1 - 10 * n| ≤ 1 / 4) ∧ q 2 = hillP (q 0 / 10)) ∨
        ((∃ m : ℤ, |q 0 - 10 * m| ≤ 1 / 4) ∧ q 2 = -hillP (q 1 / 10)) := by
  constructor
  · rintro ⟨i, τ, s, hs, h⟩
    rw [abs_le] at hs
    fin_cases i
    · left
      change torusChart (overCore (τ, s)) = torusChart q at h
      obtain ⟨⟨m, hm⟩, ⟨n, hn⟩, h2⟩ := torusChart_eq_iff.1 h
      simp only [overCore_apply_zero, overCore_apply_one, overCore_apply_two] at hm hn h2
      refine ⟨⟨n, ?_⟩, ?_⟩
      · rw [hn, add_sub_cancel_right, abs_le]
        constructor <;> linarith
      · rw [h2, hm, show (10 * τ + 10 * (m : ℝ)) / 10 = τ + m by ring, hillP_add_int]
    · right
      change torusChart (underCore (τ, s)) = torusChart q at h
      obtain ⟨⟨m, hm⟩, ⟨n, hn⟩, h2⟩ := torusChart_eq_iff.1 h
      simp only [underCore_apply_zero, underCore_apply_one, underCore_apply_two] at hm hn h2
      refine ⟨⟨m, ?_⟩, ?_⟩
      · rw [hm, add_sub_cancel_right, abs_le]
        constructor <;> linarith
      · rw [h2, hn, show (10 * τ + 10 * (n : ℝ)) / 10 = τ + n by ring, hillP_add_int]
  · rintro (⟨⟨n, hn⟩, h2⟩ | ⟨⟨m, hm⟩, h2⟩)
    · refine ⟨0, q 0 / 10, 4 * (q 1 - 10 * n), ?_, ?_⟩
      · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
        linarith
      · change torusChart (overCore (q 0 / 10, 4 * (q 1 - 10 * n))) = torusChart q
        refine torusChart_eq_of_lattice (m := 0) (n := -n) ?_ ?_ ?_
        · simp only [overCore_apply_zero]
          push_cast
          ring
        · simp only [overCore_apply_one]
          push_cast
          ring
        · simp only [overCore_apply_two]
          exact h2.symm
    · refine ⟨1, q 1 / 10, 4 * (q 0 - 10 * m), ?_, ?_⟩
      · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
        linarith
      · change torusChart (underCore (q 1 / 10, 4 * (q 0 - 10 * m))) = torusChart q
        refine torusChart_eq_of_lattice (m := -m) (n := 0) ?_ ?_ ?_
        · simp only [underCore_apply_zero]
          push_cast
          ring
        · simp only [underCore_apply_one]
          push_cast
          ring
        · simp only [underCore_apply_two]
          exact h2.symm

/-- The periodic picture of the link `L₀`: the point `torusChart q` lies on the link exactly
when `q` lies in the plane `z = 0`, within `1/2` in the direction `y - x` of a translate of the
zigzag `y - x = zig (x + y)` or of its reflection `y - x = -zig (x + y)`. -/
theorem torusChart_mem_bandSet_zeroBands {q : EuclideanSpace ℝ (Fin 3)} :
    torusChart q ∈ bandSet zeroBands ↔
      q 2 = 0 ∧ ∃ k : ℤ, |q 1 - q 0 - zig (q 0 + q 1) + 20 * k| ≤ 1 / 2 ∨
        |q 1 - q 0 + zig (q 0 + q 1) + 20 * k| ≤ 1 / 2 := by
  constructor
  · rintro ⟨i, τ, s, hs, h⟩
    rw [abs_le] at hs
    change torusChart (zeroCore (τ, s)) = torusChart q at h
    obtain ⟨⟨m, hm⟩, ⟨n, hn⟩, h2⟩ := torusChart_eq_iff.1 h
    simp only [zeroCore_apply_zero, zeroCore_apply_one, zeroCore_apply_two] at hm hn h2
    refine ⟨h2, ?_⟩
    have hU : 20 * τ + 5 = q 0 + q 1 + 10 * ((-(m + n) : ℤ) : ℝ) := by
      push_cast
      linarith
    have hV : zig (20 * τ + 5) + s / 2 = q 1 - q 0 - 10 * ((n - m : ℤ) : ℝ) := by
      push_cast
      linarith
    rw [hU, zig_add_ten_mul] at hV
    by_cases hev : Even (-(m + n))
    · rw [if_pos hev] at hV
      obtain ⟨j, hj⟩ := hev
      have hnm : n - m = 2 * (j + n) := by omega
      rw [hnm] at hV
      push_cast at hV
      refine ⟨-(j + n), Or.inl ?_⟩
      rw [abs_le]
      push_cast
      constructor <;> linarith
    · rw [if_neg hev] at hV
      obtain ⟨j, hj⟩ := Int.not_even_iff_odd.1 hev
      have hnm : n - m = 2 * (j + n) + 1 := by omega
      rw [hnm] at hV
      push_cast at hV
      refine ⟨-(j + n + 1), Or.inr ?_⟩
      rw [abs_le]
      push_cast
      constructor <;> linarith
  · rintro ⟨h2, k, hk | hk⟩
    · refine ⟨0, (q 0 + q 1 - 5) / 20, 2 * (q 1 - q 0 - zig (q 0 + q 1) + 20 * k), ?_, ?_⟩
      · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        linarith
      · change torusChart (zeroCore ((q 0 + q 1 - 5) / 20,
          2 * (q 1 - q 0 - zig (q 0 + q 1) + 20 * k))) = torusChart q
        have hU : 20 * ((q 0 + q 1 - 5) / 20) + 5 = q 0 + q 1 := by ring
        refine torusChart_eq_of_lattice (m := -k) (n := k) ?_ ?_ ?_
        · simp only [zeroCore_apply_zero, hU]
          push_cast
          ring
        · simp only [zeroCore_apply_one, hU]
          ring
        · simp only [zeroCore_apply_two]
          exact h2.symm
    · refine ⟨0, (q 0 + q 1 + 5) / 20, 2 * (q 1 - q 0 + zig (q 0 + q 1) + 20 * k), ?_, ?_⟩
      · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        linarith
      · change torusChart (zeroCore ((q 0 + q 1 + 5) / 20,
          2 * (q 1 - q 0 + zig (q 0 + q 1) + 20 * k))) = torusChart q
        have hU : 20 * ((q 0 + q 1 + 5) / 20) + 5 = q 0 + q 1 + 10 := by ring
        refine torusChart_eq_of_lattice (m := -k) (n := k + 1) ?_ ?_ ?_
        · simp only [zeroCore_apply_zero, hU, zig_add_ten]
          push_cast
          ring
        · simp only [zeroCore_apply_one, hU, zig_add_ten]
          push_cast
          ring
        · simp only [zeroCore_apply_two]
          exact h2.symm

/-- The link `L∞` is the mirror image of the link `L₀`. -/
theorem torusChart_mem_bandSet_inftyBands {q : EuclideanSpace ℝ (Fin 3)} :
    torusChart q ∈ bandSet inftyBands ↔ torusChart (mirror q) ∈ bandSet zeroBands := by
  unfold inftyBands
  rw [bandSet_mirror_comp, torusChart_mirror]
  constructor
  · rintro ⟨y, hy, h⟩
    rw [← h, mirror_mirror]
    exact hy
  · intro h
    exact ⟨_, h, mirror_mirror _⟩

/-! ### The pictures in one cell of the chart -/

/-- For `|x| ≤ 5` and `|y| ≤ 5` the numbers `y - x` and `x + y` satisfy
`|y - x| + |x + y| ≤ 10`. -/
theorem abs_sub_add_abs_add_le {x y : ℝ} (hx : |x| ≤ 5) (hy : |y| ≤ 5) :
    |y - x| + |x + y| ≤ 10 := by
  rw [abs_le] at hx hy
  rcases abs_cases (y - x) with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
  rcases abs_cases (x + y) with ⟨h2, -⟩ | ⟨h2, -⟩ <;>
  rw [h1, h2] <;> linarith

/-- In the cell `[-5, 5] × [-5, 5] × ℝ` the link `L₊` is the standard crossing. -/
theorem torusChart_mem_plusBands_iff {q : EuclideanSpace ℝ (Fin 3)} (h0 : |q 0| ≤ 5)
    (h1 : |q 1| ≤ 5) :
    torusChart q ∈ bandSet plusBands ↔
      (|q 1| ≤ 1 / 4 ∧ q 2 = Real.smoothTransition (1 - q 0 * q 0)) ∨
        (|q 0| ≤ 1 / 4 ∧ q 2 = -Real.smoothTransition (1 - q 1 * q 1)) := by
  rw [torusChart_mem_bandSet_plusBands, hillP_div_ten h0, hillP_div_ten h1,
    exists_int_abs_sub_le_iff h0, exists_int_abs_sub_le_iff h1]

/-- In the part of the cell `[-5, 5] × [-5, 5] × ℝ` where `|x + y| ≤ 17/2` the link `L₀` is the
standard `0`-smoothing. -/
theorem torusChart_mem_zeroBands_iff {q : EuclideanSpace ℝ (Fin 3)} (h0 : |q 0| ≤ 5)
    (h1 : |q 1| ≤ 5) (hu : |q 0 + q 1| ≤ 17 / 2) :
    torusChart q ∈ bandSet zeroBands ↔
      q 2 = 0 ∧ abs (|q 1 - q 0| - Real.sqrt ((q 0 + q 1) * (q 0 + q 1) +
        Real.smoothTransition (2 - (q 0 + q 1) * (q 0 + q 1)))) ≤ 1 / 2 := by
  have ha1 := Real.one_le_sqrt_mul_self_add_smoothTransition (q 0 + q 1)
  have ha2 := Real.sqrt_mul_self_add_smoothTransition_le (q 0 + q 1)
  have hwu := abs_sub_add_abs_add_le h0 h1
  have hw1 := le_abs_self (q 1 - q 0)
  have hw2 := neg_abs_le (q 1 - q 0)
  have hu0 := abs_nonneg (q 0 + q 1)
  rw [torusChart_mem_bandSet_zeroBands, zig_of_abs_le hu, abs_abs_sub_le_iff ha1]
  refine and_congr_right fun _ => ⟨?_, fun h => ⟨0, by simpa using h⟩⟩
  rintro ⟨k, hk⟩
  have hk0 : k = 0 := by
    rcases hk with hk | hk <;> rw [abs_le] at hk <;> refine int_eq_zero ?_ ?_ <;> linarith
  rw [hk0] at hk
  simpa using hk

/-- The part of the cell `[-5, 5] × [-5, 5] × ℝ` where `|x + y| > 17/2` does not meet the link
`L₀`. -/
theorem torusChart_notMem_zeroBands {q : EuclideanSpace ℝ (Fin 3)} (h0 : |q 0| ≤ 5)
    (h1 : |q 1| ≤ 5) (hu : 17 / 2 < |q 0 + q 1|) : torusChart q ∉ bandSet zeroBands := by
  rw [torusChart_mem_bandSet_zeroBands]
  rintro ⟨-, k, hk⟩
  have hwu := abs_sub_add_abs_add_le h0 h1
  have hw1 := le_abs_self (q 1 - q 0)
  have hw2 := neg_abs_le (q 1 - q 0)
  have hz1 := abs_sub_one_le_zig (u := q 0 + q 1) (by linarith [abs_nonneg (q 1 - q 0)])
  have hz2 := zig_le_nine (q 0 + q 1)
  rcases hk with hk | hk <;> rw [abs_le] at hk
  · have hk1 : (0 : ℝ) < k := by linarith
    have hk2 : (k : ℝ) < 1 := by linarith
    have hk1' : 0 < k := by exact_mod_cast hk1
    have hk2' : k < 1 := by exact_mod_cast hk2
    omega
  · have hk1 : (-1 : ℝ) < k := by linarith
    have hk2 : (k : ℝ) < 0 := by linarith
    have hk1' : -1 < k := by exact_mod_cast hk1
    have hk2' : k < 0 := by exact_mod_cast hk2
    omega

/-- In the cell `[-5, 5] × [-5, 5] × ℝ`, outside the cube `[-3, 3]³`, the link `L₊` consists of
the two flat bands around the coordinate axes. -/
theorem torusChart_mem_plusBands_iff_axis {q : EuclideanSpace ℝ (Fin 3)} (h0 : |q 0| ≤ 5)
    (h1 : |q 1| ≤ 5) (hq : ¬∀ k, |q k| ≤ 3) :
    torusChart q ∈ bandSet plusBands ↔ q 2 = 0 ∧ (|q 1| ≤ 1 / 4 ∨ |q 0| ≤ 1 / 4) := by
  rw [torusChart_mem_plusBands_iff h0 h1]
  exact crossing_iff_axis (by rwa [forall_abs_le_iff] at hq)

/-- In the cell `[-5, 5] × [-5, 5] × ℝ`, outside the cube `[-3, 3]³`, the link `L₀` consists of
the two flat bands around the coordinate axes. -/
theorem torusChart_mem_zeroBands_iff_axis {q : EuclideanSpace ℝ (Fin 3)} (h0 : |q 0| ≤ 5)
    (h1 : |q 1| ≤ 5) (hq : ¬∀ k, |q k| ≤ 3) :
    torusChart q ∈ bandSet zeroBands ↔ q 2 = 0 ∧ (|q 1| ≤ 1 / 4 ∨ |q 0| ≤ 1 / 4) := by
  rcases le_or_gt |q 0 + q 1| (17 / 2) with hu | hu
  · rw [torusChart_mem_zeroBands_iff h0 h1 hu]
    exact zeroSmoothing_iff_axis (by rwa [forall_abs_le_iff] at hq)
  · refine iff_of_false (torusChart_notMem_zeroBands h0 h1 hu) ?_
    have := abs_add_le (q 0) (q 1)
    rintro ⟨-, h | h⟩ <;> linarith

/-- In the cell `[-5, 5] × [-5, 5] × ℝ`, outside the cube `[-3, 3]³`, the link `L∞` consists of
the two flat bands around the coordinate axes. -/
theorem torusChart_mem_inftyBands_iff_axis {q : EuclideanSpace ℝ (Fin 3)} (h0 : |q 0| ≤ 5)
    (h1 : |q 1| ≤ 5) (hq : ¬∀ k, |q k| ≤ 3) :
    torusChart q ∈ bandSet inftyBands ↔ q 2 = 0 ∧ (|q 1| ≤ 1 / 4 ∨ |q 0| ≤ 1 / 4) := by
  have hq' : ¬∀ k, |mirror q k| ≤ 3 := by
    rw [forall_abs_le_iff] at hq ⊢
    simpa using hq
  rw [torusChart_mem_bandSet_inftyBands, torusChart_mem_zeroBands_iff_axis (q := mirror q)
    (by simpa using h0) (by simpa using h1) hq']
  simp


/-! ### The chart as an oriented coordinate ball -/

/-- The chart is smooth as a map of manifolds. -/
theorem contMDiff_torusChart :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ torusChart :=
  contDiff_torusChart.contMDiff

/-- The chart preserves the standard orientation of `ℝ³`. -/
theorem preserves_torusChart :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) torusChart :=
  fun z => Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (det_fderiv_torusChart_pos z)

/-- The chart is injective on the cube `[-3, 3]³`. -/
theorem injOn_torusChart : Set.InjOn torusChart {p | ∀ k, |p k| ≤ 3} := by
  intro p hp q hq h
  obtain ⟨hp0, hp1, -⟩ := forall_abs_le_iff.1 hp
  obtain ⟨hq0, hq1, -⟩ := forall_abs_le_iff.1 hq
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩, h2⟩ := torusChart_eq_iff.1 h
  rw [abs_le] at hp0 hp1 hq0 hq1
  have hm0 : m = 0 := int_eq_zero (by linarith) (by linarith)
  have hn0 : n = 0 := int_eq_zero (by linarith) (by linarith)
  rw [hm0] at hm
  rw [hn0] at hn
  ext k
  fin_cases k
  · simpa using hm.symm
  · simpa using hn.symm
  · exact h2.symm

/-! ### The three links -/

/-- Inside the image of the cube `[-3, 3]³` the link `L₊` is the image of the standard
crossing: its upper band is the band `(t, s) ↦ (t, s / 4, hill t)`. -/
theorem plusBands_zero_apply {t : ℝ} (ht : |t| ≤ 5) (s : ℝ) :
    plusBands 0 (t / 10, s) =
      torusChart !₂[t, s / 4, Real.smoothTransition (1 - t * t)] := by
  change torusChart (overCore (t / 10, s)) = _
  rw [overCore, hillP_div_ten ht, mul_div_cancel₀ t (by norm_num : (10 : ℝ) ≠ 0)]

/-- Inside the image of the cube `[-3, 3]³` the link `L₊` is the image of the standard
crossing: its lower band is the band `(t, s) ↦ (s / 4, t, -hill t)`. -/
theorem plusBands_one_apply {t : ℝ} (ht : |t| ≤ 5) (s : ℝ) :
    plusBands 1 (t / 10, s) =
      torusChart !₂[s / 4, t, -Real.smoothTransition (1 - t * t)] := by
  change torusChart (underCore (t / 10, s)) = _
  rw [underCore, hillP_div_ten ht, mul_div_cancel₀ t (by norm_num : (10 : ℝ) ≠ 0)]

/-- Inside the image of the cube `[-3, 3]³` the link `L₊` is the image of the standard
crossing. -/
theorem bandSet_plusBands_inter :
    bandSet plusBands ∩ torusChart '' {p | ∀ k, |p k| ≤ 3} =
      torusChart '' (({p | |p 1| ≤ 1 / 4 ∧ p 2 = Real.smoothTransition (1 - p 0 * p 0)} ∪
        {p | |p 0| ≤ 1 / 4 ∧ p 2 = -Real.smoothTransition (1 - p 1 * p 1)}) ∩
          {p | ∀ k, |p k| ≤ 3}) := by
  ext x
  constructor
  · rintro ⟨hx, c, hc, rfl⟩
    obtain ⟨hc0, hc1, -⟩ := forall_abs_le_iff.1 hc
    exact ⟨c, ⟨(torusChart_mem_plusBands_iff (by linarith) (by linarith)).1 hx, hc⟩, rfl⟩
  · rintro ⟨c, ⟨hc', hc⟩, rfl⟩
    obtain ⟨hc0, hc1, -⟩ := forall_abs_le_iff.1 hc
    exact ⟨(torusChart_mem_plusBands_iff (by linarith) (by linarith)).2 hc', c, hc, rfl⟩

/-- Inside the image of the cube `[-3, 3]³` the link `L₀` is the image of the standard
`0`-smoothing. -/
theorem bandSet_zeroBands_inter :
    bandSet zeroBands ∩ torusChart '' {p | ∀ k, |p k| ≤ 3} =
      torusChart '' ({p | p 2 = 0 ∧ |(|p 1 - p 0|) - Real.sqrt ((p 0 + p 1) * (p 0 + p 1) +
        Real.smoothTransition (2 - (p 0 + p 1) * (p 0 + p 1)))| ≤ 1 / 2} ∩
          {p | ∀ k, |p k| ≤ 3}) := by
  have key : ∀ c : EuclideanSpace ℝ (Fin 3), (∀ k, |c k| ≤ 3) →
      (torusChart c ∈ bandSet zeroBands ↔
        c 2 = 0 ∧ |(|c 1 - c 0|) - Real.sqrt ((c 0 + c 1) * (c 0 + c 1) +
          Real.smoothTransition (2 - (c 0 + c 1) * (c 0 + c 1)))| ≤ 1 / 2) := by
    intro c hc
    obtain ⟨hc0, hc1, -⟩ := forall_abs_le_iff.1 hc
    have := abs_add_le (c 0) (c 1)
    exact torusChart_mem_zeroBands_iff (by linarith) (by linarith) (by linarith)
  ext x
  constructor
  · rintro ⟨hx, c, hc, rfl⟩
    exact ⟨c, ⟨(key c hc).1 hx, hc⟩, rfl⟩
  · rintro ⟨c, ⟨hc', hc⟩, rfl⟩
    exact ⟨(key c hc).2 hc', c, hc, rfl⟩

/-- Inside the image of the cube `[-3, 3]³` the link `L∞` is the image of the standard
`∞`-smoothing. -/
theorem bandSet_inftyBands_inter :
    bandSet inftyBands ∩ torusChart '' {p | ∀ k, |p k| ≤ 3} =
      torusChart '' ({p | p 2 = 0 ∧ |(|p 0 + p 1|) - Real.sqrt ((p 1 - p 0) * (p 1 - p 0) +
        Real.smoothTransition (2 - (p 1 - p 0) * (p 1 - p 0)))| ≤ 1 / 2} ∩
          {p | ∀ k, |p k| ≤ 3}) := by
  have key : ∀ c : EuclideanSpace ℝ (Fin 3), (∀ k, |c k| ≤ 3) →
      (torusChart c ∈ bandSet inftyBands ↔
        c 2 = 0 ∧ |(|c 0 + c 1|) - Real.sqrt ((c 1 - c 0) * (c 1 - c 0) +
          Real.smoothTransition (2 - (c 1 - c 0) * (c 1 - c 0)))| ≤ 1 / 2) := by
    intro c hc
    obtain ⟨hc0, hc1, -⟩ := forall_abs_le_iff.1 hc
    have h := abs_add_le (mirror c 0) (mirror c 1)
    rw [torusChart_mem_bandSet_inftyBands, torusChart_mem_zeroBands_iff (q := mirror c)
      (by simpa using by linarith) (by simpa using by linarith)
      (by simp only [mirror_apply_zero, mirror_apply_one, abs_neg] at h ⊢; linarith)]
    simp only [mirror_apply_zero, mirror_apply_one, mirror_apply_two, sub_neg_eq_add,
      neg_add_eq_sub, add_comm (c 1) (c 0)]
  ext x
  constructor
  · rintro ⟨hx, c, hc, rfl⟩
    exact ⟨c, ⟨(key c hc).1 hx, hc⟩, rfl⟩
  · rintro ⟨c, ⟨hc', hc⟩, rfl⟩
    exact ⟨(key c hc).2 hc', c, hc, rfl⟩

/-- The bands of the link `L₊` lie in the image of the torus chart. -/
theorem bandSet_plusBands_subset_range : bandSet plusBands ⊆ Set.range torusChart := by
  rintro x ⟨i, s, t, -, rfl⟩
  exact ⟨plusCores i (s, t), rfl⟩

/-- The band of the link `L₀` lies in the image of the torus chart. -/
theorem bandSet_zeroBands_subset_range : bandSet zeroBands ⊆ Set.range torusChart := by
  rintro x ⟨i, s, t, -, rfl⟩
  exact ⟨zeroCore (s, t), rfl⟩

/-- The band of the link `L∞` lies in the image of the torus chart. -/
theorem bandSet_inftyBands_subset_range : bandSet inftyBands ⊆ Set.range torusChart := by
  rintro x ⟨i, s, t, -, rfl⟩
  exact ⟨mirror (zeroCore (s, t)), torusChart_mirror _⟩

/-- Two subsets of the image of the chart which have the same periodic picture in the cell
`[-5, 5] × [-5, 5] × ℝ` outside the cube `[-3, 3]³` agree outside the image of the cube. -/
theorem diff_image_cube_eq {S T : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : S ⊆ Set.range torusChart) (hT : T ⊆ Set.range torusChart)
    (h : ∀ q : EuclideanSpace ℝ (Fin 3), |q 0| ≤ 5 → |q 1| ≤ 5 → (¬∀ k, |q k| ≤ 3) →
      (torusChart q ∈ S ↔ torusChart q ∈ T)) :
    S \ torusChart '' {p | ∀ k, |p k| ≤ 3} = T \ torusChart '' {p | ∀ k, |p k| ≤ 3} := by
  have key : ∀ x, x ∈ Set.range torusChart → x ∉ torusChart '' {p | ∀ k, |p k| ≤ 3} →
      (x ∈ S ↔ x ∈ T) := by
    rintro x ⟨p, rfl⟩ hx
    obtain ⟨q, h0, h1, hq⟩ := exists_cell p
    rw [← hq] at hx ⊢
    exact h q h0 h1 fun hc => hx ⟨q, hc, rfl⟩
  ext x
  constructor
  · rintro ⟨hx, hC⟩
    exact ⟨(key x (hS hx) hC).1 hx, hC⟩
  · rintro ⟨hx, hC⟩
    exact ⟨(key x (hT hx) hC).2 hx, hC⟩

/-- Outside the image of the cube `[-3, 3]³` the links `L₊` and `L₀` coincide. -/
theorem bandSet_plusBands_diff_eq_zeroBands :
    bandSet plusBands \ torusChart '' {p | ∀ k, |p k| ≤ 3} =
      bandSet zeroBands \ torusChart '' {p | ∀ k, |p k| ≤ 3} :=
  diff_image_cube_eq bandSet_plusBands_subset_range bandSet_zeroBands_subset_range
    fun _ h0 h1 hq => (torusChart_mem_plusBands_iff_axis h0 h1 hq).trans
      (torusChart_mem_zeroBands_iff_axis h0 h1 hq).symm

/-- Outside the image of the cube `[-3, 3]³` the links `L₊` and `L∞` coincide. -/
theorem bandSet_plusBands_diff_eq_inftyBands :
    bandSet plusBands \ torusChart '' {p | ∀ k, |p k| ≤ 3} =
      bandSet inftyBands \ torusChart '' {p | ∀ k, |p k| ≤ 3} :=
  diff_image_cube_eq bandSet_plusBands_subset_range bandSet_inftyBands_subset_range
    fun _ h0 h1 hq => (torusChart_mem_plusBands_iff_axis h0 h1 hq).trans
      (torusChart_mem_inftyBands_iff_axis h0 h1 hq).symm

/-- The framed link `L₊` in `ℝ³`: a meridian and the outer equator of a torus of revolution,
thickened to bands in the torus, the meridian passing outside the equator at their crossing
point. -/
def plusLink : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  ⟨bandSet plusBands, 2, plusBands, isBandFamily_plusBands, rfl⟩

/-- The framed knot `L₀` in `ℝ³`: a band in the torus winding once around it in each
direction. -/
def zeroLink : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  ⟨bandSet zeroBands, 1, zeroBands, isBandFamily_zeroBands, rfl⟩

/-- The framed knot `L∞` in `ℝ³`: the mirror image of `L₀`. -/
def inftyLink : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  ⟨bandSet inftyBands, 1, inftyBands, isBandFamily_inftyBands, rfl⟩

/-- The underlying set of the framed link `L₊` is the set swept out by its bands. -/
@[simp] theorem coe_plusLink : (plusLink : Set (EuclideanSpace ℝ (Fin 3))) = bandSet plusBands :=
  rfl

/-- The underlying set of the framed knot `L₀` is the set swept out by its band. -/
@[simp] theorem coe_zeroLink : (zeroLink : Set (EuclideanSpace ℝ (Fin 3))) = bandSet zeroBands :=
  rfl

/-- The underlying set of the framed knot `L∞` is the set swept out by its band. -/
@[simp] theorem coe_inftyLink :
    (inftyLink : Set (EuclideanSpace ℝ (Fin 3))) = bandSet inftyBands :=
  rfl

end Skein.HopfTriple
