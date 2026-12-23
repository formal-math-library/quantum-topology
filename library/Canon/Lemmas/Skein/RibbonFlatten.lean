/-
A change of coordinates of the standard ball which lays the ends of vertical ribbons flat.
-/
import Canon.Lemmas.Skein.CubeChart
import Canon.Lemmas.Skein.Pictures
import Canon.Lemmas.Analysis.GaussLinking.CubeLinking
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Laying the ends of vertical ribbons flat

The standard pictures of the skein relation of tangles are made of vertical ribbons: the band
coordinate runs in the direction of the third coordinate.  The local formula for the Gauss
linking integrals of the edges of bands meeting a coordinate cube (`GaussLinking.IsInsidePair`)
is stated for bands whose edges leave the cube side by side, at height `0`, and stay in the slab
`|z| ≤ 1`.  This file provides a diffeomorphism of `ℝ³` which preserves the standard ball and
brings vertical ribbons along the coordinate axes into this position:

* near the first coordinate axis, where `|x| ≥ 2`, it rotates about this axis, by an angle which
  grows from `0` to a quarter turn (reached before `|x| = 3`); likewise near the second axis;
* it compresses the heights, fixing the heights `0`, `3` and `-3`, so that heights up to `5/4`
  become at most `1`.

## Main definitions and results

* `Skein.armProfile`, `Skein.twistSin`, `Skein.twistCos`: the profile of the rotation along an
  axis, and the sine and cosine of the angle.
* `Skein.heightSquash`: the compression of the heights.
* `Skein.ribbonFlatten`, `Skein.ribbonChart`: the diffeomorphism and its inverse; they are smooth,
  inverse to each other and preserve the standard ball.
* `Skein.ribbonFlatten_of_sq_le`, `Skein.ribbonFlatten_fst_axis`, `Skein.ribbonFlatten_snd_axis`:
  the diffeomorphism away from the arms, and on a thin vertical ribbon along each axis.
* `Skein.pos_det3_comp_ribbonChart`: composing a chart with `Skein.ribbonChart` does not change
  the sign of its Jacobian determinant.
-/

open Set

open scoped ContDiff

noncomputable section

namespace Skein

open Knot (coords3 coords3_injective coords3_apply)

open GaussLinking

/-! ### The profiles -/

/-- The profile of the rotation along an axis: a smooth even function which vanishes where
`x² ≤ 4` and equals `1` where `x² ≥ 9/2`. -/
def armProfile (x : ℝ) : ℝ :=
  Real.smoothTransition (2 * (x * x) - 8)

/-- The profile of the rotation across an axis: a smooth function of the squared distance `w` to
the axis which equals `1` where `w ≤ 1/8` and vanishes where `w ≥ 1/4`. -/
def tubeProfile (w : ℝ) : ℝ :=
  1 - Real.smoothTransition (8 * w - 1)

/-- The profile along an axis vanishes where `x² ≤ 4`. -/
theorem armProfile_eq_zero {x : ℝ} (h : x * x ≤ 4) : armProfile x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The profile along an axis equals `1` where `x² ≥ 9/2`. -/
theorem armProfile_eq_one {x : ℝ} (h : 9 / 2 ≤ x * x) : armProfile x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The profile along an axis is nonnegative. -/
theorem armProfile_nonneg (x : ℝ) : 0 ≤ armProfile x :=
  Real.smoothTransition.nonneg _

/-- The profile along an axis is at most `1`. -/
theorem armProfile_le_one (x : ℝ) : armProfile x ≤ 1 :=
  Real.smoothTransition.le_one _

/-- The profile along an axis is smooth. -/
theorem contDiff_armProfile : ContDiff ℝ ∞ armProfile := by
  have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  unfold armProfile
  fun_prop

/-- The profile across an axis equals `1` where `w ≤ 1/8`. -/
theorem tubeProfile_eq_one {w : ℝ} (h : w ≤ 1 / 8) : tubeProfile w = 1 := by
  unfold tubeProfile
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

/-- The profile across an axis vanishes where `w ≥ 1/4`. -/
theorem tubeProfile_eq_zero {w : ℝ} (h : 1 / 4 ≤ w) : tubeProfile w = 0 := by
  unfold tubeProfile
  rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]

/-- The profile across an axis is smooth. -/
theorem contDiff_tubeProfile : ContDiff ℝ ∞ tubeProfile := by
  have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  unfold tubeProfile
  fun_prop

/-- The sine of the angle of the rotation about an axis, at the point `x` of the axis. -/
def twistSin (x : ℝ) : ℝ :=
  Real.sin (Real.pi / 2 * armProfile x)

/-- The cosine of the angle of the rotation about an axis, at the point `x` of the axis. -/
def twistCos (x : ℝ) : ℝ :=
  Real.cos (Real.pi / 2 * armProfile x)

/-- The angle of the rotation at a point of the axis lies between `0` and a quarter turn. -/
theorem armTwistAngle_mem (x : ℝ) :
    Real.pi / 2 * armProfile x ∈ Icc (0 : ℝ) (Real.pi / 2) := by
  have h0 := armProfile_nonneg x
  have h1 := armProfile_le_one x
  have hpi := Real.pi_pos
  constructor
  · positivity
  · nlinarith

/-- The sine of the angle of the rotation is nonnegative. -/
theorem twistSin_nonneg (x : ℝ) : 0 ≤ twistSin x :=
  Real.sin_nonneg_of_nonneg_of_le_pi (armTwistAngle_mem x).1
    ((armTwistAngle_mem x).2.trans (by linarith [Real.pi_pos]))

/-- The cosine of the angle of the rotation is nonnegative. -/
theorem twistCos_nonneg (x : ℝ) : 0 ≤ twistCos x :=
  Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [(armTwistAngle_mem x).1, Real.pi_pos]) (armTwistAngle_mem x).2

/-- The sine of the angle of the rotation is at most `1`. -/
theorem twistSin_le_one (x : ℝ) : twistSin x ≤ 1 :=
  Real.sin_le_one _

/-- The cosine of the angle of the rotation is at most `1`. -/
theorem twistCos_le_one (x : ℝ) : twistCos x ≤ 1 :=
  Real.cos_le_one _

/-- The squares of the sine and of the cosine of the angle of the rotation add up to `1`. -/
theorem twistSin_sq_add_twistCos_sq (x : ℝ) : twistSin x ^ 2 + twistCos x ^ 2 = 1 :=
  Real.sin_sq_add_cos_sq _

/-- There is no rotation where `x² ≤ 4`: the sine of the angle vanishes. -/
theorem twistSin_eq_zero {x : ℝ} (h : x * x ≤ 4) : twistSin x = 0 := by
  rw [twistSin, armProfile_eq_zero h, mul_zero, Real.sin_zero]

/-- There is no rotation where `x² ≤ 4`: the cosine of the angle is `1`. -/
theorem twistCos_eq_one {x : ℝ} (h : x * x ≤ 4) : twistCos x = 1 := by
  rw [twistCos, armProfile_eq_zero h, mul_zero, Real.cos_zero]

/-- The rotation is a quarter turn where `x² ≥ 9/2`: the sine of the angle is `1`. -/
theorem twistSin_eq_one {x : ℝ} (h : 9 / 2 ≤ x * x) : twistSin x = 1 := by
  rw [twistSin, armProfile_eq_one h, mul_one, Real.sin_pi_div_two]

/-- The rotation is a quarter turn where `x² ≥ 9/2`: the cosine of the angle vanishes. -/
theorem twistCos_eq_zero {x : ℝ} (h : 9 / 2 ≤ x * x) : twistCos x = 0 := by
  rw [twistCos, armProfile_eq_one h, mul_one, Real.cos_pi_div_two]

/-- Where the sine of the angle vanishes, its cosine is `1`. -/
theorem twistCos_eq_one_of_twistSin_eq_zero {x : ℝ} (h : twistSin x = 0) : twistCos x = 1 := by
  have h1 := twistSin_sq_add_twistCos_sq x
  have h2 := twistCos_nonneg x
  rw [h] at h1
  nlinarith

/-- The sine of the angle of the rotation is a smooth function on the axis. -/
theorem contDiff_twistSin : ContDiff ℝ ∞ twistSin := by
  have h := contDiff_armProfile
  unfold twistSin
  fun_prop

/-- The cosine of the angle of the rotation is a smooth function on the axis. -/
theorem contDiff_twistCos : ContDiff ℝ ∞ twistCos := by
  have h := contDiff_armProfile
  unfold twistCos
  fun_prop

/-! ### The rotation about the first axis -/

/-- The angle of the rotation about an axis at a point of the axis with parameter `x`, at squared
distance `w` from the axis. -/
def armTwistAngle (x w : ℝ) : ℝ :=
  Real.pi / 2 * (armProfile x * tubeProfile w)

/-- The rotation about the first coordinate axis, in coordinates: the point `(x, y, z)` is turned
about the axis by `s` times the angle `armTwistAngle x (y² + z²)`, from the third coordinate
direction towards the second.  For `s = 1` it lays the ends of a thin vertical ribbon along the
axis flat; for `s = -1` it is the inverse map. -/
def twistX (s : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1,
    p.2.1 * Real.cos (s * armTwistAngle p.1 (p.2.1 ^ 2 + p.2.2 ^ 2)) +
      p.2.2 * Real.sin (s * armTwistAngle p.1 (p.2.1 ^ 2 + p.2.2 ^ 2)),
    -p.2.1 * Real.sin (s * armTwistAngle p.1 (p.2.1 ^ 2 + p.2.2 ^ 2)) +
      p.2.2 * Real.cos (s * armTwistAngle p.1 (p.2.1 ^ 2 + p.2.2 ^ 2)))

/-- The rotation about the first axis is smooth. -/
theorem contDiff_twistX (s : ℝ) : ContDiff ℝ ∞ (twistX s) := by
  have h1 := contDiff_armProfile
  have h2 := contDiff_tubeProfile
  unfold twistX armTwistAngle
  fun_prop

/-- The rotation about the first axis preserves the distance to the axis. -/
theorem twistX_sq_add_sq (s : ℝ) (p : ℝ × ℝ × ℝ) :
    (twistX s p).2.1 ^ 2 + (twistX s p).2.2 ^ 2 = p.2.1 ^ 2 + p.2.2 ^ 2 := by
  have h := Real.sin_sq_add_cos_sq (s * armTwistAngle p.1 (p.2.1 ^ 2 + p.2.2 ^ 2))
  simp only [twistX]
  linear_combination (p.2.1 ^ 2 + p.2.2 ^ 2) * h

/-- The rotations about the first axis by opposite angles are inverse to each other. -/
theorem twistX_neg_twistX (s : ℝ) (p : ℝ × ℝ × ℝ) : twistX (-s) (twistX s p) = p := by
  have hr := twistX_sq_add_sq s p
  have h := Real.sin_sq_add_cos_sq (s * armTwistAngle p.1 (p.2.1 ^ 2 + p.2.2 ^ 2))
  have e : twistX (-s) (twistX s p) =
      (p.1,
        (twistX s p).2.1 * Real.cos (s * armTwistAngle p.1 (p.2.1 ^ 2 + p.2.2 ^ 2)) -
          (twistX s p).2.2 * Real.sin (s * armTwistAngle p.1 (p.2.1 ^ 2 + p.2.2 ^ 2)),
        (twistX s p).2.1 * Real.sin (s * armTwistAngle p.1 (p.2.1 ^ 2 + p.2.2 ^ 2)) +
          (twistX s p).2.2 * Real.cos (s * armTwistAngle p.1 (p.2.1 ^ 2 + p.2.2 ^ 2))) := by
    conv_lhs => rw [twistX]
    rw [hr]
    have e1 : (twistX s p).1 = p.1 := rfl
    rw [e1, neg_mul, Real.cos_neg, Real.sin_neg]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp only
      ring
    · simp only
      ring
  rw [e]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp only [twistX]
    linear_combination p.2.1 * h
  · simp only [twistX]
    linear_combination p.2.2 * h

/-- Where the angle vanishes the rotation about the first axis is the identity. -/
theorem twistX_eq_self {s : ℝ} {p : ℝ × ℝ × ℝ}
    (h : armTwistAngle p.1 (p.2.1 ^ 2 + p.2.2 ^ 2) = 0) : twistX s p = p := by
  simp [twistX, h]

/-- The rotation about the first axis is the identity at the points with `x² ≤ 4`. -/
theorem twistX_of_sq_le {s : ℝ} {p : ℝ × ℝ × ℝ} (h : p.1 * p.1 ≤ 4) : twistX s p = p :=
  twistX_eq_self (by rw [armTwistAngle, armProfile_eq_zero h, zero_mul, mul_zero])

/-- The rotation about the first axis moves the second and the third coordinate only within the
tube of radius `1/2` about the axis. -/
theorem abs_twistX_le (s : ℝ) (p : ℝ × ℝ × ℝ) :
    |(twistX s p).2.1| ≤ max |p.2.1| (1 / 2) ∧ |(twistX s p).2.2| ≤ max |p.2.2| (1 / 2) := by
  rcases le_or_gt (1 / 4) (p.2.1 ^ 2 + p.2.2 ^ 2) with h | h
  · rw [twistX_eq_self (by rw [armTwistAngle, tubeProfile_eq_zero h, mul_zero, mul_zero])]
    exact ⟨le_max_left _ _, le_max_left _ _⟩
  · have hr := twistX_sq_add_sq s p
    constructor
    · refine le_max_of_le_right (abs_le.2 ⟨?_, ?_⟩) <;>
        nlinarith [sq_nonneg (twistX s p).2.2, sq_nonneg ((twistX s p).2.1 + 1 / 2),
          sq_nonneg ((twistX s p).2.1 - 1 / 2)]
    · refine le_max_of_le_right (abs_le.2 ⟨?_, ?_⟩) <;>
        nlinarith [sq_nonneg (twistX s p).2.1, sq_nonneg ((twistX s p).2.2 + 1 / 2),
          sq_nonneg ((twistX s p).2.2 - 1 / 2)]

/-- The rotation about the first axis on a thin vertical ribbon along the axis. -/
theorem twistX_fst_axis {x z : ℝ} (hz : z * z ≤ 1 / 8) :
    twistX 1 (x, 0, z) = (x, z * twistSin x, z * twistCos x) := by
  have h : armTwistAngle x ((0 : ℝ) ^ 2 + z ^ 2) = Real.pi / 2 * armProfile x := by
    rw [armTwistAngle, tubeProfile_eq_one (by nlinarith), mul_one]
  simp only [twistX, h, one_mul, twistSin, twistCos]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp
  · simp

/-! ### The rotation about the second axis -/

/-- The exchange of the first two coordinates. -/
def swapXY (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.2.1, p.1, p.2.2)

/-- The rotation about the second coordinate axis, in coordinates: the rotation about the first
axis, with the first two coordinates exchanged. -/
def twistY (s : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  swapXY (twistX s (swapXY p))

/-- The exchange of the first two coordinates is smooth. -/
theorem contDiff_swapXY : ContDiff ℝ ∞ swapXY := by
  unfold swapXY
  fun_prop

/-- The rotation about the second axis is smooth. -/
theorem contDiff_twistY (s : ℝ) : ContDiff ℝ ∞ (twistY s) :=
  contDiff_swapXY.comp ((contDiff_twistX s).comp contDiff_swapXY)

/-- The rotations about the second axis by opposite angles are inverse to each other. -/
theorem twistY_neg_twistY (s : ℝ) (p : ℝ × ℝ × ℝ) : twistY (-s) (twistY s p) = p := by
  have e : swapXY (swapXY (twistX s (swapXY p))) = twistX s (swapXY p) := rfl
  rw [twistY, twistY, e, twistX_neg_twistX]
  rfl

/-- The rotation about the second axis is the identity at the points with `y² ≤ 4`. -/
theorem twistY_of_sq_le {s : ℝ} {p : ℝ × ℝ × ℝ} (h : p.2.1 * p.2.1 ≤ 4) : twistY s p = p := by
  rw [twistY, twistX_of_sq_le (p := swapXY p) h]
  rfl

/-- The rotation about the second axis moves the first and the third coordinate only within the
tube of radius `1/2` about the axis. -/
theorem abs_twistY_le (s : ℝ) (p : ℝ × ℝ × ℝ) :
    |(twistY s p).1| ≤ max |p.1| (1 / 2) ∧ |(twistY s p).2.2| ≤ max |p.2.2| (1 / 2) :=
  abs_twistX_le s (swapXY p)

/-- The rotation about the second axis on a thin vertical ribbon along the axis. -/
theorem twistY_snd_axis {y z : ℝ} (hz : z * z ≤ 1 / 8) :
    twistY 1 (0, y, z) = (z * twistSin y, y, z * twistCos y) := by
  have e : swapXY (0, y, z) = (y, 0, z) := rfl
  rw [twistY, e, twistX_fst_axis hz]
  rfl

/-! ### The compression of the heights -/

/-- The compression of the heights: the odd increasing diffeomorphism
`z ↦ 3 sinh (2 z / 3) / sinh 2` of the line, which fixes `0`, `3` and `-3` and maps
`[-5/4, 5/4]` into `[-1, 1]`. -/
def heightSquash (z : ℝ) : ℝ :=
  3 * Real.sinh (2 * z / 3) / Real.sinh 2

/-- The inverse of the compression of the heights: `z ↦ 3/2 arsinh (z sinh 2 / 3)`. -/
def heightStretch (z : ℝ) : ℝ :=
  3 / 2 * Real.arsinh (z * Real.sinh 2 / 3)

/-- The hyperbolic sine of `2` is positive. -/
theorem sinh_two_pos : 0 < Real.sinh 2 :=
  Real.sinh_pos_iff.2 (by norm_num)

/-- The compression of the heights is smooth. -/
theorem contDiff_heightSquash : ContDiff ℝ ∞ heightSquash := by
  have h : ContDiff ℝ ∞ Real.sinh := Real.contDiff_sinh
  unfold heightSquash
  fun_prop

/-- The inverse of the compression of the heights is smooth. -/
theorem contDiff_heightStretch : ContDiff ℝ ∞ heightStretch := by
  have h : ContDiff ℝ ∞ Real.arsinh := Real.contDiff_arsinh
  unfold heightStretch
  fun_prop

/-- The compression of the heights undoes its inverse. -/
theorem heightSquash_heightStretch (z : ℝ) : heightSquash (heightStretch z) = z := by
  have h := sinh_two_pos.ne'
  unfold heightSquash heightStretch
  rw [show 2 * (3 / 2 * Real.arsinh (z * Real.sinh 2 / 3)) / 3 =
    Real.arsinh (z * Real.sinh 2 / 3) by ring, Real.sinh_arsinh]
  field_simp

/-- The inverse of the compression of the heights undoes it. -/
theorem heightStretch_heightSquash (z : ℝ) : heightStretch (heightSquash z) = z := by
  have h := sinh_two_pos.ne'
  unfold heightSquash heightStretch
  rw [show 3 * Real.sinh (2 * z / 3) / Real.sinh 2 * Real.sinh 2 / 3 = Real.sinh (2 * z / 3) by
    field_simp, Real.arsinh_sinh]
  ring

/-- The compression of the heights is strictly increasing. -/
theorem strictMono_heightSquash : StrictMono heightSquash := by
  intro a b hab
  unfold heightSquash
  have h : Real.sinh (2 * a / 3) < Real.sinh (2 * b / 3) := Real.sinh_lt_sinh.2 (by linarith)
  exact div_lt_div_of_pos_right (by linarith) sinh_two_pos

/-- The inverse of the compression of the heights is strictly increasing. -/
theorem strictMono_heightStretch : StrictMono heightStretch := by
  intro a b hab
  unfold heightStretch
  have h : a * Real.sinh 2 / 3 < b * Real.sinh 2 / 3 := by
    have := mul_lt_mul_of_pos_right hab sinh_two_pos
    linarith
  have := Real.arsinh_strictMono h
  linarith

/-- The compression of the heights fixes the height `0`. -/
@[simp]
theorem heightSquash_zero : heightSquash 0 = 0 := by
  simp [heightSquash]

/-- The compression of the heights is odd. -/
theorem heightSquash_neg (z : ℝ) : heightSquash (-z) = -heightSquash z := by
  unfold heightSquash
  rw [show 2 * -z / 3 = -(2 * z / 3) by ring, Real.sinh_neg]
  ring

/-- The compression of the heights fixes the height `3`. -/
theorem heightSquash_three : heightSquash 3 = 3 := by
  have h := sinh_two_pos.ne'
  unfold heightSquash
  rw [show (2 : ℝ) * 3 / 3 = 2 by norm_num]
  field_simp

/-- The inverse of the compression of the heights is odd. -/
theorem heightStretch_neg (z : ℝ) : heightStretch (-z) = -heightStretch z := by
  unfold heightStretch
  rw [show -z * Real.sinh 2 / 3 = -(z * Real.sinh 2 / 3) by ring, Real.arsinh_neg]
  ring

/-- The inverse of the compression of the heights fixes the height `3`. -/
theorem heightStretch_three : heightStretch 3 = 3 := by
  have h := heightStretch_heightSquash 3
  rwa [heightSquash_three] at h

/-- The compression of the heights preserves the interval `[-3, 3]`. -/
theorem abs_heightSquash_le_three {z : ℝ} (hz : |z| ≤ 3) : |heightSquash z| ≤ 3 := by
  have h := abs_le.1 hz
  have h1 := strictMono_heightSquash.monotone h.2
  have h2 := strictMono_heightSquash.monotone h.1
  rw [heightSquash_three] at h1
  rw [heightSquash_neg, heightSquash_three] at h2
  exact abs_le.2 ⟨h2, h1⟩

/-- The inverse of the compression of the heights preserves the interval `[-3, 3]`. -/
theorem abs_heightStretch_le_three {z : ℝ} (hz : |z| ≤ 3) : |heightStretch z| ≤ 3 := by
  have h := abs_le.1 hz
  have h1 := strictMono_heightStretch.monotone h.2
  have h2 := strictMono_heightStretch.monotone h.1
  rw [heightStretch_three] at h1
  rw [heightStretch_neg, heightStretch_three] at h2
  exact abs_le.2 ⟨h2, h1⟩

/-- The hyperbolic cosine of `1` is at least `3/2`. -/
theorem three_half_le_cosh_one : 3 / 2 ≤ Real.cosh 1 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have h3 : (1 : ℝ) / 3 ≤ Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos 1) (by linarith)
  rw [Real.cosh_eq]
  linarith

/-- The compression of the heights maps the height `5/4` below the height `1`. -/
theorem heightSquash_five_quarters_le : heightSquash (5 / 4) ≤ 1 := by
  have h1 : Real.sinh (2 * (5 / 4) / 3) ≤ Real.sinh 1 := Real.sinh_le_sinh.2 (by norm_num)
  have h2 : Real.sinh 2 = 2 * Real.sinh 1 * Real.cosh 1 := by
    rw [← Real.sinh_two_mul, mul_one]
  have h3 : 0 < Real.sinh 1 := Real.sinh_pos_iff.2 one_pos
  have h4 := three_half_le_cosh_one
  unfold heightSquash
  rw [div_le_one sinh_two_pos, h2]
  nlinarith

/-- The compression of the heights maps `[-5/4, 5/4]` into `[-1, 1]`. -/
theorem abs_heightSquash_le_one {z : ℝ} (hz : |z| ≤ 5 / 4) : |heightSquash z| ≤ 1 := by
  have h := abs_le.1 hz
  have h1 := (strictMono_heightSquash.monotone h.2).trans heightSquash_five_quarters_le
  have h2 := strictMono_heightSquash.monotone h.1
  rw [heightSquash_neg] at h2
  exact abs_le.2 ⟨by linarith [heightSquash_five_quarters_le], h1⟩

/-- The compression of the heights preserves the sign. -/
theorem heightSquash_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ heightSquash z := by
  have h := strictMono_heightSquash.monotone hz
  rwa [heightSquash_zero] at h

/-- The compression of the heights preserves the sign. -/
theorem heightSquash_nonpos {z : ℝ} (hz : z ≤ 0) : heightSquash z ≤ 0 := by
  have h := strictMono_heightSquash.monotone hz
  rwa [heightSquash_zero] at h

/-! ### The diffeomorphism in coordinates -/

/-- The flattening diffeomorphism in coordinates: the rotation about the first axis, then the
rotation about the second axis, then the compression of the heights. -/
def flattenCoords (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((twistY 1 (twistX 1 p)).1, (twistY 1 (twistX 1 p)).2.1, heightSquash (twistY 1 (twistX 1 p)).2.2)

/-- The inverse of the flattening diffeomorphism in coordinates. -/
def chartCoords (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  twistX (-1) (twistY (-1) (p.1, p.2.1, heightStretch p.2.2))

/-- The flattening diffeomorphism is smooth, in coordinates. -/
theorem contDiff_flattenCoords : ContDiff ℝ ∞ flattenCoords := by
  have h : ContDiff ℝ ∞ fun p => twistY 1 (twistX 1 p) :=
    (contDiff_twistY 1).comp (contDiff_twistX 1)
  exact h.fst.prodMk (h.snd.fst.prodMk (contDiff_heightSquash.comp h.snd.snd))

/-- The inverse of the flattening diffeomorphism is smooth, in coordinates. -/
theorem contDiff_chartCoords : ContDiff ℝ ∞ chartCoords := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, heightStretch p.2.2) := by
    have h' := contDiff_heightStretch
    fun_prop
  exact (contDiff_twistX (-1)).comp ((contDiff_twistY (-1)).comp h)

/-- The flattening diffeomorphism undoes its inverse, in coordinates. -/
theorem flattenCoords_chartCoords (p : ℝ × ℝ × ℝ) : flattenCoords (chartCoords p) = p := by
  have h1 := twistX_neg_twistX (-1) (twistY (-1) (p.1, p.2.1, heightStretch p.2.2))
  have h2 := twistY_neg_twistY (-1) (p.1, p.2.1, heightStretch p.2.2)
  rw [neg_neg] at h1 h2
  unfold flattenCoords chartCoords
  rw [h1, h2]
  simp only [heightSquash_heightStretch]

/-- The inverse of the flattening diffeomorphism undoes it, in coordinates. -/
theorem chartCoords_flattenCoords (p : ℝ × ℝ × ℝ) : chartCoords (flattenCoords p) = p := by
  unfold flattenCoords chartCoords
  simp only [heightStretch_heightSquash]
  rw [twistY_neg_twistY, twistX_neg_twistX]

/-- The flattening diffeomorphism preserves the coordinate cube. -/
theorem flattenCoords_mem_cube {p : ℝ × ℝ × ℝ} (hp : p ∈ cube) : flattenCoords p ∈ cube := by
  obtain ⟨h1, h2, h3⟩ := hp
  have hx := abs_twistX_le 1 p
  have hy := abs_twistY_le 1 (twistX 1 p)
  have e1 : (twistX 1 p).1 = p.1 := rfl
  have e2 : (twistY 1 (twistX 1 p)).2.1 = (twistX 1 p).2.1 := rfl
  have hb : max |p.2.1| (1 / 2) ≤ 3 := max_le h2 (by norm_num)
  have hc : max |p.2.2| (1 / 2) ≤ 3 := max_le h3 (by norm_num)
  refine ⟨?_, ?_, abs_heightSquash_le_three ?_⟩
  · refine hy.1.trans (max_le ?_ (by norm_num))
    rw [e1]
    exact h1
  · show |(twistY 1 (twistX 1 p)).2.1| ≤ 3
    rw [e2]
    exact hx.1.trans hb
  · exact hy.2.trans (max_le (hx.2.trans hc) (by norm_num))

/-- The inverse of the flattening diffeomorphism preserves the coordinate cube. -/
theorem chartCoords_mem_cube {p : ℝ × ℝ × ℝ} (hp : p ∈ cube) : chartCoords p ∈ cube := by
  obtain ⟨h1, h2, h3⟩ := hp
  have hy := abs_twistY_le (-1) (p.1, p.2.1, heightStretch p.2.2)
  have hx := abs_twistX_le (-1) (twistY (-1) (p.1, p.2.1, heightStretch p.2.2))
  have e1 : (twistY (-1) (p.1, p.2.1, heightStretch p.2.2)).2.1 = p.2.1 := rfl
  have e2 : (twistX (-1) (twistY (-1) (p.1, p.2.1, heightStretch p.2.2))).1 =
      (twistY (-1) (p.1, p.2.1, heightStretch p.2.2)).1 := rfl
  have h3' : |heightStretch p.2.2| ≤ 3 := abs_heightStretch_le_three h3
  refine ⟨?_, ?_, ?_⟩
  · show |(twistX (-1) (twistY (-1) (p.1, p.2.1, heightStretch p.2.2))).1| ≤ 3
    rw [e2]
    exact hy.1.trans (max_le h1 (by norm_num))
  · refine hx.1.trans (max_le ?_ (by norm_num))
    rw [e1]
    exact h2
  · exact hx.2.trans (max_le (hy.2.trans (max_le h3' (by norm_num))) (by norm_num))

/-- The flattening diffeomorphism maps the points off the vertical faces of the cube to such
points. -/
theorem flattenCoords_lt {p : ℝ × ℝ × ℝ} (hp : max |p.1| |p.2.1| < 3) :
    max |(flattenCoords p).1| |(flattenCoords p).2.1| < 3 := by
  have hx := abs_twistX_le 1 p
  have hy := abs_twistY_le 1 (twistX 1 p)
  have e1 : (twistX 1 p).1 = p.1 := rfl
  have e2 : (twistY 1 (twistX 1 p)).2.1 = (twistX 1 p).2.1 := rfl
  rw [max_lt_iff] at hp ⊢
  constructor
  · refine lt_of_le_of_lt hy.1 (max_lt ?_ (by norm_num))
    rw [e1]
    exact hp.1
  · show |(twistY 1 (twistX 1 p)).2.1| < 3
    rw [e2]
    exact lt_of_le_of_lt hx.1 (max_lt hp.2 (by norm_num))

/-- Away from the arms the flattening diffeomorphism only compresses the heights. -/
theorem flattenCoords_of_sq_le {p : ℝ × ℝ × ℝ} (hx : p.1 * p.1 ≤ 4) (hy : p.2.1 * p.2.1 ≤ 4) :
    flattenCoords p = (p.1, p.2.1, heightSquash p.2.2) := by
  unfold flattenCoords
  rw [twistX_of_sq_le hx, twistY_of_sq_le hy]

/-- The flattening diffeomorphism on a thin vertical ribbon along the first axis. -/
theorem flattenCoords_fst_axis {x z : ℝ} (hz : z * z ≤ 1 / 8) :
    flattenCoords (x, 0, z) = (x, z * twistSin x, heightSquash (z * twistCos x)) := by
  have h1 : (z * twistSin x) * (z * twistSin x) ≤ 4 := by
    have hs := twistSin_nonneg x
    have hs' := twistSin_le_one x
    have : (z * twistSin x) * (z * twistSin x) ≤ z * z := by
      have h2 : twistSin x * twistSin x ≤ 1 := by nlinarith
      nlinarith [mul_self_nonneg z]
    linarith
  unfold flattenCoords
  rw [twistX_fst_axis hz, twistY_of_sq_le (p := (x, z * twistSin x, z * twistCos x)) h1]

/-- The flattening diffeomorphism on a thin vertical ribbon along the second axis. -/
theorem flattenCoords_snd_axis {y z : ℝ} (hz : z * z ≤ 1 / 8) :
    flattenCoords (0, y, z) = (z * twistSin y, y, heightSquash (z * twistCos y)) := by
  unfold flattenCoords
  rw [twistX_of_sq_le (p := (0, y, z)) (by norm_num), twistY_snd_axis hz]

/-! ### The sign of the Jacobian determinant -/

/-- **A diffeomorphism of `ℝ³` has Jacobian determinant of constant sign.**  If a continuously
differentiable map `F` of `ℝ × ℝ × ℝ` has a differentiable left inverse and its Jacobian
determinant is positive at one point, it is positive at every point. -/
theorem det3_fderiv_pos_of_leftInverse {F G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hF : ContDiff ℝ 1 F)
    (hG : Differentiable ℝ G) (hGF : ∀ p, G (F p) = p) {p₀ : ℝ × ℝ × ℝ}
    (h0 : 0 < det3 (fderiv ℝ F p₀ (1, 0, 0)) (fderiv ℝ F p₀ (0, 1, 0)) (fderiv ℝ F p₀ (0, 0, 1)))
    (p : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ F p (1, 0, 0)) (fderiv ℝ F p (0, 1, 0)) (fderiv ℝ F p (0, 0, 1)) := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ × ℝ × ℝ → ℝ, D = fun q =>
      det3 (fderiv ℝ F q (1, 0, 0)) (fderiv ℝ F q (0, 1, 0)) (fderiv ℝ F q (0, 0, 1)) := ⟨_, rfl⟩
  have hFd : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hne : ∀ q, D q ≠ 0 := by
    intro q
    have hcomp : HasFDerivAt (fun x => G (F x)) ((fderiv ℝ G (F q)).comp (fderiv ℝ F q)) q :=
      (hG (F q)).hasFDerivAt.comp q (hFd q).hasFDerivAt
    have hid : HasFDerivAt (fun x => G (F x)) (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) q := by
      have e : (fun x => G (F x)) = id := funext hGF
      rw [e]
      exact hasFDerivAt_id q
    have heq := hcomp.unique hid
    have key : ∀ v, fderiv ℝ G (F q) (fderiv ℝ F q v) = v := fun v => by
      have := congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ => L v) heq
      simpa using this
    have h1 := det3_map (fderiv ℝ G (F q)) (fderiv ℝ F q (1, 0, 0)) (fderiv ℝ F q (0, 1, 0))
      (fderiv ℝ F q (0, 0, 1))
    rw [key, key, key] at h1
    have h2 : det3 ((1 : ℝ), (0 : ℝ), (0 : ℝ)) (0, 1, 0) (0, 0, 1) = 1 := by simp [det3]
    rw [h2] at h1
    intro h3
    have h4 : det3 (fderiv ℝ F q (1, 0, 0)) (fderiv ℝ F q (0, 1, 0)) (fderiv ℝ F q (0, 0, 1)) =
        0 := by
      rw [hD] at h3
      exact h3
    rw [h4, mul_zero] at h1
    exact one_ne_zero h1
  have hcont : Continuous D := by
    have hc : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
    have hv : ∀ v : ℝ × ℝ × ℝ, Continuous fun q => fderiv ℝ F q v := fun v =>
      hc.clm_apply continuous_const
    have h1 := hv (1, 0, 0)
    have h2 := hv (0, 1, 0)
    have h3 := hv (0, 0, 1)
    rw [hD]
    unfold det3
    fun_prop
  have hp0 : 0 < D p₀ := by
    rw [hD]
    exact h0
  suffices h : 0 < D p by
    rw [hD] at h
    exact h
  by_contra hneg
  have hlt : D p < 0 := lt_of_le_of_ne (not_lt.1 hneg) (hne p)
  have hseg : ContinuousOn (fun t : ℝ => D (p₀ + t • (p - p₀))) (Icc 0 1) :=
    (hcont.comp (by fun_prop)).continuousOn
  have hmem : (0 : ℝ) ∈ Icc (D (p₀ + (1 : ℝ) • (p - p₀))) (D (p₀ + (0 : ℝ) • (p - p₀))) := by
    rw [one_smul, zero_smul, add_zero, add_sub_cancel]
    exact ⟨hlt.le, hp0.le⟩
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc' zero_le_one hseg hmem
  exact hne _ ht

/-- The derivative of the inverse of the compression of the heights is positive at `0`. -/
theorem exists_hasDerivAt_heightStretch_zero : ∃ d : ℝ, 0 < d ∧ HasDerivAt heightStretch d 0 := by
  have hlin : HasDerivAt (fun z : ℝ => z * Real.sinh 2 / 3) (Real.sinh 2 / 3) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Real.sinh 2)).div_const 3
  have h := ((Real.hasDerivAt_arsinh (0 * Real.sinh 2 / 3)).comp 0 hlin).const_mul (3 / 2)
  refine ⟨_, ?_, h⟩
  have := sinh_two_pos
  positivity

/-- The inverse of the flattening diffeomorphism has positive Jacobian determinant. -/
theorem pos_det3_fderiv_chartCoords (p : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ chartCoords p (1, 0, 0)) (fderiv ℝ chartCoords p (0, 1, 0))
      (fderiv ℝ chartCoords p (0, 0, 1)) := by
  refine det3_fderiv_pos_of_leftInverse (p₀ := 0)
    (contDiff_chartCoords.of_le (by norm_cast))
    (contDiff_flattenCoords.differentiable (by simp)) flattenCoords_chartCoords ?_ p
  obtain ⟨d, hd, hstretch⟩ := exists_hasDerivAt_heightStretch_zero
  -- near the origin the map only stretches the heights
  have hev : chartCoords =ᶠ[nhds 0] fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, heightStretch p.2.2) := by
    have hopen : IsOpen {p : ℝ × ℝ × ℝ | p.1 * p.1 < 4 ∧ p.2.1 * p.2.1 < 4} := by
      exact IsOpen.inter
        (isOpen_lt (f := fun p : ℝ × ℝ × ℝ => p.1 * p.1) (by fun_prop) continuous_const)
        (isOpen_lt (f := fun p : ℝ × ℝ × ℝ => p.2.1 * p.2.1) (by fun_prop) continuous_const)
    refine Filter.eventually_of_mem (hopen.mem_nhds (by simp)) fun p hp => ?_
    unfold chartCoords
    rw [twistY_of_sq_le (p := (p.1, p.2.1, heightStretch p.2.2)) hp.2.le,
      twistX_of_sq_le (p := (p.1, p.2.1, heightStretch p.2.2)) hp.1.le]
  have h3 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
      (0 : ℝ × ℝ × ℝ) := (hasFDerivAt_snd (p := (0 : ℝ × ℝ × ℝ))).snd
  have h4 : HasFDerivAt (heightStretch ∘ fun p : ℝ × ℝ × ℝ => p.2.2)
      (d • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
      (0 : ℝ × ℝ × ℝ) :=
    HasDerivAt.comp_hasFDerivAt (h₂ := heightStretch) (0 : ℝ × ℝ × ℝ) hstretch h3
  have hder : HasFDerivAt (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, heightStretch p.2.2))
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
          (d • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))))
      (0 : ℝ × ℝ × ℝ) :=
    hasFDerivAt_fst.prodMk ((hasFDerivAt_snd (p := (0 : ℝ × ℝ × ℝ))).fst.prodMk h4)
  rw [hev.fderiv_eq, hder.fderiv]
  simp [det3, hd]

/-! ### The diffeomorphism of Euclidean 3-space -/

/-- The flattening diffeomorphism of Euclidean 3-space: near the first two coordinate axes,
where the coordinate along the axis is at least `2` in absolute value, it turns about the axis,
from the third coordinate direction towards the other of the two, by an angle growing to a
quarter turn; and it compresses the heights by `Skein.heightSquash`.  It lays the ends of vertical
ribbons along the two axes flat in the plane `z = 0`. -/
def ribbonFlatten (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ofCoords3 (flattenCoords (coords3 p))

/-- The inverse of the flattening diffeomorphism of Euclidean 3-space.  A chart of a manifold
composed with it shows vertical ribbons along the axes as bands with flat ends. -/
def ribbonChart (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ofCoords3 (chartCoords (coords3 p))

/-- The flattening diffeomorphism is smooth. -/
theorem contDiff_ribbonFlatten : ContDiff ℝ ∞ ribbonFlatten :=
  ofCoords3.contDiff.comp (contDiff_flattenCoords.comp coords3.contDiff)

/-- The inverse of the flattening diffeomorphism is smooth. -/
theorem contDiff_ribbonChart : ContDiff ℝ ∞ ribbonChart :=
  ofCoords3.contDiff.comp (contDiff_chartCoords.comp coords3.contDiff)

/-- The flattening diffeomorphism undoes its inverse. -/
@[simp]
theorem ribbonFlatten_ribbonChart (p : EuclideanSpace ℝ (Fin 3)) :
    ribbonFlatten (ribbonChart p) = p := by
  simp [ribbonFlatten, ribbonChart, flattenCoords_chartCoords]

/-- The inverse of the flattening diffeomorphism undoes it. -/
@[simp]
theorem ribbonChart_ribbonFlatten (p : EuclideanSpace ℝ (Fin 3)) :
    ribbonChart (ribbonFlatten p) = p := by
  simp [ribbonFlatten, ribbonChart, chartCoords_flattenCoords]

/-- The flattening diffeomorphism preserves the standard ball. -/
theorem ribbonFlatten_mem_standardBall {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall) :
    ribbonFlatten p ∈ standardBall :=
  ofCoords3_mem_standardBall.2 (flattenCoords_mem_cube (coords3_mem_cube.2 hp))

/-- The inverse of the flattening diffeomorphism preserves the standard ball. -/
theorem ribbonChart_mem_standardBall {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall) :
    ribbonChart p ∈ standardBall :=
  ofCoords3_mem_standardBall.2 (chartCoords_mem_cube (coords3_mem_cube.2 hp))

/-- The inverse of the flattening diffeomorphism maps the standard ball onto itself. -/
theorem image_ribbonChart_standardBall : ribbonChart '' standardBall = standardBall := by
  apply subset_antisymm
  · rintro _ ⟨p, hp, rfl⟩
    exact ribbonChart_mem_standardBall hp
  · intro p hp
    exact ⟨ribbonFlatten p, ribbonFlatten_mem_standardBall hp, ribbonChart_ribbonFlatten p⟩

section Chart

variable {M : Type*} (φ : EuclideanSpace ℝ (Fin 3) → M)

/-- The image of the standard ball under a chart composed with the inverse of the flattening
diffeomorphism is its image under the chart. -/
theorem image_comp_ribbonChart_standardBall :
    (φ ∘ ribbonChart) '' standardBall = φ '' standardBall := by
  rw [image_comp, image_ribbonChart_standardBall]

/-- The image of a flattened set under a chart composed with the inverse of the flattening
diffeomorphism is the image of the set under the chart. -/
theorem image_comp_ribbonChart (T : Set (EuclideanSpace ℝ (Fin 3))) :
    (φ ∘ ribbonChart) '' (ribbonFlatten '' T) = φ '' T := by
  rw [image_image]
  exact image_congr fun p _ => by simp

variable {φ}

/-- A chart which is injective on the standard ball stays so when composed with the inverse of
the flattening diffeomorphism. -/
theorem injOn_comp_ribbonChart (hinj : InjOn φ standardBall) :
    InjOn (φ ∘ ribbonChart) standardBall := fun p hp q hq hpq => by
  have h := hinj (ribbonChart_mem_standardBall hp) (ribbonChart_mem_standardBall hq) hpq
  have h' := congrArg ribbonFlatten h
  simpa using h'

end Chart

/-- Away from the arms the flattening diffeomorphism only compresses the heights. -/
theorem ribbonFlatten_of_sq_le {p : EuclideanSpace ℝ (Fin 3)} (hx : p 0 * p 0 ≤ 4)
    (hy : p 1 * p 1 ≤ 4) : ribbonFlatten p = !₂[p 0, p 1, heightSquash (p 2)] := by
  rw [ribbonFlatten, flattenCoords_of_sq_le (by rw [coords3_apply]; exact hx)
    (by rw [coords3_apply]; exact hy), ofCoords3_apply, coords3_apply]

/-- The flattening diffeomorphism on a thin vertical ribbon along the first axis: the point at
the height `z` over the point `x` of the axis is turned about the axis, towards the second
coordinate direction, by the angle with sine `twistSin x` and cosine `twistCos x`. -/
theorem ribbonFlatten_fst_axis {x z : ℝ} (hz : z * z ≤ 1 / 8) :
    ribbonFlatten !₂[x, 0, z] = !₂[x, z * twistSin x, heightSquash (z * twistCos x)] := by
  have e : coords3 !₂[x, 0, z] = (x, 0, z) := by
    rw [coords3_apply]
    rfl
  rw [ribbonFlatten, e, flattenCoords_fst_axis hz, ofCoords3_apply]

/-- The flattening diffeomorphism on a thin vertical ribbon along the second axis: the point at
the height `z` over the point `y` of the axis is turned about the axis, towards the first
coordinate direction, by the angle with sine `twistSin y` and cosine `twistCos y`. -/
theorem ribbonFlatten_snd_axis {y z : ℝ} (hz : z * z ≤ 1 / 8) :
    ribbonFlatten !₂[0, y, z] = !₂[z * twistSin y, y, heightSquash (z * twistCos y)] := by
  have e : coords3 !₂[0, y, z] = (0, y, z) := by
    rw [coords3_apply]
    rfl
  rw [ribbonFlatten, e, flattenCoords_snd_axis hz, ofCoords3_apply]

/-- The flattening diffeomorphism maps the points off the vertical faces of the standard ball to
such points. -/
theorem ribbonFlatten_lt {p : EuclideanSpace ℝ (Fin 3)} (hp : max |p 0| |p 1| < 3) :
    max |ribbonFlatten p 0| |ribbonFlatten p 1| < 3 := by
  have h := flattenCoords_lt (p := coords3 p) (by rw [coords3_apply]; exact hp)
  rw [ribbonFlatten, ofCoords3_apply]
  exact h

/-- A chart composed with the inverse of the flattening diffeomorphism, in coordinates. -/
theorem cubeMap_comp_ribbonChart (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    cubeMap (φ ∘ ribbonChart) = cubeMap φ ∘ chartCoords := by
  funext q
  simp [cubeMap, ribbonChart]

/-- **Composing a chart with the inverse of the flattening diffeomorphism keeps the sign of its
Jacobian determinant.** -/
theorem pos_det3_comp_ribbonChart {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφ : ContDiff ℝ ∞ φ) {ε : ℝ}
    (hε : ∀ p, 0 < ε * det3 (fderiv ℝ (cubeMap φ) p (1, 0, 0)) (fderiv ℝ (cubeMap φ) p (0, 1, 0))
      (fderiv ℝ (cubeMap φ) p (0, 0, 1))) (p : ℝ × ℝ × ℝ) :
    0 < ε * det3 (fderiv ℝ (cubeMap (φ ∘ ribbonChart)) p (1, 0, 0))
      (fderiv ℝ (cubeMap (φ ∘ ribbonChart)) p (0, 1, 0))
      (fderiv ℝ (cubeMap (φ ∘ ribbonChart)) p (0, 0, 1)) := by
  have hΦ : DifferentiableAt ℝ (cubeMap φ) (chartCoords p) :=
    ((contDiff_cubeMap hφ).differentiable (by simp)).differentiableAt
  have hΞ : DifferentiableAt ℝ chartCoords p :=
    (contDiff_chartCoords.differentiable (by simp)).differentiableAt
  rw [cubeMap_comp_ribbonChart, fderiv_comp p hΦ hΞ]
  simp only [ContinuousLinearMap.comp_apply]
  rw [det3_map, ← mul_assoc]
  exact mul_pos (hε (chartCoords p)) (pos_det3_fderiv_chartCoords p)

end Skein
