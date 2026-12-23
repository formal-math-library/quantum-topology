import Canon.Lemmas.SurfaceSubgroups.NearlyFuchsian.Norm
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.LinearCombination

/-!
# The moves of the plane model

The real matrices that move a frame of the hyperbolic plane: along its line, along the normal, and
the half turn. With the seam of the equilateral right-angled hexagon of half lengths `R` they
generate the orbifold group of the model of glued pants.

## Main results

* `SurfaceSubgroups.cosh_dist_axisPoint_cross`: the distance between points of two lines joined by
  a seam.
* `SurfaceSubgroups.sinh_mul_cosh_le`: a short crossing is at a position where the seam looks
  short.
* `SurfaceSubgroups.hexagon_cube`: three seams and three half cuffs close up.
-/

open scoped MatrixGroups
open Matrix Real UpperHalfPlane

noncomputable section

namespace SurfaceSubgroups

open NearlyFuchsian (realTranslation realTranslation_add realTranslation_zero realTranslation_neg)

/-- The translation by `s` along the unit semicircle. -/
def normalMove (s : ℝ) : SL(2, ℝ) :=
  ⟨!![cosh (s / 2), sinh (s / 2); sinh (s / 2), cosh (s / 2)], by
    rw [det_fin_two_of]
    linear_combination cosh_sq_sub_sinh_sq (s / 2)⟩

/-- The half turn about `i`. -/
def turn : SL(2, ℝ) :=
  ⟨!![0, 1; -1, 0], by simp [det_fin_two_of]⟩

@[simp] theorem coe_realTranslation (u : ℝ) :
    (realTranslation u : Matrix (Fin 2) (Fin 2) ℝ) =
      !![exp (u / 2), 0; 0, exp (-(u / 2))] := rfl

@[simp] theorem coe_normalMove (s : ℝ) :
    (normalMove s : Matrix (Fin 2) (Fin 2) ℝ) =
      !![cosh (s / 2), sinh (s / 2); sinh (s / 2), cosh (s / 2)] := rfl

@[simp] theorem coe_turn : (turn : Matrix (Fin 2) (Fin 2) ℝ) = !![0, 1; -1, 0] := rfl

/-- The half turn reverses the axis. -/
theorem turn_mul_realTranslation (u : ℝ) :
    turn * realTranslation u = realTranslation (-u) * turn :=
  Subtype.ext (by simp [neg_div])

/-- The half turn squares to the central element. -/
theorem turn_mul_turn : turn * turn = -1 :=
  Subtype.ext (by simp [one_fin_two])

/-- The half length of the seam of the equilateral hexagon: `sinh t sinh (R / 2) = 1 / 2`. -/
def halfSeam (R : ℝ) : ℝ :=
  arsinh (1 / (2 * sinh (R / 2)))

/-- The defining equation of the seam. -/
theorem sinh_halfSeam (R : ℝ) : sinh (halfSeam R) = 1 / (2 * sinh (R / 2)) := by
  rw [halfSeam, sinh_arsinh]

/-- The move across a seam. -/
def seamMove (R : ℝ) : SL(2, ℝ) :=
  normalMove (2 * halfSeam R) * turn

/-- The entries of the move across a seam. -/
theorem coe_seamMove (R : ℝ) : (seamMove R : Matrix (Fin 2) (Fin 2) ℝ) =
    !![-sinh (halfSeam R), cosh (halfSeam R); -cosh (halfSeam R), sinh (halfSeam R)] := by
  simp [seamMove, mul_div_cancel_left₀]

/-- Crossing a seam twice is the central element. -/
theorem seamMove_mul_seamMove (R : ℝ) : seamMove R * seamMove R = -1 := by
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul, coe_seamMove]
  have h := cosh_sq_sub_sinh_sq (halfSeam R)
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination -h
  · ring
  · ring
  · linear_combination -h

/-- The move across the cuff: a shear by one and a reversal. -/
def gluingMove : SL(2, ℝ) :=
  realTranslation 1 * turn

/-- Crossing a cuff twice is the central element. -/
theorem gluingMove_mul_gluingMove : gluingMove * gluingMove = -1 := by
  rw [gluingMove, show realTranslation 1 * turn * (realTranslation 1 * turn) =
    realTranslation 1 * (turn * realTranslation 1) * turn by group, turn_mul_realTranslation,
    ← mul_assoc,
    ← realTranslation_add, add_neg_cancel, realTranslation_zero, one_mul, turn_mul_turn]

/-- Crossing a cuff reverses it. -/
theorem gluingMove_mul_realTranslation (u : ℝ) :
    gluingMove * realTranslation u = realTranslation (-u) * gluingMove := by
  rw [gluingMove, mul_assoc, turn_mul_realTranslation, ← mul_assoc, ← mul_assoc,
    ← realTranslation_add,
    ← realTranslation_add, add_comm]

/-- Three seams and three half cuffs close up. -/
theorem hexagon_cube {R : ℝ} (hR : R ≠ 0) : (seamMove R * realTranslation R) ^ 3 = 1 := by
  have hs : sinh (halfSeam R) * sinh (R / 2) = 1 / 2 := by
    rw [sinh_halfSeam]
    have : sinh (R / 2) ≠ 0 := fun h => hR (by linarith [sinh_eq_zero.1 h])
    field_simp
  have hc := cosh_sq_sub_sinh_sq (halfSeam R)
  have he : exp (R / 2) * exp (-(R / 2)) = 1 := by rw [← exp_add]; simp
  rw [sinh_eq (R / 2)] at hs
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_pow, SpecialLinearGroup.coe_mul, coe_seamMove, coe_realTranslation,
    pow_three]
  set a := exp (R / 2)
  set b := exp (-(R / 2))
  set s := sinh (halfSeam R)
  set c := cosh (halfSeam R)
  have ht : -s * a + s * b = -1 := by linear_combination -2 * hs
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> grobner

/-- The point at position `u` on the axis. -/
def axisPoint (u : ℝ) : ℍ :=
  ⟨⟨0, exp u⟩, exp_pos u⟩

@[simp] theorem axisPoint_re (u : ℝ) : (axisPoint u).re = 0 := rfl

@[simp] theorem axisPoint_im (u : ℝ) : (axisPoint u).im = exp u := rfl

/-- A point with real part zero lies on the axis. -/
theorem eq_axisPoint {z : ℍ} (hz : z.re = 0) : z = axisPoint (log z.im) :=
  UpperHalfPlane.ext_re_im (by simp [hz]) (by simp [exp_log z.im_pos])

/-- The translations move the points of the axis along it. -/
theorem realTranslation_smul_axisPoint (u v : ℝ) :
    realTranslation u • axisPoint v = axisPoint (u + v) := by
  have h : exp (u / 2) / exp (-(u / 2)) = exp u := by
    rw [← exp_sub]; congr 1; ring
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  apply Complex.ext <;>
    simp [-Complex.ofReal_exp, axisPoint, Complex.div_re, Complex.div_im, Complex.normSq]
  rw [exp_add, ← h]
  field_simp

/-- The half turn reflects the axis in `i`. -/
theorem turn_smul_axisPoint (u : ℝ) : turn • axisPoint u = axisPoint (-u) := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  apply Complex.ext <;>
    simp [axisPoint, Complex.normSq, exp_neg, neg_div]

/-- The distance between points of two lines joined by a normal segment of length `2 t`. -/
theorem cosh_dist_axisPoint_normalMove (t u v : ℝ) :
    cosh (dist (axisPoint u) (normalMove (2 * t) • axisPoint v)) =
      cosh t ^ 2 * cosh (u - v) + sinh t ^ 2 * cosh (u + v) := by
  have hden : 0 < sinh t ^ 2 * exp v ^ 2 + cosh t ^ 2 := by positivity
  have hw : ((normalMove (2 * t) • axisPoint v : ℍ) : ℂ) =
      (cosh t * ⟨0, exp v⟩ + sinh t) / (sinh t * ⟨0, exp v⟩ + cosh t) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [axisPoint]
  have hre : (normalMove (2 * t) • axisPoint v).re =
      cosh t * sinh t * (exp v ^ 2 + 1) / (sinh t ^ 2 * exp v ^ 2 + cosh t ^ 2) := by
    rw [← UpperHalfPlane.coe_re, hw]
    simp [-Complex.ofReal_cosh, -Complex.ofReal_sinh, Complex.div_re, Complex.normSq]
    field_simp
    ring
  have him : (normalMove (2 * t) • axisPoint v).im =
      exp v / (sinh t ^ 2 * exp v ^ 2 + cosh t ^ 2) := by
    rw [← UpperHalfPlane.coe_im, hw]
    have hc := cosh_sq_sub_sinh_sq t
    simp [-Complex.ofReal_cosh, -Complex.ofReal_sinh, Complex.div_im, Complex.normSq]
    field_simp
    rw [hc]; ring
  have hu := exp_pos u
  have hv := exp_pos v
  rw [UpperHalfPlane.cosh_dist', hre, him, axisPoint_re, axisPoint_im, cosh_eq (u - v),
    cosh_eq (u + v), exp_add, exp_sub, exp_neg, exp_neg, exp_add, exp_sub]
  have hc := cosh_sq_sub_sinh_sq t
  field_simp
  grobner

/-- The distance from a point of the axis to a point of the line across the seam. -/
theorem cosh_dist_axisPoint_cross (R u v : ℝ) :
    cosh (dist (axisPoint u) (seamMove R • axisPoint v)) =
      cosh (u + v) + 2 * sinh (halfSeam R) ^ 2 * cosh u * cosh v := by
  rw [seamMove, mul_smul, turn_smul_axisPoint, cosh_dist_axisPoint_normalMove, sub_neg_eq_add,
    ← sub_eq_add_neg, cosh_sub, cosh_add]
  linear_combination (cosh u * cosh v + sinh u * sinh v) * cosh_sq_sub_sinh_sq (halfSeam R)

/-- A crossing moves the position by at most its length. -/
theorem abs_add_le_dist_cross (R u v : ℝ) :
    |u + v| ≤ dist (axisPoint u) (seamMove R • axisPoint v) := by
  rw [← abs_of_nonneg (dist_nonneg : 0 ≤ dist (axisPoint u) (seamMove R • axisPoint v)),
    ← cosh_le_cosh, cosh_dist_axisPoint_cross]
  have := cosh_pos u
  have := cosh_pos v
  nlinarith [mul_nonneg (sq_nonneg (sinh (halfSeam R)))
    (mul_nonneg (cosh_pos u).le (cosh_pos v).le)]

/-- The hyperbolic cosine grows at most exponentially. -/
theorem cosh_le_exp_abs_mul_cosh (u v : ℝ) : cosh u ≤ exp |u - v| * cosh v := by
  rw [cosh_eq, cosh_eq]
  have h1 : exp u ≤ exp |u - v| * exp v := by
    rw [← exp_add]; exact exp_le_exp.2 (by linarith [le_abs_self (u - v)])
  have h2 : exp (-u) ≤ exp |u - v| * exp (-v) := by
    rw [← exp_add]; exact exp_le_exp.2 (by linarith [neg_abs_le (u - v)])
  linarith

/-- The hyperbolic sine is at most `d exp d`. -/
theorem sinh_le_mul_exp (d : ℝ) : sinh d ≤ d * exp d := by
  have := mul_le_mul_of_nonneg_left (add_one_le_exp (-(2 * d))) (exp_pos d).le
  rw [sinh_eq, show exp (-d) = exp d * exp (-(2 * d)) by rw [← exp_add]; ring_nf]
  linarith

/-- The hyperbolic cosine exceeds one by at most `d² exp d` at `d ≥ 0`. -/
theorem cosh_sub_one_le {d : ℝ} (hd : 0 ≤ d) : cosh d - 1 ≤ d ^ 2 * exp d := by
  have h1 : cosh d - 1 = 2 * sinh (d / 2) ^ 2 := by
    have := cosh_two_mul (d / 2)
    have := cosh_sq_sub_sinh_sq (d / 2)
    rw [mul_div_cancel₀ d two_ne_zero] at *
    linarith
  have h2 := pow_le_pow_left₀ (sinh_nonneg_iff.2 (by linarith : 0 ≤ d / 2))
    (sinh_le_mul_exp (d / 2)) 2
  have h3 : exp d = exp (d / 2) ^ 2 := by rw [sq, ← exp_add]; ring_nf
  rw [h1, h3]
  nlinarith [sq_nonneg (d * exp (d / 2))]

/-- A short crossing is at a position where the seam looks short. -/
theorem sinh_mul_cosh_le (R u v : ℝ) :
    sinh (halfSeam R) * cosh u ≤ dist (axisPoint u) (seamMove R • axisPoint v) *
      exp (dist (axisPoint u) (seamMove R • axisPoint v)) := by
  set d := dist (axisPoint u) (seamMove R • axisPoint v) with hd
  have hd0 : 0 ≤ d := dist_nonneg
  have h1 := cosh_dist_axisPoint_cross R u v
  rw [← hd] at h1
  have h2 : cosh u ≤ exp d * cosh v := by
    rw [← cosh_neg v]
    refine (cosh_le_exp_abs_mul_cosh u (-v)).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (cosh_pos _).le)
    rw [sub_neg_eq_add]; exact abs_add_le_dist_cross R u v
  have h3 := cosh_sub_one_le hd0
  have h4 : (sinh (halfSeam R) * cosh u) ^ 2 ≤ (d * exp d) ^ 2 := by
    have := one_le_cosh (u + v)
    have hs : 2 * sinh (halfSeam R) ^ 2 * cosh u * cosh v ≤ d ^ 2 * exp d := by linarith
    have he := exp_pos d
    nlinarith [mul_le_mul_of_nonneg_left h2
      (mul_nonneg (sq_nonneg (sinh (halfSeam R))) (cosh_pos u).le), mul_nonneg
      (mul_nonneg (sq_nonneg d) he.le) he.le]
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq h4 (mul_nonneg hd0 (exp_pos d).le))

/-- The distance along the axis is the difference of the positions. -/
theorem dist_axisPoint (u v : ℝ) : dist (axisPoint u) (axisPoint v) = |u - v| := by
  rw [UpperHalfPlane.dist_of_re_eq (by simp), axisPoint_im, axisPoint_im, Real.log_exp,
    Real.log_exp, Real.dist_eq]

/-- The size of a matrix of the plane is the distance by which it moves the base point. -/
theorem size_sq_eq_cosh_dist (g : SL(2, ℝ)) :
    NearlyFuchsian.size g ^ 2 = 2 * Real.cosh (dist (axisPoint 0) (g • axisPoint 0)) := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by rw [← det_fin_two]; exact g.2
  have hn : g 1 0 ^ 2 + g 1 1 ^ 2 ≠ 0 := by
    intro h
    have h1 : g 1 0 = 0 := by nlinarith [sq_nonneg (g 1 1)]
    have h2 : g 1 1 = 0 := by nlinarith [sq_nonneg (g 1 0)]
    simp [h1, h2] at hdet
  have hn' : g 1 1 ^ 2 + g 1 0 ^ 2 ≠ 0 := by rwa [add_comm]
  have hw : ((g • axisPoint 0 : UpperHalfPlane) : ℂ) =
      (g 0 0 * Complex.I + g 0 1) / (g 1 0 * Complex.I + g 1 1) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [axisPoint, Complex.I]
  have hre : (g • axisPoint 0).re =
      (g 0 0 * g 1 0 + g 0 1 * g 1 1) / (g 1 0 ^ 2 + g 1 1 ^ 2) := by
    rw [← UpperHalfPlane.coe_re, hw]
    simp [Complex.div_re, Complex.normSq, ← sq]
    field_simp
    ring
  have him : (g • axisPoint 0).im = 1 / (g 1 0 ^ 2 + g 1 1 ^ 2) := by
    rw [← UpperHalfPlane.coe_im, hw]
    simp [Complex.div_im, Complex.normSq, ← sq]
    field_simp
    linear_combination (g 1 0 ^ 2 + g 1 1 ^ 2) * hdet
  rw [NearlyFuchsian.size_sq, UpperHalfPlane.cosh_dist', hre, him, axisPoint_re, axisPoint_im,
    Real.exp_zero]
  simp only [Real.norm_eq_abs, sq_abs]
  field_simp
  linear_combination (g 0 0 * g 1 1 - g 0 1 * g 1 0 + 1) * hdet

end SurfaceSubgroups
