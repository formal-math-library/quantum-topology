/-
Rotations of discs of the plane through isotopies, and the half twist exchanging two discs.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The half twist of the plane

An isotopy of the plane which rotates a disc about its centre and fixes the complement of a
larger disc, and, from three of them, an isotopy which exchanges two discs by a half turn about
the origin while each disc is only translated.

* `Surface.PlanarHalfTwist.rotation c a b`: the map `(s, z) ↦ c + e^{iπ s χ} (z - c)`, where
  `χ` is `1` where `‖z - c‖ ^ 2 ≤ a` and `0` where `b ≤ ‖z - c‖ ^ 2`.
* `Surface.PlanarHalfTwist.isotopy ε`: at time `s` the disc of radius `3 / 8` about the origin
  is turned by the angle `πεs`, and the discs of radius `1 / 8` about `-1 / 4` and `1 / 4` are
  turned back by the same angle about their centres.
* `Surface.PlanarHalfTwist.isotopy_left`, `isotopy_right`: the two discs are translated, their
  centres being `-e^{iπεs} / 4` and `e^{iπεs} / 4` at time `s`.
* `Surface.PlanarHalfTwist.isotopy_of_le`: the points of norm at least `1 / 2` are fixed.
-/

open scoped ContDiff

noncomputable section

namespace Surface.PlanarHalfTwist

/-- A smooth function which is `1` up to `a` and `0` from `b` on. -/
def cutoff (a b t : ℝ) : ℝ := Real.smoothTransition ((b - t) / (b - a))

/-- The cutoff is `1` up to `a`. -/
theorem cutoff_of_le {a b t : ℝ} (hab : a < b) (h : t ≤ a) : cutoff a b t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hab)).2 (by linarith))

/-- The cutoff vanishes from `b` on. -/
theorem cutoff_of_ge {a b t : ℝ} (hab : a < b) (h : b ≤ t) : cutoff a b t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.2 hab).le)

/-- The cutoff is a smooth function. -/
theorem contDiff_cutoff (a b : ℝ) : ContDiff ℝ ∞ (cutoff a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

/-- The isotopy of the plane which turns the disc of square radius `a` about `c` by the angle
`πs` at time `s` and fixes the points outside the disc of square radius `b`. -/
def rotation (c : ℂ) (a b : ℝ) (p : ℝ × ℂ) : ℂ :=
  c + Complex.exp ((Real.pi * p.1 * cutoff a b (‖p.2 - c‖ ^ 2) : ℝ) * Complex.I) * (p.2 - c)

/-- The rotation isotopy is smooth in the time and the point together. -/
theorem contDiff_rotation (c : ℂ) (a b : ℝ) : ContDiff ℝ ∞ (rotation c a b) := by
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2 - c := contDiff_snd.sub contDiff_const
  have hn : ContDiff ℝ ∞ fun p : ℝ × ℂ => ‖p.2 - c‖ ^ 2 := (contDiff_norm_sq ℝ).comp h2
  have ha : ContDiff ℝ ∞ fun p : ℝ × ℂ => Real.pi * p.1 * cutoff a b (‖p.2 - c‖ ^ 2) :=
    (contDiff_const.mul contDiff_fst).mul ((contDiff_cutoff a b).comp hn)
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℂ =>
      ((Real.pi * p.1 * cutoff a b (‖p.2 - c‖ ^ 2) : ℝ) : ℂ) * Complex.I :=
    (Complex.ofRealCLM.contDiff.comp ha).mul contDiff_const
  exact contDiff_const.add ((Complex.contDiff_exp.comp hc).mul h2)

/-- The rotation isotopy preserves the distance to the centre. -/
theorem norm_rotation_sub (c : ℂ) (a b s : ℝ) (z : ℂ) :
    ‖rotation c a b (s, z) - c‖ = ‖z - c‖ := by
  rw [rotation, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The rotation isotopy at time `-s` undoes the one at time `s`. -/
theorem rotation_neg_rotation (c : ℂ) (a b s : ℝ) (z : ℂ) :
    rotation c a b (-s, rotation c a b (s, z)) = z := by
  have h := norm_rotation_sub c a b s z
  rw [rotation]
  simp only [h]
  rw [rotation, add_sub_cancel_left, ← mul_assoc, ← Complex.exp_add]
  have : ((Real.pi * -s * cutoff a b (‖z - c‖ ^ 2) : ℝ) : ℂ) * Complex.I +
      ((Real.pi * s * cutoff a b (‖z - c‖ ^ 2) : ℝ) : ℂ) * Complex.I = 0 := by
    push_cast; ring
  rw [this, Complex.exp_zero, one_mul, add_sub_cancel]

/-- The rotation isotopy at time `s` undoes the one at time `-s`. -/
theorem rotation_rotation_neg (c : ℂ) (a b s : ℝ) (z : ℂ) :
    rotation c a b (s, rotation c a b (-s, z)) = z := by
  simpa using rotation_neg_rotation c a b (-s) z

/-- The rotation isotopy starts at the identity. -/
theorem rotation_zero (c : ℂ) (a b : ℝ) (z : ℂ) : rotation c a b (0, z) = z := by
  simp [rotation]

/-- On the disc of square radius `a` the rotation isotopy is the rotation by the angle `πs`. -/
theorem rotation_of_le {c : ℂ} {a b : ℝ} (hab : a < b) (s : ℝ) {z : ℂ} (h : ‖z - c‖ ^ 2 ≤ a) :
    rotation c a b (s, z) = c + Complex.exp ((Real.pi * s : ℝ) * Complex.I) * (z - c) := by
  rw [rotation, cutoff_of_le hab h, mul_one]

/-- Outside the disc of square radius `b` the rotation isotopy fixes every point. -/
theorem rotation_of_ge {c : ℂ} {a b : ℝ} (hab : a < b) (s : ℝ) {z : ℂ} (h : b ≤ ‖z - c‖ ^ 2) :
    rotation c a b (s, z) = z := by
  rw [rotation, cutoff_of_ge hab h, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    one_mul, add_sub_cancel]

/-- The isotopy of the half twist of sense `ε`: the disc of radius `3 / 8` about the origin is
turned by the angle `πεs`, after the discs of radius `1 / 8` about `-1 / 4` and `1 / 4` have
been turned by the opposite angle about their centres. -/
def isotopy (ε : ℝ) (p : ℝ × ℂ) : ℂ :=
  rotation 0 (9 / 64) (1 / 4) (ε * p.1, rotation (1 / 4) (1 / 64) (9 / 256)
    (-(ε * p.1), rotation (-1 / 4) (1 / 64) (9 / 256) (-(ε * p.1), p.2)))

/-- The inverse of the isotopy of the half twist, time by time. -/
def inverse (ε : ℝ) (p : ℝ × ℂ) : ℂ :=
  rotation (-1 / 4) (1 / 64) (9 / 256) (ε * p.1, rotation (1 / 4) (1 / 64) (9 / 256)
    (ε * p.1, rotation 0 (9 / 64) (1 / 4) (-(ε * p.1), p.2)))

/-- The isotopy of the half twist is smooth in the time and the point together. -/
theorem contDiff_isotopy (ε : ℝ) : ContDiff ℝ ∞ (isotopy ε) := by
  have ht : ContDiff ℝ ∞ fun p : ℝ × ℂ => ε * p.1 := contDiff_const.mul contDiff_fst
  exact (contDiff_rotation _ _ _).comp (ht.prodMk ((contDiff_rotation _ _ _).comp
    (ht.neg.prodMk ((contDiff_rotation _ _ _).comp (ht.neg.prodMk contDiff_snd)))))

/-- The inverse of the isotopy of the half twist is smooth in the time and the point
together. -/
theorem contDiff_inverse (ε : ℝ) : ContDiff ℝ ∞ (inverse ε) := by
  have ht : ContDiff ℝ ∞ fun p : ℝ × ℂ => ε * p.1 := contDiff_const.mul contDiff_fst
  exact (contDiff_rotation _ _ _).comp (ht.prodMk ((contDiff_rotation _ _ _).comp
    (ht.prodMk ((contDiff_rotation _ _ _).comp (ht.neg.prodMk contDiff_snd)))))

/-- The inverse undoes the isotopy of the half twist. -/
theorem inverse_isotopy (ε s : ℝ) (z : ℂ) : inverse ε (s, isotopy ε (s, z)) = z := by
  simp only [inverse, isotopy]
  rw [rotation_neg_rotation, rotation_rotation_neg, rotation_rotation_neg]

/-- The isotopy of the half twist undoes its inverse. -/
theorem isotopy_inverse (ε s : ℝ) (z : ℂ) : isotopy ε (s, inverse ε (s, z)) = z := by
  simp only [inverse, isotopy]
  rw [rotation_neg_rotation, rotation_neg_rotation, rotation_rotation_neg]

/-- The isotopy of the half twist starts at the identity. -/
theorem isotopy_zero (ε : ℝ) (z : ℂ) : isotopy ε (0, z) = z := by
  simp only [isotopy, mul_zero, neg_zero, rotation_zero]

/-- The isotopy of the half twist fixes the points of norm at least `1 / 2`. -/
theorem isotopy_of_le (ε s : ℝ) {z : ℂ} (hz : 1 / 2 ≤ ‖z‖) : isotopy ε (s, z) = z := by
  have h1 : (1 / 4 : ℝ) ≤ ‖z - -1 / 4‖ := by
    have := norm_sub_norm_le z (-1 / 4 : ℂ)
    have h4 : ‖(-1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    rw [h4] at this
    linarith
  have h2 : (1 / 4 : ℝ) ≤ ‖z - 1 / 4‖ := by
    have := norm_sub_norm_le z (1 / 4 : ℂ)
    have h4 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    rw [h4] at this
    linarith
  have e1 : rotation (-1 / 4) (1 / 64) (9 / 256) (-(ε * s), z) = z :=
    rotation_of_ge (by norm_num) _ (by nlinarith)
  have e2 : rotation (1 / 4) (1 / 64) (9 / 256) (-(ε * s), z) = z :=
    rotation_of_ge (by norm_num) _ (by nlinarith)
  have e3 : rotation 0 (9 / 64) (1 / 4) (ε * s, z) = z :=
    rotation_of_ge (by norm_num) _ (by rw [sub_zero]; nlinarith)
  simp only [isotopy]
  rw [e1, e2, e3]

/-- The isotopy of the half twist translates the disc of radius `1 / 8` about `-1 / 4`: at time
`s` its centre is `-e^{iπεs} / 4`. -/
theorem isotopy_left (ε s : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1 / 8) :
    isotopy ε (s, -1 / 4 + z) = -(Complex.exp (ε * Real.pi * s * Complex.I) / 4) + z := by
  have hz0 := norm_nonneg z
  set w : ℂ := Complex.exp ((Real.pi * -(ε * s) : ℝ) * Complex.I) * z with hw
  have hwn : ‖w‖ = ‖z‖ := by rw [hw, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have e1 : rotation (-1 / 4) (1 / 64) (9 / 256) (-(ε * s), -1 / 4 + z) = -1 / 4 + w := by
    rw [rotation_of_le (by norm_num) _ (by rw [add_sub_cancel_left]; nlinarith),
      add_sub_cancel_left]
  have e2 : rotation (1 / 4) (1 / 64) (9 / 256) (-(ε * s), -1 / 4 + w) = -1 / 4 + w := by
    refine rotation_of_ge (by norm_num) _ ?_
    have h3 : (3 / 8 : ℝ) ≤ ‖-1 / 4 + w - 1 / 4‖ := by
      have := norm_sub_norm_le (1 / 2 : ℂ) w
      have h4 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      have h5 : ‖-1 / 4 + w - 1 / 4‖ = ‖(1 / 2 : ℂ) - w‖ := by
        rw [← norm_neg]; congr 1; ring
      rw [h4] at this
      rw [h5]
      linarith
    nlinarith
  have e3 : rotation 0 (9 / 64) (1 / 4) (ε * s, -1 / 4 + w) =
      Complex.exp ((Real.pi * (ε * s) : ℝ) * Complex.I) * (-1 / 4 + w) := by
    have h3 : ‖-1 / 4 + w - 0‖ ≤ 3 / 8 := by
      have := norm_add_le (-1 / 4 : ℂ) w
      have h4 : ‖(-1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
      rw [h4] at this
      rw [sub_zero]
      linarith
    rw [rotation_of_le (by norm_num) _ (by nlinarith [norm_nonneg (-1 / 4 + w - 0)]), zero_add,
      sub_zero]
  have h0 : ((Real.pi * (ε * s) : ℝ) : ℂ) * Complex.I +
      ((Real.pi * -(ε * s) : ℝ) : ℂ) * Complex.I = 0 := by
    push_cast; ring
  have h1 : ((Real.pi * (ε * s) : ℝ) : ℂ) * Complex.I = ε * Real.pi * s * Complex.I := by
    push_cast; ring
  have hA : Complex.exp ((Real.pi * (ε * s) : ℝ) * Complex.I) * w = z := by
    rw [hw, ← mul_assoc, ← Complex.exp_add, h0, Complex.exp_zero, one_mul]
  simp only [isotopy]
  rw [e1, e2, e3, mul_add, hA, h1]
  ring

/-- The isotopy of the half twist translates the disc of radius `1 / 8` about `1 / 4`: at time
`s` its centre is `e^{iπεs} / 4`. -/
theorem isotopy_right (ε s : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1 / 8) :
    isotopy ε (s, 1 / 4 + z) = Complex.exp (ε * Real.pi * s * Complex.I) / 4 + z := by
  have hz0 := norm_nonneg z
  set w : ℂ := Complex.exp ((Real.pi * -(ε * s) : ℝ) * Complex.I) * z with hw
  have hwn : ‖w‖ = ‖z‖ := by rw [hw, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have e1 : rotation (-1 / 4) (1 / 64) (9 / 256) (-(ε * s), 1 / 4 + z) = 1 / 4 + z := by
    refine rotation_of_ge (by norm_num) _ ?_
    have h3 : (3 / 8 : ℝ) ≤ ‖1 / 4 + z - -1 / 4‖ := by
      have := norm_sub_norm_le (1 / 2 : ℂ) (-z)
      have h4 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      have h5 : ‖1 / 4 + z - -1 / 4‖ = ‖(1 / 2 : ℂ) - -z‖ := by
        congr 1; ring
      rw [h4, norm_neg] at this
      rw [h5]
      linarith
    nlinarith
  have e2 : rotation (1 / 4) (1 / 64) (9 / 256) (-(ε * s), 1 / 4 + z) = 1 / 4 + w := by
    rw [rotation_of_le (by norm_num) _ (by rw [add_sub_cancel_left]; nlinarith),
      add_sub_cancel_left]
  have e3 : rotation 0 (9 / 64) (1 / 4) (ε * s, 1 / 4 + w) =
      Complex.exp ((Real.pi * (ε * s) : ℝ) * Complex.I) * (1 / 4 + w) := by
    have h3 : ‖1 / 4 + w - 0‖ ≤ 3 / 8 := by
      have := norm_add_le (1 / 4 : ℂ) w
      have h4 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
      rw [h4] at this
      rw [sub_zero]
      linarith
    rw [rotation_of_le (by norm_num) _ (by nlinarith [norm_nonneg (1 / 4 + w - 0)]), zero_add,
      sub_zero]
  have h0 : ((Real.pi * (ε * s) : ℝ) : ℂ) * Complex.I +
      ((Real.pi * -(ε * s) : ℝ) : ℂ) * Complex.I = 0 := by
    push_cast; ring
  have h1 : ((Real.pi * (ε * s) : ℝ) : ℂ) * Complex.I = ε * Real.pi * s * Complex.I := by
    push_cast; ring
  have hA : Complex.exp ((Real.pi * (ε * s) : ℝ) * Complex.I) * w = z := by
    rw [hw, ← mul_assoc, ← Complex.exp_add, h0, Complex.exp_zero, one_mul]
  simp only [isotopy]
  rw [e1, e2, e3, mul_add, hA, h1]
  ring

end Surface.PlanarHalfTwist
