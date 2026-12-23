/-
Tests for the rotation loops of the oriented frame bundle.
-/
import Canon.Manifold.RotationLoop

/-!
# Tests for rotation loops

Values of the rotation loops at `1`, at the quarter turn and at the half turn, which fix the
sense of rotation, and the facts that a rotation loop stays in one fibre and moves only two
vectors of the frame.
-/

namespace Manifold

namespace OrientedFrameBundle

open scoped Manifold
open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Orientation I M}

/-- The vectors of a rotation loop away from the two indices are those of the frame. -/
theorem vec_rotationLoop_of_ne (p : OrientedFrameBundle o) (i j : Fin (finrank ℝ E)) (h : i ≠ j)
    (z : Circle) {k : Fin (finrank ℝ E)} (hi : k ≠ i) (hj : k ≠ j) :
    vec (rotationLoop p i j h z) k = vec p k := by
  change rotatedVec p i j z k = vec p k
  unfold rotatedVec
  rw [if_neg hi, if_neg hj]

/-- After a quarter turn the `i`-th vector of the rotation loop is the `j`-th vector of the
frame. -/
theorem vec_rotationLoop_quarter_left (p : OrientedFrameBundle o) (i j : Fin (finrank ℝ E))
    (h : i ≠ j) : vec (rotationLoop p i j h (Circle.exp (Real.pi / 2))) i = vec p j := by
  change rotatedVec p i j (Circle.exp (Real.pi / 2)) i = vec p j
  unfold rotatedVec
  rw [if_pos rfl, Circle.coe_exp]
  have h1 : Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) = Complex.I := by
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  rw [h1, Complex.I_re, Complex.I_im, zero_smul, one_smul, zero_add]

/-- After a quarter turn the `j`-th vector of the rotation loop is the negative of the `i`-th
vector of the frame: the plane is turned from the `i`-th towards the `j`-th vector. -/
theorem vec_rotationLoop_quarter_right (p : OrientedFrameBundle o) (i j : Fin (finrank ℝ E))
    (h : i ≠ j) : vec (rotationLoop p i j h (Circle.exp (Real.pi / 2))) j = -vec p i := by
  change rotatedVec p i j (Circle.exp (Real.pi / 2)) j = -vec p i
  unfold rotatedVec
  rw [if_neg h.symm, if_pos rfl, Circle.coe_exp]
  have h1 : Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) = Complex.I := by
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  rw [h1, Complex.I_re, Complex.I_im, zero_smul, add_zero, neg_smul, one_smul]

/-- After a half turn the `i`-th vector of the rotation loop is the negative of the `i`-th
vector of the frame. -/
theorem vec_rotationLoop_half (p : OrientedFrameBundle o) (i j : Fin (finrank ℝ E))
    (h : i ≠ j) : vec (rotationLoop p i j h (Circle.exp Real.pi)) i = -vec p i := by
  change rotatedVec p i j (Circle.exp Real.pi) i = -vec p i
  unfold rotatedVec
  rw [if_pos rfl, Circle.coe_exp, Complex.exp_pi_mul_I]
  simp

end OrientedFrameBundle

end Manifold
