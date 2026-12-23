import Canon.Lemmas.UnitaryApprox.Base
import Canon.Lemmas.UnitaryApprox.Commutator

/-!
# Frobenius estimates for the steps of the greedy scheme

The greedy scheme approximates a unitary matrix by products of matrices that are small steps in
the directions `UnitaryApprox.frame`, with the rational rotations `UnitaryApprox.rot` as the
exact steps. This file holds the estimates in the Frobenius norm that the scheme needs: the norm
of a direction, the commutator of two steps as a step in the bracket direction
(`norm_commutator_sub_frame_le`), a matrix near a rotation as a step
(`norm_sub_one_sub_frame_le`), the distance of a rotation to the identity
(`norm_rot_sub_one_le`), and the invariance of the distance under multiplication by a unitary
matrix (`norm_unitary_mul_sub`). They are used in `Canon.Lemmas.UnitaryApprox.HalvingMatrix`.
-/

open Matrix

namespace UnitaryApprox

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Frobenius

open scoped Matrix.Norms.Frobenius

/-- The Frobenius norm of a direction of the frame is `√2`. -/
theorem norm_frame (c : FrameIndex ι) : ‖frame c‖ = Real.sqrt 2 := by
  rw [frobenius_norm_eq_sqrt_sum_normSq, sum_normSq_frame]

/-- The Frobenius norm of a direction of the frame is at most `2`. -/
theorem norm_frame_le_two (c : FrameIndex ι) : ‖frame c‖ ≤ 2 := by
  rw [norm_frame]
  have h : Real.sqrt 2 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
  rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at h

/-- The commutator of two unitary matrices that are steps of sizes `u` and `v` in the directions
`c.left` and `c.right`, up to `η u` and `η v`, is a step of size `2 u v` in the direction `c`,
up to `24 (η + u + v) u v`. -/
theorem norm_commutator_sub_frame_le {x y : Matrix ι ι ℂ} (hx : x ∈ Matrix.unitaryGroup ι ℂ)
    (hy : y ∈ Matrix.unitaryGroup ι ℂ) {u v η : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hη : 0 ≤ η)
    (hη1 : η ≤ 1) (c : FrameIndex ι) (hxu : ‖x - 1 - (u : ℂ) • frame c.left‖ ≤ η * u)
    (hyv : ‖y - 1 - (v : ℂ) • frame c.right‖ ≤ η * v) :
    ‖x * y * star x * star y - 1 - ((2 * u * v : ℝ) : ℂ) • frame c‖ ≤
      24 * (η + u + v) * (u * v) := by
  have h := norm_commutator_sub_le hx hy hu hv hη (norm_frame_le_two c.left)
    (norm_frame_le_two c.right) hxu hyv
  have e : ((u * v : ℝ) : ℂ) • (frame c.left * frame c.right - frame c.right * frame c.left) =
      ((2 * u * v : ℝ) : ℂ) • frame c := by
    rw [frame_left_mul_right_sub, smul_smul]
    congr 1
    push_cast
    ring
  rw [e] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg hu hv))
  nlinarith [mul_nonneg hη hη, mul_nonneg hη (add_nonneg hu hv), add_nonneg hu hv]

/-- A matrix near the rotation `rot c t` is a step of size `2 t` in the direction `c`, up to the
distance to the rotation plus `4 t ^ 2`. -/
theorem norm_sub_one_sub_frame_le (c : FrameIndex ι) (t : ℝ) (g : Matrix ι ι ℂ) :
    ‖g - 1 - ((2 * t : ℝ) : ℂ) • frame c‖ ≤ ‖rot c t - g‖ + 4 * t ^ 2 := by
  have e : g - 1 - ((2 * t : ℝ) : ℂ) • frame c =
      (g - rot c t) + (rot c t - 1 - ((2 * t : ℝ) : ℂ) • frame c) := by abel
  have h := sqrt_sum_normSq_rot_sub_le c t
  rw [← frobenius_norm_eq_sqrt_sum_normSq] at h
  rw [e, norm_sub_rev (rot c t) g]
  exact (norm_add_le _ _).trans (add_le_add_right h _)

/-- The rotation `rot c t` with `0 ≤ t ≤ 1 / 25` is within `3 t` of the identity. -/
theorem norm_rot_sub_one_le (c : FrameIndex ι) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1 / 25) :
    ‖rot c t - 1‖ ≤ 3 * t := by
  have e : rot c t - 1 = (rot c t - 1 - ((2 * t : ℝ) : ℂ) • frame c) +
      ((2 * t : ℝ) : ℂ) • frame c := by abel
  have h := sqrt_sum_normSq_rot_sub_le c t
  rw [← frobenius_norm_eq_sqrt_sum_normSq] at h
  have h2 : ‖((2 * t : ℝ) : ℂ) • frame c‖ = 2 * t * Real.sqrt 2 := by
    rw [norm_smul, norm_frame, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * t)]
  have h3 : Real.sqrt 2 ≤ 1.42 := by
    rw [show (1.42 : ℝ) = Real.sqrt (1.42 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [h2]
  nlinarith [mul_nonneg ht ht]

/-- Multiplication on the left by a unitary matrix keeps the Frobenius distance of two unitary
matrices. -/
theorem norm_unitary_mul_sub (a x y : Matrix.unitaryGroup ι ℂ) :
    ‖(a * x).1 - (a * y).1‖ = ‖x.1 - y.1‖ := by
  rw [Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val, ← Matrix.mul_sub,
    frobenius_norm_unitary_mul a.2]

end Frobenius

end UnitaryApprox
