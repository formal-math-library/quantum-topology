import Canon.Lemmas.OblomkovRozansky.Cubic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The fibre product of two adjacent crossings on three strands

A point is an upper triangular `X`, a matrix `p` in the block of the first two indices and a
matrix `q` in the parabolic of the last two, with `(X, p)` and `(Ad p⁻¹ X, q)` on the graph
closures of the two crossings. The product `a = p * q` then satisfies the equations `a 2 0`, `f`
and `g`, and conversely every solution of these lifts. So the functions on the fibre product that
are pulled back along the product are exactly those of the ring cut out by the three equations.
-/

namespace OblomkovRozansky

open Matrix

variable {A : Type*} [CommRing A] {X a a' p p' q q' : Matrix (Fin 3) (Fin 3) A}

/-- The equations of the fibre product give those of the product. -/
theorem twoCrossings_of_adjacent (hX10 : X 1 0 = 0) (hX20 : X 2 0 = 0) (hX21 : X 2 1 = 0)
    (hp : p * p' = 1) (hp' : p' * p = 1) (hp20 : p 2 0 = 0) (hp21 : p 2 1 = 0) (hp22 : p 2 2 = 1)
    (hp02 : p 0 2 = 0) (hp12 : p 1 2 = 0) (hq' : q' * q = 1) (hq10 : q 1 0 = 0)
    (hq20 : q 2 0 = 0) (hu : IsUnit (q 0 0))
    (h1 : (X 0 0 - X 1 1) * p 0 0 + X 0 1 * p 1 0 = 0)
    (h2 : ((p' * X * p) 1 1 - (p' * X * p) 2 2) * q 1 1 + (p' * X * p) 1 2 * q 2 1 = 0) :
    (p * q) 2 0 = 0 ∧ (X 0 0 - X 1 1) * (p * q) 0 0 + X 0 1 * (p * q) 1 0 = 0 ∧
      (q' * p') 2 2 * (X 2 2 - X 0 0) + (q' * p') 2 1 * X 1 2 + (q' * p') 2 0 * X 0 2 = 0 := by
  have hp'2 : ∀ j, p' 2 j = if j = 2 then 1 else 0 := fun j => by
    have := congrFun (congrFun hp 2) j
    simp only [Matrix.mul_apply, Fin.sum_univ_three, hp20, hp21, hp22, zero_mul, one_mul, zero_add,
      Matrix.one_apply] at this
    rw [this]
    exact if_congr eq_comm rfl rfl
  have e02 := congrFun (congrFun hp' 0) 2
  have e12 := congrFun (congrFun hp' 1) 2
  have e00 := congrFun (congrFun hp' 0) 0
  have f20 := congrFun (congrFun hq' 2) 0
  have f21 := congrFun (congrFun hq' 2) 1
  have f22 := congrFun (congrFun hq' 2) 2
  simp only [Matrix.mul_apply, Fin.sum_univ_three, hp02, hp12, hp20, hp22, hq10, hq20,
    Matrix.one_apply, Fin.reduceEq, if_false, if_true, mul_zero, zero_add, add_zero, mul_one]
    at e02 e12 e00 f20 f21 f22
  obtain ⟨u, hu'⟩ := isUnit_iff_exists_inv.1 hu
  have q20' : q' 2 0 = 0 := by linear_combination -(q' 2 0) * hu' + u * f20
  have hY00 : (p' * X * p) 0 0 = X 1 1 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_three, hp20, hX10, hX20, hX21, mul_zero, add_zero]
    linear_combination p' 0 0 * h1 + X 1 1 * e00
  have hY22 : (p' * X * p) 2 2 = X 2 2 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_three, hp02, hp12, hp22, hp'2, hX20, hX21]
    simp
  have hY11 : (p' * X * p) 1 1 = X 0 0 := by
    linear_combination conj_trace (X := X) hp - hY00 - hY22
  have hY12 : (p' * X * p) 1 2 = p' 1 0 * X 0 2 + p' 1 1 * X 1 2 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_three, hp02, hp12, hp22, e12, mul_zero, zero_add,
      zero_mul, add_zero, mul_one]
  rw [hY11, hY22, hY12] at h2
  refine ⟨?_, ?_, ?_⟩
  · simp [Matrix.mul_apply, Fin.sum_univ_three, hp20, hp21, hq20]
  · simp only [Matrix.mul_apply, Fin.sum_univ_three, hq10, hq20, mul_zero, add_zero]
    linear_combination q 0 0 * h1
  · simp only [Matrix.mul_apply, Fin.sum_univ_three, q20', hp'2, e12, Fin.reduceEq, if_false,
      if_true, zero_mul, mul_zero, zero_add, add_zero, mul_one]
    rw [q20', zero_mul, zero_add] at f21
    have q10' : q' 1 0 = 0 := by
      have := congrFun (congrFun hq' 1) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_three, hq10, hq20, mul_zero, add_zero,
        Matrix.one_apply, Fin.reduceEq, if_false] at this
      linear_combination -(q' 1 0) * hu' + u * this
    have f11 := congrFun (congrFun hq' 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_three, q10', zero_mul, zero_add, Matrix.one_apply,
      if_true] at f11
    linear_combination orthogonal_transfer f11 f21 h2

/-- Every solution of the equations of the product lifts to the fibre product. -/
theorem exists_adjacent_lift (hX10 : X 1 0 = 0) (hX20 : X 2 0 = 0) (hX21 : X 2 1 = 0)
    (ha : a * a' = 1) (ha' : a' * a = 1) (h20 : a 2 0 = 0)
    (hf : (X 0 0 - X 1 1) * a 0 0 + X 0 1 * a 1 0 = 0)
    (hg : a' 2 2 * (X 2 2 - X 0 0) + a' 2 1 * X 1 2 + a' 2 0 * X 0 2 = 0) :
    ∃ p p' q q' : Matrix (Fin 3) (Fin 3) A, p * p' = 1 ∧ p' * p = 1 ∧ p 2 0 = 0 ∧ p 2 1 = 0 ∧
      p 2 2 = 1 ∧ p 0 2 = 0 ∧ p 1 2 = 0 ∧ q * q' = 1 ∧ q' * q = 1 ∧ q 1 0 = 0 ∧ q 2 0 = 0 ∧
      q 0 0 = 1 ∧ p * q = a ∧ q' * p' = a' ∧
      ((X 0 0 - X 1 1) * p 0 0 + X 0 1 * p 1 0 = 0) ∧
      ((p' * X * p) 1 1 - (p' * X * p) 2 2) * q 1 1 + (p' * X * p) 1 2 * q 2 1 = 0 := by
  have e0 := congrFun (congrFun ha' 0) 0
  have e20 := congrFun (congrFun ha' 2) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_three, h20, Matrix.one_apply, Fin.reduceEq, if_false,
    if_true, mul_zero, add_zero] at e0 e20
  set p : Matrix (Fin 3) (Fin 3) A := !![a 0 0, -a' 0 1, 0; a 1 0, a' 0 0, 0; 0, 0, 1]
  set p' : Matrix (Fin 3) (Fin 3) A := !![a' 0 0, a' 0 1, 0; -a 1 0, a 0 0, 0; 0, 0, 1]
  have hp : p * p' = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [p, p', Matrix.mul_apply, Fin.sum_univ_three] <;>
      first | linear_combination e0 | ring
  have hp' : p' * p = 1 := mul_eq_one_comm.1 hp
  have hpq : p * (p' * a) = a := by rw [← Matrix.mul_assoc, hp, Matrix.one_mul]
  have hpq' : a' * p * p' = a' := by rw [Matrix.mul_assoc, hp, Matrix.mul_one]
  have hq : p' * a * (a' * p) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc a, ha, Matrix.one_mul, hp']
  have hq' : a' * p * (p' * a) = 1 := by rw [Matrix.mul_assoc, hpq, ha']
  refine ⟨p, p', p' * a, a' * p, hp, hp', rfl, rfl, rfl, rfl, rfl, hq, hq', ?_, ?_, ?_, hpq, hpq',
    hf, ?_⟩
  · simp [p', Matrix.mul_apply, Fin.sum_univ_three]
    ring
  · simp [p', Matrix.mul_apply, Fin.sum_univ_three, h20]
  · simp [p', Matrix.mul_apply, Fin.sum_univ_three, h20]
    linear_combination e0
  have hY00 : (p' * X * p) 0 0 = X 1 1 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    simp [p, p', hX10, hX20, hX21]
    linear_combination a' 0 0 * hf + X 1 1 * e0
  have hY22 : (p' * X * p) 2 2 = X 2 2 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    simp [p, p']
  have hY11 : (p' * X * p) 1 1 = X 0 0 := by
    linear_combination conj_trace (X := X) hp - hY00 - hY22
  have hY12 : (p' * X * p) 1 2 = -a 1 0 * X 0 2 + a 0 0 * X 1 2 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    simp [p, p']
  rw [hY11, hY22, hY12]
  have hz : (p' * a) 2 0 = 0 := by simp [p', Matrix.mul_apply, Fin.sum_univ_three, h20]
  have hone : (p' * a) 1 0 = 0 := by
    simp [p', Matrix.mul_apply, Fin.sum_univ_three]
    ring
  have hzero : (p' * a) 0 0 = 1 := by
    simp [p', Matrix.mul_apply, Fin.sum_univ_three, h20]
    linear_combination e0
  have r0 := congrFun (congrFun hq' 2) 0
  have r1 := congrFun (congrFun hq' 2) 1
  have r2 := congrFun (congrFun hq' 2) 2
  rw [Matrix.mul_apply, Fin.sum_univ_three] at r0 r1 r2
  simp only [hz, hone, hzero, Matrix.one_apply, Fin.reduceEq, if_false, if_true, mul_zero, add_zero,
    mul_one] at r0 r1 r2
  rw [r0, zero_mul, zero_add] at r1 r2
  have hT : (-a 1 0 * X 0 2 + a 0 0 * X 1 2) * (a' * p) 2 1 +
      (-(X 0 0 - X 2 2)) * (a' * p) 2 2 = 0 := by
    simp [p, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination hg + (a' 2 0 * X 0 2 + a' 2 1 * X 1 2) * e0 -
      (a' 0 0 * X 0 2 + a' 0 1 * X 1 2) * e20
  linear_combination -(orthogonal_transfer (u₁ := (p' * a) 1 2) (u₂ := (p' * a) 2 2)
    (v₁ := (p' * a) 1 1) (v₂ := (p' * a) 2 1) (p₁ := (a' * p) 2 1) (p₂ := (a' * p) 2 2)
    (by linear_combination r2) (by linear_combination r1) hT)

end OblomkovRozansky
