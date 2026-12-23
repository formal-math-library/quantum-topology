import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The fibre product of the graph closures for three crossings on three strands

Coordinates: `X` upper triangular, `a` and `b` invertible with inverses `a'`, `b'`, the matrix `b`
in the block of the first two indices, `c = a * b`. The point `(X, a)` is on the graph closure of
two crossings when `a 2 0`, `f` and `g` vanish, and `(Ad a⁻¹ X, b)` on that of one more crossing
when `d` vanishes. Then `Ad c⁻¹ X` is upper triangular with the diagonal of `X` reversed: these
are the equations `k i j` of Oblomkov and Rozansky, symmetric under the involution that exchanges
the two sides of the cubic relation. Conversely, where `c 2 0` is invertible these equations give
a point of the fibre product. So on both sides of the relation the functions on the image of the
fibre product form the same saturation of one ideal.
-/

namespace OblomkovRozansky

open Matrix

variable {A : Type*} [CommRing A] {X a a' b b' : Matrix (Fin 3) (Fin 3) A}

/-- The equations `k i j` of the cubic relation: `Z = Ad c⁻¹ X` has the last row `(0, 0, x₁₁)`,
the entry `0` below the diagonal in the first column, and the diagonal `x₃₃`, `x₂₂` above. -/
structure IsReversed (X Z : Matrix (Fin 3) (Fin 3) A) : Prop where
  k20 : Z 2 0 = 0
  k21 : Z 2 1 = 0
  k22 : Z 2 2 = X 0 0
  k10 : Z 1 0 = 0
  k11 : Z 1 1 = X 1 1
  k00 : Z 0 0 = X 2 2

/-- The diagonal entries of a conjugate add up to those of the matrix. -/
theorem conj_trace (ha : a * a' = 1) :
    (a' * X * a) 0 0 + (a' * X * a) 1 1 + (a' * X * a) 2 2 = X 0 0 + X 1 1 + X 2 2 := by
  have h := Matrix.trace_mul_comm (a' * X) a
  rw [← Matrix.mul_assoc, ha, Matrix.one_mul] at h
  simpa [Matrix.trace, Fin.sum_univ_three] using h

/-- On the graph closure of two crossings the first column of `a' * X * a` is `(x₂₂, 0, 0)`. -/
theorem twoCrossings_col_zero (hX10 : X 1 0 = 0) (hX20 : X 2 0 = 0) (hX21 : X 2 1 = 0)
    (ha' : a' * a = 1) (h1 : a 2 0 = 0)
    (h2 : (X 0 0 - X 1 1) * a 0 0 + X 0 1 * a 1 0 = 0) (i : Fin 3) :
    (a' * X * a) i 0 = if i = 0 then X 1 1 else 0 := by
  have h := congrFun (congrFun ha' i) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_three, h1, hX10, hX20, hX21, Matrix.one_apply, mul_zero,
    add_zero] at h ⊢
  have key : (a' i 0 * X 0 0) * a 0 0 + (a' i 0 * X 0 1 + a' i 1 * X 1 1) * a 1 0 =
      X 1 1 * (a' i 0 * a 0 0 + a' i 1 * a 1 0) := by
    linear_combination a' i 0 * h2
  rw [h] at key
  split_ifs at key ⊢ <;> linear_combination key

/-- The vanishing of the two-crossing equations forces the second component of the last left
eigenvector equation: if `v` is orthogonal to `p`, and `p` is killed by `(d, x)`, then `(x, -d)` is
orthogonal to `v` when `p` is unimodular. -/
theorem orthogonal_transfer {v₁ v₂ p₁ p₂ d x u₁ u₂ : A} (hp : u₁ * p₁ + u₂ * p₂ = 1)
    (hv : v₁ * p₁ + v₂ * p₂ = 0) (hd : d * p₁ + x * p₂ = 0) : v₁ * x - v₂ * d = 0 := by
  linear_combination -(v₁ * x - v₂ * d) * hp + (u₁ * x - u₂ * d) * hv
    + (u₂ * v₁ - u₁ * v₂) * hd

/-- On the graph closure of two crossings the last row of `a' * X * a` is `(0, 0, x₁₁)`. -/
theorem twoCrossings_row_two (hX10 : X 1 0 = 0) (hX20 : X 2 0 = 0) (hX21 : X 2 1 = 0)
    (ha' : a' * a = 1) (h1 : a 2 0 = 0)
    (h2 : (X 0 0 - X 1 1) * a 0 0 + X 0 1 * a 1 0 = 0)
    (h3 : a' 2 2 * (X 2 2 - X 0 0) + a' 2 1 * X 1 2 + a' 2 0 * X 0 2 = 0) (j : Fin 3) :
    (a' * X * a) 2 j = if j = 2 then X 0 0 else 0 := by
  have e0 := congrFun (congrFun ha' 0) 0
  have e2 := congrFun (congrFun ha' 2) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_three, h1, Matrix.one_apply, mul_zero, add_zero,
    if_true, Fin.reduceEq, if_false] at e0 e2
  have hE := orthogonal_transfer e0 e2 h2
  have h := congrFun (congrFun ha' 2) j
  simp only [Matrix.mul_apply, Fin.sum_univ_three, hX10, hX20, hX21, Matrix.one_apply, mul_zero,
    add_zero] at h ⊢
  have key : a' 2 0 * X 0 0 * a 0 j + (a' 2 0 * X 0 1 + a' 2 1 * X 1 1) * a 1 j +
      (a' 2 0 * X 0 2 + a' 2 1 * X 1 2 + a' 2 2 * X 2 2) * a 2 j =
      X 0 0 * (a' 2 0 * a 0 j + a' 2 1 * a 1 j + a' 2 2 * a 2 j) := by
    linear_combination a 1 j * hE + a 2 j * h3
  rw [h] at key
  rcases eq_or_ne j 2 with rfl | hj
  · simp only [if_true] at key ⊢
    linear_combination key
  · simp only [if_neg hj, if_neg (Ne.symm hj)] at key ⊢
    linear_combination key

/-- Soundness: a point of the fibre product satisfies the equations `k i j`. -/
theorem isReversed_of_fibreProduct (hX10 : X 1 0 = 0) (hX20 : X 2 0 = 0) (hX21 : X 2 1 = 0)
    (ha : a * a' = 1) (ha' : a' * a = 1) (hb : b * b' = 1) (hb' : b' * b = 1)
    (hb02 : b 0 2 = 0) (hb12 : b 1 2 = 0) (hb20 : b 2 0 = 0) (hb21 : b 2 1 = 0) (hb22 : b 2 2 = 1)
    (h1 : a 2 0 = 0) (h2 : (X 0 0 - X 1 1) * a 0 0 + X 0 1 * a 1 0 = 0)
    (h3 : a' 2 2 * (X 2 2 - X 0 0) + a' 2 1 * X 1 2 + a' 2 0 * X 0 2 = 0)
    (h4 : ((a' * X * a) 0 0 - (a' * X * a) 1 1) * b 0 0 + (a' * X * a) 0 1 * b 1 0 = 0) :
    IsReversed X (b' * (a' * X * a) * b) := by
  have hc := twoCrossings_col_zero hX10 hX20 hX21 ha' h1 h2
  have hr := twoCrossings_row_two hX10 hX20 hX21 ha' h1 h2 h3
  have ht := conj_trace (X := X) ha
  generalize hY : a' * X * a = Y at hc hr ht h4 ⊢
  have y00 : Y 0 0 = X 1 1 := by simpa using hc 0
  have y10 : Y 1 0 = 0 := by simpa using hc 1
  have y20 : Y 2 0 = 0 := by simpa using hc 2
  have y21 : Y 2 1 = 0 := by simpa using hr 1
  have y22 : Y 2 2 = X 0 0 := by simpa using hr 2
  have y11 : Y 1 1 = X 2 2 := by linear_combination ht - y00 - y22
  have hzt := conj_trace (X := Y) hb
  have r20 := congrFun (congrFun hb' 2) 0
  have r21 := congrFun (congrFun hb' 2) 1
  have r22 := congrFun (congrFun hb' 2) 2
  have q00 := congrFun (congrFun hb' 0) 0
  have q10 := congrFun (congrFun hb' 1) 0
  have s20 := congrFun (congrFun hb 2) 0
  have s21 := congrFun (congrFun hb 2) 1
  have s22 := congrFun (congrFun hb 2) 2
  simp only [Matrix.mul_apply, Fin.sum_univ_three, hb02, hb12, hb20, hb21, hb22, Matrix.one_apply,
    if_true, Fin.reduceEq, if_false, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
    at r20 r21 r22 q00 q10 s20 s21 s22
  rw [y00, y11] at h4
  have k20 : (b' * Y * b) 2 0 = 0 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_three, hb20, mul_zero, add_zero, s20, s21, s22,
      zero_mul, zero_add, one_mul, y20, y21]
  have k21 : (b' * Y * b) 2 1 = 0 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_three, hb21, mul_zero, add_zero, s20, s21, s22,
      zero_mul, zero_add, one_mul, y20, y21]
  have k22 : (b' * Y * b) 2 2 = X 0 0 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_three, hb22, hb02, hb12, mul_zero, mul_one,
      zero_add, s20, s21, s22, zero_mul, one_mul, y22]
  have k10 : (b' * Y * b) 1 0 = 0 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_three, hb20, mul_zero, add_zero, y00, y10, y11, y20,
      y21]
    linear_combination b' 1 0 * h4 + X 2 2 * q10
  have k00 : (b' * Y * b) 0 0 = X 2 2 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_three, hb20, mul_zero, add_zero, y00, y10, y11, y20,
      y21]
    linear_combination b' 0 0 * h4 + X 2 2 * q00
  exact ⟨k20, k21, k22, k10, by linear_combination hzt - k00 - k22 + y00 + y11 + y22, k00⟩

/-- Converse: where `a 2 1` and `b 1 0` are invertible, the equations `k i j` for `c = a * b` give
the equations of the fibre product. -/
theorem fibreProduct_of_isReversed (hX10 : X 1 0 = 0) (hX20 : X 2 0 = 0) (hX21 : X 2 1 = 0)
    (ha : a * a' = 1) (ha' : a' * a = 1) (hb : b * b' = 1) (hb' : b' * b = 1)
    (hb02 : b 0 2 = 0) (hb12 : b 1 2 = 0) (hb20 : b 2 0 = 0) (hb21 : b 2 1 = 0) (hb22 : b 2 2 = 1)
    (h1 : a 2 0 = 0) (hu : IsUnit (a 2 1)) (hv : IsUnit (b 1 0))
    (hk : IsReversed X (b' * (a' * X * a) * b)) :
    ((X 0 0 - X 1 1) * a 0 0 + X 0 1 * a 1 0 = 0) ∧
      (a' 2 2 * (X 2 2 - X 0 0) + a' 2 1 * X 1 2 + a' 2 0 * X 0 2 = 0) ∧
      ((a' * X * a) 0 0 - (a' * X * a) 1 1) * b 0 0 + (a' * X * a) 0 1 * b 1 0 = 0 := by
  set Y := a' * X * a with hY
  set Z := b' * Y * b with hZ
  have hrow : ∀ j, (a' * X) 2 j = X 0 0 * a' 2 j := by
    have hmat : a' * X = b * Z * (b' * a') := by
      have : b * Z * (b' * a') = (b * b') * Y * (b * b') * a' := by
        simp only [hZ, Matrix.mul_assoc]
      rw [this, hb, Matrix.one_mul, Matrix.mul_one, hY, Matrix.mul_assoc, ha, Matrix.mul_one]
    intro j
    have hbz : ∀ k, (b * Z) 2 k = if k = 2 then X 0 0 else 0 := fun k => by
      simp only [Matrix.mul_apply, Fin.sum_univ_three, hb20, hb21, hb22, zero_mul, one_mul,
        zero_add]
      fin_cases k
      · simpa using hk.k20
      · simpa using hk.k21
      · simpa using hk.k22
    have hb'2 : ∀ k, b' 2 k = if k = 2 then 1 else 0 := fun k => by
      have := congrFun (congrFun hb 2) k
      simp only [Matrix.mul_apply, Fin.sum_univ_three, hb20, hb21, hb22, zero_mul, one_mul,
        zero_add, Matrix.one_apply] at this
      rw [this]
      exact if_congr eq_comm rfl rfl
    rw [hmat, Matrix.mul_apply, Fin.sum_univ_three, hbz, hbz, hbz, Matrix.mul_apply,
      Fin.sum_univ_three]
    simp only [Fin.reduceEq, if_false, if_true, zero_mul, zero_add]
    simp [Matrix.mul_apply, hb'2]
  have e1 := hrow 1
  have e2 := hrow 2
  simp only [Matrix.mul_apply, Fin.sum_univ_three, hX21, mul_zero, add_zero] at e1 e2
  have v0 := congrFun (congrFun ha' 2) 0
  have v1 := congrFun (congrFun ha' 2) 1
  have v2 := congrFun (congrFun ha' 2) 2
  simp only [Matrix.mul_apply, Fin.sum_univ_three, h1, Matrix.one_apply, if_true, Fin.reduceEq,
    if_false, mul_zero, add_zero] at v0 v1 v2
  obtain ⟨u, hu'⟩ := isUnit_iff_exists_inv.1 hu
  obtain ⟨w, hw'⟩ := isUnit_iff_exists_inv.1 hv
  have hf : (X 0 0 - X 1 1) * a 0 0 + X 0 1 * a 1 0 = 0 := by
    have hE : a' 2 0 * X 0 1 - a' 2 1 * (X 0 0 - X 1 1) = 0 := by linear_combination e1
    have huni : (a 0 2 - u * a 0 1 * a 2 2) * a' 2 0 + (a 1 2 - u * a 1 1 * a 2 2) * a' 2 1 = 1 := by
      linear_combination v2 - u * a 2 2 * v1 + a' 2 2 * a 2 2 * hu'
    refine (orthogonal_transfer (v₁ := a 0 0) (v₂ := a 1 0) (p₁ := a' 2 0) (p₂ := a' 2 1)
      (d := -X 0 1) (x := X 0 0 - X 1 1) huni (by linear_combination v0)
      (by linear_combination -hE)).symm.trans ?_ |>.symm
    ring
  refine ⟨hf, by linear_combination e2, ?_⟩
  have hc := twoCrossings_col_zero hX10 hX20 hX21 ha' h1 hf 1
  rw [← hY] at hc
  simp only [Fin.reduceEq, if_false] at hc
  have hk10 := hk.k10
  rw [hZ] at hk10
  have i00 := congrFun (congrFun hb' 0) 0
  have i10 := congrFun (congrFun hb' 1) 0
  have j11 := congrFun (congrFun hb' 1) 1
  have b12' := congrFun (congrFun hb' 1) 2
  simp only [Matrix.mul_apply, Fin.sum_univ_three, hb20, hb21, hb22, hb02, hb12, Matrix.one_apply,
    if_true, Fin.reduceEq, if_false, mul_zero, add_zero, mul_one, zero_add]
    at hk10 i00 i10 j11 b12'
  rw [b12', hc] at hk10
  generalize Y 0 0 = y0, Y 1 1 = y1, Y 0 1 = y01 at hk10 ⊢
  linear_combination -((y0 - y1) * b 0 0 + y01 * b 1 0) * hw'
    - w * (b 0 0 * b 1 1 - b 0 1 * b 1 0) * (hk10 - y1 * i10)
    + w * ((y0 - y1) * b 0 0 + y01 * b 1 0) * (b 1 1 * i10 - b 1 0 * j11)

/-- Where `c 2 0` is invertible there is a point of the block over `c`: a matrix `b` whose quotient
`a = c * b⁻¹` has `a 2 0 = 0` and `a 2 1 = 1`. -/
theorem exists_block_lift (c : Matrix (Fin 3) (Fin 3) A) (hc : IsUnit (c 2 0)) :
    ∃ b b' : Matrix (Fin 3) (Fin 3) A, b * b' = 1 ∧ b' * b = 1 ∧ b 0 2 = 0 ∧ b 1 2 = 0 ∧
      b 2 0 = 0 ∧ b 2 1 = 0 ∧ b 2 2 = 1 ∧ b 1 0 = c 2 0 ∧ (c * b') 2 0 = 0 ∧
      (c * b') 2 1 = 1 := by
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.1 hc
  refine ⟨!![0, 1, 0; c 2 0, c 2 1, 0; 0, 0, 1], !![-c 2 1 * u, u, 0; 1, 0, 0; 0, 0, 1], ?_, ?_,
    rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, hu]
    linear_combination (-c 2 1) * hu
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
      first
      | linear_combination hu
      | ring
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination -c 2 1 * hu
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination hu

end OblomkovRozansky
