import Canon.LinearAlgebra.Matrix.Elementary.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Module.Equiv.Basic

namespace Matrix.Sanity

/-- A `1 × 1` matrix is its own first row and its own first column: `Row_1(A) = Col_1(A) = A`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.1, unnumbered.
Catalogue: nt-def-matrix. -/
theorem rowMatrix_colMatrix_fin_one {α : Type*} (A : Matrix (Fin 1) (Fin 1) α) :
    A.rowMatrix 0 = A ∧ A.colMatrix 0 = A := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> rfl

/-- In the `2 × 3` integer matrix with rows `(1, 2, 3)` and `(4, 5, 6)`, the second row is the
`1 × 3` matrix `(4, 5, 6)` and the third column is the `2 × 1` matrix `(3, 6)^T`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.1, unnumbered.
Catalogue: nt-def-matrix. -/
theorem rowMatrix_colMatrix_two_by_three :
    (!![1, 2, 3; 4, 5, 6] : Matrix (Fin 2) (Fin 3) ℤ).rowMatrix 1 = !![4, 5, 6] ∧
      (!![1, 2, 3; 4, 5, 6] : Matrix (Fin 2) (Fin 3) ℤ).colMatrix 2 = !![3; 6] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> rfl

/-- Rows and columns are exchanged by transposition: `Row_i(A) = (Col_i(A^T))^T`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.1, unnumbered.
Catalogue: nt-def-matrix. -/
theorem rowMatrix_eq_transpose_colMatrix_transpose {m n α : Type*} (A : Matrix m n α) (i : m) :
    A.rowMatrix i = (Aᵀ.colMatrix i)ᵀ := by
  ext k j
  simp

/-- Row vectors of dimension `n` are the `n`-tuples (taking the first row is a bijection
`R^{1×n} → R^n`), and in particular a `1 × 1` matrix is a single element of `R`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.1, unnumbered.
Catalogue: nt-def-row-vector-column-vector-square-matrix. -/
theorem rowVector_bijective {α : Type*} (n : ℕ) :
    Function.Bijective (fun A : Matrix (Fin 1) (Fin n) α => A.row 0) ∧
      Function.Bijective (fun A : Matrix (Fin 1) (Fin 1) α => A 0 0) := by
  refine ⟨⟨fun A B h => ?_, fun v => ⟨replicateRow (Fin 1) v, rfl⟩⟩,
    ⟨fun A B h => ?_, fun a => ⟨of fun _ _ => a, rfl⟩⟩⟩
  · ext i j
    fin_cases i
    exact congrFun h j
  · ext i j
    fin_cases i
    fin_cases j
    exact h

/-- The zero matrix is an additive identity, `0 + A = A`, and scalar multiplication multiplies
each entry on the left: `(cA)(i, j) = c · A(i, j)`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.1, unnumbered.
Catalogue: nt-con-matrix-addition-and-scalar-multiplication. -/
theorem zero_add_and_smul_apply {R : Type*} [Ring R] (m n : ℕ) (A : Matrix (Fin m) (Fin n) R)
    (c : R) : 0 + A = A ∧ ∀ i j, (c • A) i j = c * A i j :=
  ⟨zero_add A, fun _ _ => rfl⟩

/-- For `1 × 1` matrices over a ring, `(a)(b) = (ab)`, in that order.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.1, unnumbered.
Catalogue: nt-con-matrix-multiplication. -/
theorem mul_fin_one {R : Type*} [Ring R] (a b : R) : !![a] * !![b] = !![a * b] := by
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply]

/-- The `1 × 1` identity matrix is `(1_R)`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.1, unnumbered.
Catalogue: nt-def-identity-matrix. -/
theorem one_fin_one {R : Type*} [Ring R] : (1 : Matrix (Fin 1) (Fin 1) R) = !![1] := by
  ext i j
  fin_cases i
  fin_cases j
  rfl

/-- The transpose of the `n × n` identity matrix is itself.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.1, unnumbered.
Catalogue: nt-def-transpose. -/
theorem transpose_one {R : Type*} [Ring R] (n : ℕ) : (1 : Matrix (Fin n) (Fin n) R)ᵀ = 1 :=
  Matrix.transpose_one

/-- `A^0 = I` is a two-sided identity for the product: `A^0 A = A = A A^0`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.1, unnumbered.
Catalogue: nt-not-matrix-power. -/
theorem pow_zero_mul_and_mul_pow_zero {R : Type*} [Ring R] (n : ℕ)
    (A : Matrix (Fin n) (Fin n) R) : A ^ 0 * A = A ∧ A * A ^ 0 = A := by
  simp

/-- The identity matrix is its own inverse.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.3, unnumbered.
Catalogue: nt-def-inverse-of-a-matrix. -/
theorem isInverse_one {R : Type*} [Ring R] (n : ℕ) :
    IsInverse (1 : Matrix (Fin n) (Fin n) R) 1 :=
  ⟨mul_one 1, mul_one 1⟩

/-- Over `ℤ`, the matrix with rows `(1, -1)`, `(-1, 2)` is an inverse of the matrix with rows
`(2, 1)`, `(1, 1)`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.3, unnumbered.
Catalogue: nt-def-inverse-of-a-matrix. -/
theorem isInverse_int_example :
    IsInverse (!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ) !![1, -1; -1, 2] := by
  constructor <;> norm_num [Matrix.mul_fin_two] <;> exact Matrix.one_fin_two.symm

/-- Over `ℤ`, the matrix with rows `(2, 0)`, `(0, 1)` has no inverse, although its determinant
`2` is nonzero: invertibility over a ring is not ⸢nonzero determinant⸣.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.3, unnumbered.
Catalogue: nt-def-inverse-of-a-matrix. -/
theorem not_exists_isInverse_int_example :
    ¬ ∃ B : Matrix (Fin 2) (Fin 2) ℤ, IsInverse !![2, 0; 0, 1] B := by
  rintro ⟨B, -, h⟩
  have hdet := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one, Matrix.det_fin_two_of] at hdet
  omega

/-- `B` is an inverse of `A` exactly when `A` is a unit of the matrix ring and `B` is
`Ring.inverse A`; in particular an inverse is unique.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.3, unnumbered.
Catalogue: nt-def-inverse-of-a-matrix. -/
theorem isInverse_iff_isUnit_and_eq_ringInverse {R : Type*} [Ring R] (n : ℕ)
    (A B : Matrix (Fin n) (Fin n) R) : IsInverse A B ↔ IsUnit A ∧ B = Ring.inverse A := by
  constructor
  · intro h
    let u : (Matrix (Fin n) (Fin n) R)ˣ := ⟨A, B, h.2, h.1⟩
    exact ⟨u.isUnit, (Ring.inverse_unit u).symm⟩
  · rintro ⟨hA, rfl⟩
    exact ⟨Ring.inverse_mul_cancel A hA, Ring.mul_inverse_cancel A hA⟩

/-- Over `ℤ`, the matrix with rows `(1, 0)`, `(-1, 1)` is not an inverse of the matrix with rows
`(1, 1)`, `(0, 1)`: it is the transpose of the inverse, and `BA` has `(1, 2)` entry `1`. Catches
a relation that some matrix with a nonzero off-diagonal entry in `BA` satisfies.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.3, unnumbered.
Catalogue: nt-def-inverse-of-a-matrix. -/
theorem not_isInverse_int_transpose_example :
    ¬ IsInverse (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) !![1, 0; -1, 1] := by
  rintro ⟨h, -⟩
  have h01 := congrFun (congrFun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- In the `2 × 2` integer matrix with rows `(1, 2)`, `(3, 4)`, the first column `Col_1` is
`(1, 3)^T`, not the first row stood up, `(1, 2)^T`. Catches `Col_j(A)` read with the subscripts
in the other order, `(a_{j1}, …, a_{jn})^T`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.1, unnumbered.
Catalogue: nt-def-matrix. -/
theorem colMatrix_square_example :
    (!![1, 2; 3, 4] : Matrix (Fin 2) (Fin 2) ℤ).colMatrix 0 = !![1; 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Over the ring `End_ℤ(ℤ^ℕ)`, take `S f = f ∘ pred` and `T f = f ∘ succ`. The `1 × 1` matrix
`(T)` is a left inverse of `(S)`, since `TS = 1`. It is not an inverse, since `ST f` takes the
value `f 1` at `0`. Catches an inverse relation that asks only `BA = I`, which over a ring that
is not stably finite is weaker than `BA = AB = I`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.3, unnumbered.
Catalogue: nt-def-inverse-of-a-matrix. -/
theorem not_isInverse_end_shift_example :
    ¬ IsInverse
      (!![LinearMap.funLeft ℤ ℤ Nat.pred] : Matrix (Fin 1) (Fin 1) (Module.End ℤ (ℕ → ℤ)))
      !![LinearMap.funLeft ℤ ℤ Nat.succ] := by
  rintro ⟨-, h⟩
  have h1 := congrFun (LinearMap.congr_fun (congrFun (congrFun h 0) 0) (fun k : ℕ => (k : ℤ))) 0
  simp [Matrix.mul_apply, LinearMap.funLeft_apply] at h1

end Matrix.Sanity
