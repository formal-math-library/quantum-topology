/-
Products of matrix units and diagonal matrices, and vanishing of quantum Serre elements.
-/
import Canon.QuantumGroup.Basic
import Mathlib.Data.Matrix.Basis

/-!
# Matrix units, diagonal matrices and quantum Serre elements

Small computations with the matrix units `Matrix.single a b x` that are used to check the
relations of a quantum group on modules given by matrix units, such as the vector module of
quantum `sl(n)`:

* `Matrix.single_mul_single_ite`: the product of two matrix units;
* `Matrix.diagonal_mul_single_eq`, `Matrix.single_mul_diagonal_eq`: the products of a matrix
  unit with a diagonal matrix;
* `Matrix.single_one_mulVec_single`: a matrix unit applied to a vector of the standard basis;
* `QuantumGroup.qSerre_eq_zero_of_nilpotent`: the quantum Serre element of `x`, `y` vanishes
  when `x ^ 2 = 0`, `x y x = 0` and, for the exponent `1`, `x y = y x = 0`.
-/

namespace Matrix

variable {m : Type*} [Fintype m] [DecidableEq m] {R : Type*} [Semiring R]

/-- The product of two matrix units: `e_(a b) e_(c d) = e_(a d)` when `b = c`, and `0`
otherwise. -/
theorem single_mul_single_ite (a b c d : m) (x y : R) :
    Matrix.single a b x * Matrix.single c d y =
      if b = c then Matrix.single a d (x * y) else 0 := by
  split_ifs with h
  · subst h
    exact Matrix.single_mul_single_same (c := x) a b d y
  · exact Matrix.single_mul_single_of_ne (c := x) a b c h y

/-- A diagonal matrix times a matrix unit. -/
theorem diagonal_mul_single_eq (v : m → R) (a b : m) (x : R) :
    Matrix.diagonal v * Matrix.single a b x = Matrix.single a b (v a * x) := by
  ext c d
  simp only [Matrix.diagonal_mul, Matrix.single_apply]
  split_ifs with h <;> simp_all

/-- A matrix unit times a diagonal matrix. -/
theorem single_mul_diagonal_eq (v : m → R) (a b : m) (x : R) :
    Matrix.single a b x * Matrix.diagonal v = Matrix.single a b (x * v b) := by
  ext c d
  simp only [Matrix.mul_diagonal, Matrix.single_apply]
  split_ifs with h <;> simp_all

/-- A matrix unit applied to a vector of the standard basis: `e_(a b) e_j = e_a` when `j = b`,
and `0` otherwise. -/
theorem single_one_mulVec_single (a b j : m) :
    (Matrix.single a b (1 : R)).mulVec (Pi.single j 1) =
      if j = b then Pi.single a 1 else 0 := by
  rw [Matrix.single_mulVec, one_mul]
  split_ifs with h
  · subst h
    rw [Pi.single_eq_same]
    rfl
  · rw [Pi.single_eq_of_ne (Ne.symm h)]
    exact Function.update_eq_self a (0 : m → R)

end Matrix

namespace QuantumGroup

/-- The quantum Serre element of exponent `n ≥ 1` vanishes on `x`, `y` when `x ^ 2 = 0` and
`x y x = 0` and, if `n = 1`, also `x y = 0` and `y x = 0`. -/
theorem qSerre_eq_zero_of_nilpotent {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A]
    (v : kˣ) {n : ℕ} (hn : 1 ≤ n) (x y : A) (h1 : x * x = 0) (h2 : x * y * x = 0)
    (h3 : n = 1 → x * y = 0 ∧ y * x = 0) : qSerre k v n x y = 0 := by
  unfold qSerre
  refine Finset.sum_eq_zero fun l hl => ?_
  have hl' : l < n + 1 := Finset.mem_range.mp hl
  have hx2 : x ^ 2 = 0 := by rw [pow_two, h1]
  by_cases h : 2 ≤ l
  · rw [pow_eq_zero_of_le h hx2, mul_zero, smul_zero]
  · by_cases h' : 2 ≤ n - l
    · rw [pow_eq_zero_of_le h' hx2, zero_mul, zero_mul, smul_zero]
    · rcases Nat.lt_or_ge n 2 with hn2 | hn2
      · have hn1 : n = 1 := by omega
        subst hn1
        obtain ⟨hxy, hyx⟩ := h3 rfl
        have hl01 : l = 0 ∨ l = 1 := by omega
        rcases hl01 with rfl | rfl
        · simp [hxy]
        · simp [hyx]
      · have hn2' : n = 2 := by omega
        have hl1 : l = 1 := by omega
        subst hn2' hl1
        have h3' : x ^ (2 - 1) * y * x ^ 1 = 0 := by simpa using h2
        rw [h3', smul_zero]

end QuantumGroup
