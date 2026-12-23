/-
Matrices with first row and first column a multiple of the first basis vector.
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Matrix

/-!
# Block matrices `diag(c, A)`

For a real square matrix `A` of size `n` and a real number `c`, the matrix `diag(c, A)` of size
`n + 1` is written here as `Matrix.of (Fin.cons (Pi.single 0 c) fun i => Fin.cons 0 (A i))`: its
row of index `0` is `c` times the first basis vector, and its row of index `i + 1` is `0` followed
by the row of index `i` of `A`.  This file proves the properties of these matrices that do not
depend on a name for them: their determinant, their dependence on `A`, and that an orthogonal
matrix with entry `1` in row and column `0` is of this form.
-/

open Matrix

namespace Matrix

variable {n : ℕ}

/-- The determinant of `diag(c, A)` is `c * det A`. -/
theorem det_of_cons_single (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.of (Fin.cons (α := fun _ => Fin (n + 1) → ℝ) (Pi.single 0 c)
      fun i => Fin.cons (α := fun _ => ℝ) 0 (A i))).det = c * A.det := by
  rw [det_succ_row_zero, Fin.sum_univ_succ]
  have h0 : ∀ j : Fin n, (Matrix.of (Fin.cons (α := fun _ => Fin (n + 1) → ℝ) (Pi.single 0 c)
      fun i => Fin.cons (α := fun _ => ℝ) 0 (A i))) 0 j.succ = 0 := fun j => by
    simp [Fin.succ_ne_zero]
  have hsub : (Matrix.of (Fin.cons (α := fun _ => Fin (n + 1) → ℝ) (Pi.single 0 c)
      fun i => Fin.cons (α := fun _ => ℝ) 0 (A i))).submatrix Fin.succ (Fin.succAbove 0) = A := by
    ext i j
    simp
  rw [Finset.sum_eq_zero fun j _ => by rw [h0 j, mul_zero, zero_mul], hsub]
  simp

/-- The matrix `diag(c, A)` depends continuously on `c` and `A`. -/
theorem continuous_of_cons_single {X : Type*} [TopologicalSpace X] {c : X → ℝ}
    {A : X → Matrix (Fin n) (Fin n) ℝ} (hc : Continuous c) (hA : Continuous A) :
    Continuous fun x => Matrix.of (Fin.cons (α := fun _ => Fin (n + 1) → ℝ) (Pi.single 0 (c x))
      fun i => Fin.cons (α := fun _ => ℝ) 0 (A x i)) := by
  refine continuous_matrix fun i j => ?_
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => simpa using hc
    | succ j => simpa [Fin.succ_ne_zero] using (continuous_const : Continuous fun _ : X => (0 : ℝ))
  | succ i =>
    induction j using Fin.cases with
    | zero => simpa using (continuous_const : Continuous fun _ : X => (0 : ℝ))
    | succ j => simpa using hA.matrix_elem i j

/-- The map `A ↦ diag(c, A)` is injective. -/
theorem of_cons_single_injective (c : ℝ) :
    Function.Injective fun A : Matrix (Fin n) (Fin n) ℝ =>
      Matrix.of (Fin.cons (α := fun _ => Fin (n + 1) → ℝ) (Pi.single 0 c)
        fun i => Fin.cons (α := fun _ => ℝ) 0 (A i)) := by
  intro A B h
  ext i j
  simpa using congrFun (congrFun h i.succ) j.succ

/-- An orthogonal matrix of size `n + 1` whose entry in row and column `0` is `1` is the matrix
`diag(1, A)` of an orthogonal matrix `A` of size `n`. -/
theorem exists_eq_of_cons_single_of_mem_orthogonalGroup {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hM : M ∈ orthogonalGroup (Fin (n + 1)) ℝ) (h00 : M 0 0 = 1) :
    ∃ A ∈ orthogonalGroup (Fin n) ℝ, M = Matrix.of (Fin.cons (α := fun _ => Fin (n + 1) → ℝ)
      (Pi.single 0 1) fun i => Fin.cons (α := fun _ => ℝ) 0 (A i)) := by
  have h1 : M * Mᵀ = 1 := (mem_orthogonalGroup_iff (Fin (n + 1)) ℝ).1 hM
  have h2 : Mᵀ * M = 1 := (mem_orthogonalGroup_iff' (Fin (n + 1)) ℝ).1 hM
  -- the other entries of row `0` vanish
  have hrow : ∀ j : Fin n, M 0 j.succ = 0 := by
    have h := congrFun (congrFun h1 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_succ] at h
    simp only [transpose_apply, h00, mul_one, one_apply_eq] at h
    have hsum : ∑ j : Fin n, M 0 j.succ * M 0 j.succ = 0 := by linarith
    intro j
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (M 0 j.succ)).1 hsum j
      (Finset.mem_univ j)
    exact mul_self_eq_zero.1 this
  -- the other entries of column `0` vanish
  have hcol : ∀ i : Fin n, M i.succ 0 = 0 := by
    have h := congrFun (congrFun h2 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_succ] at h
    simp only [transpose_apply, h00, mul_one, one_apply_eq] at h
    have hsum : ∑ i : Fin n, M i.succ 0 * M i.succ 0 = 0 := by linarith
    intro i
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (M i.succ 0)).1 hsum i
      (Finset.mem_univ i)
    exact mul_self_eq_zero.1 this
  have hform : M = Matrix.of (Fin.cons (α := fun _ => Fin (n + 1) → ℝ) (Pi.single 0 1)
      fun i => Fin.cons (α := fun _ => ℝ) 0 (M.submatrix Fin.succ Fin.succ i)) := by
    ext i j
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => simpa using h00
      | succ j => simpa [Fin.succ_ne_zero] using hrow j
    | succ i =>
      induction j using Fin.cases with
      | zero => simpa using hcol i
      | succ j => simp
  refine ⟨M.submatrix Fin.succ Fin.succ, ?_, hform⟩
  rw [mem_orthogonalGroup_iff]
  ext i j
  have h := congrFun (congrFun h1 i.succ) j.succ
  rw [Matrix.mul_apply, Fin.sum_univ_succ] at h
  simp only [transpose_apply, hcol, mul_zero, zero_add] at h
  rw [Matrix.mul_apply]
  simpa [Matrix.one_apply] using h

end Matrix
