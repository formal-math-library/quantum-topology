/-
Matrices that preserve the Lorentz form, their Wick rotation, and one-parameter groups of matrices.
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Separation.Lemmas

/-!
# Lorentz matrices and their Wick rotation

The Lorentz form on `ℝⁿ` is `η = diag(1, -1, …, -1)`, the coordinate of index `0` being time, and
`W = diag(i, 1, …, 1)`.  A real matrix `Λ` preserves the Lorentz form when `Λᵀ η Λ = η`; it is
orthochronous when moreover its entry in row and column `0` is positive.  The Wick rotation of a
matrix `A` is `W A W⁻¹`.

This file proves the facts on these matrices that the theory of symmetry types uses:

* the matrices that preserve the Lorentz form are closed under products and inverses, and so are
  the orthochronous ones (`LorentzMatrix.mul_apply_zero_pos`); they form a closed set;
* the Wick rotation of a matrix that preserves the Lorentz form is complex orthogonal
  (`LorentzMatrix.wick_conj_map_mul_transpose`);
* a complex matrix is determined by its one-parameter group (`LorentzMatrix.eq_of_exp_smul_eq`),
  and the one-parameter groups of skew-symmetric matrices, of matrices with real entries and of
  infinitesimal Lorentz matrices are computed.

The matrices `η` and `W` enter the statements as variables with a hypothesis that gives their
entries, so that the statements apply to any definition of these matrices.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace LorentzMatrix

section Form

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]

/-- If `η² = 1` and `Λᵀ η Λ = η`, then `Λ η Λᵀ = η`. -/
theorem mul_form_mul_transpose {η Λ : Matrix n n R} (hη : η * η = 1) (h : Λᵀ * η * Λ = η) :
    Λ * η * Λᵀ = η := by
  have h1 : (η * Λᵀ * η) * Λ = 1 := by
    calc (η * Λᵀ * η) * Λ = η * (Λᵀ * η * Λ) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h, hη]
  have h2 : Λ * (η * Λᵀ * η) = 1 := mul_eq_one_comm.mp h1
  calc Λ * η * Λᵀ = Λ * (η * Λᵀ * η) * η := by
        simp only [Matrix.mul_assoc]; rw [hη, Matrix.mul_one]
    _ = η := by rw [h2, Matrix.one_mul]

omit [DecidableEq n] in
/-- The matrices `Λ` with `Λᵀ η Λ = η` are closed under products. -/
theorem transpose_mul_form_mul_of_mul {η Λ Λ' : Matrix n n R} (h : Λᵀ * η * Λ = η)
    (h' : Λ'ᵀ * η * Λ' = η) : (Λ * Λ')ᵀ * η * (Λ * Λ') = η := by
  calc (Λ * Λ')ᵀ * η * (Λ * Λ') = Λ'ᵀ * (Λᵀ * η * Λ) * Λ' := by
        rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = η := by rw [h, h']

/-- If `η² = 1` and `Λᵀ η Λ = η`, then `η Λᵀ η` is a right inverse of `Λ`. -/
theorem mul_form_transpose_form {η Λ : Matrix n n R} (hη : η * η = 1) (h : Λᵀ * η * Λ = η) :
    Λ * (η * Λᵀ * η) = 1 := by
  have h1 : (η * Λᵀ * η) * Λ = 1 := by
    calc (η * Λᵀ * η) * Λ = η * (Λᵀ * η * Λ) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h, hη]
  exact mul_eq_one_comm.mp h1

/-- If `η` is symmetric with `η² = 1` and `Λᵀ η Λ = η`, then the inverse `η Λᵀ η` of `Λ` also
preserves `η`. -/
theorem transpose_mul_form_mul_of_inv {η Λ : Matrix n n R} (hη : η * η = 1) (hηt : ηᵀ = η)
    (h : Λᵀ * η * Λ = η) : (η * Λᵀ * η)ᵀ * η * (η * Λᵀ * η) = η := by
  have h2 := mul_form_mul_transpose hη h
  calc (η * Λᵀ * η)ᵀ * η * (η * Λᵀ * η) = η * (Λ * (η * η) * η * Λᵀ) * η := by
        simp only [transpose_mul, transpose_transpose, hηt, Matrix.mul_assoc]
    _ = η * (Λ * η * Λᵀ) * η := by rw [hη, Matrix.mul_one]
    _ = η := by rw [h2, hη, Matrix.one_mul]

end Form

section Lorentz

variable {n : ℕ} {η : Matrix (Fin n) (Fin n) ℝ}

/-- The Lorentz form `diag(1, -1, …, -1)` squares to `1`. -/
theorem form_mul_form (hη : η = diagonal fun i : Fin n => if (i : ℕ) = 0 then 1 else -1) :
    η * η = 1 := by
  subst hη
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  split_ifs <;> norm_num

/-- The Lorentz form `diag(1, -1, …, -1)` is symmetric. -/
theorem form_transpose (hη : η = diagonal fun i : Fin n => if (i : ℕ) = 0 then 1 else -1) :
    ηᵀ = η := by
  subst hη
  exact diagonal_transpose _

/-- The entry in row and column `0` of `A η B`, for the Lorentz form `η`. -/
theorem mul_form_mul_apply_zero (hη : η = diagonal fun i : Fin n => if (i : ℕ) = 0 then 1 else -1)
    (A B : Matrix (Fin n) (Fin n) ℝ) {i : Fin n} (hi : (i : ℕ) = 0) :
    (A * η * B) i i = A i i * B i i - ∑ k ∈ Finset.univ.erase i, A i k * B k i := by
  subst hη
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [mul_diagonal, hi, if_true, mul_one]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : (k : ℕ) ≠ 0 := fun h0 => (Finset.ne_of_mem_erase hk) (Fin.ext (h0.trans hi.symm))
  rw [if_neg hk']
  ring

/-- A matrix that preserves the Lorentz form has an entry of absolute value at least `1` in row
and column `0`. -/
theorem one_le_sq_apply_zero (hη : η = diagonal fun i : Fin n => if (i : ℕ) = 0 then 1 else -1)
    {Λ : Matrix (Fin n) (Fin n) ℝ} (h : Λᵀ * η * Λ = η) {i : Fin n} (hi : (i : ℕ) = 0) :
    1 ≤ Λ i i ^ 2 := by
  have h1 := mul_form_mul_apply_zero hη Λᵀ Λ hi
  rw [h] at h1
  have h2 : η i i = 1 := by subst hη; simp [hi]
  rw [h2] at h1
  simp only [transpose_apply] at h1
  have h3 : 0 ≤ ∑ k ∈ Finset.univ.erase i, Λ k i * Λ k i :=
    Finset.sum_nonneg fun k _ => mul_self_nonneg _
  nlinarith

/-- For two matrices that preserve the Lorentz form, the entry in row and column `0` of the
product has the sign of the product of the two entries in row and column `0`. -/
theorem mul_apply_zero_pos (hη : η = diagonal fun i : Fin n => if (i : ℕ) = 0 then 1 else -1)
    {Λ Λ' : Matrix (Fin n) (Fin n) ℝ} (h : Λᵀ * η * Λ = η) (h' : Λ'ᵀ * η * Λ' = η)
    {i : Fin n} (hi : (i : ℕ) = 0) (hpos : 0 < Λ i i * Λ' i i) : 0 < (Λ * Λ') i i := by
  have hη2 := form_mul_form hη
  have hi2 : η i i = 1 := by subst hη; simp [hi]
  have h1 := mul_form_mul_apply_zero hη Λ Λᵀ hi
  rw [mul_form_mul_transpose hη2 h, hi2] at h1
  have h2 := mul_form_mul_apply_zero hη Λ'ᵀ Λ' hi
  rw [h', hi2] at h2
  simp only [transpose_apply] at h1 h2
  have h3 : (Λ * Λ') i i = Λ i i * Λ' i i + ∑ k ∈ Finset.univ.erase i, Λ i k * Λ' k i := by
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase i) (fun k => Λ i k)
    (fun k => Λ' k i)
  have hA : ∑ k ∈ Finset.univ.erase i, Λ i k ^ 2 = Λ i i ^ 2 - 1 := by
    have : ∑ k ∈ Finset.univ.erase i, Λ i k ^ 2 = ∑ k ∈ Finset.univ.erase i, Λ i k * Λ i k :=
      Finset.sum_congr rfl fun k _ => sq _
    rw [this]; linarith
  have hB : ∑ k ∈ Finset.univ.erase i, Λ' k i ^ 2 = Λ' i i ^ 2 - 1 := by
    have : ∑ k ∈ Finset.univ.erase i, Λ' k i ^ 2 = ∑ k ∈ Finset.univ.erase i, Λ' k i * Λ' k i :=
      Finset.sum_congr rfl fun k _ => sq _
    rw [this]; linarith
  rw [hA, hB] at hcs
  rw [h3]
  have ha := one_le_sq_apply_zero hη h hi
  have hb := one_le_sq_apply_zero hη h' hi
  by_contra hneg
  rw [not_lt] at hneg
  nlinarith


/-- The matrices that preserve the Lorentz form and have a positive entry in row and column `0`
form a closed set: that entry is at least `1`. -/
theorem isClosed_orthochronous (hη : η = diagonal fun i : Fin n => if (i : ℕ) = 0 then 1 else -1) :
    IsClosed {Λ : Matrix (Fin n) (Fin n) ℝ |
      Λᵀ * η * Λ = η ∧ ∀ i : Fin n, (i : ℕ) = 0 → 0 < Λ i i} := by
  have hset : {Λ : Matrix (Fin n) (Fin n) ℝ |
      Λᵀ * η * Λ = η ∧ ∀ i : Fin n, (i : ℕ) = 0 → 0 < Λ i i} =
      {Λ | Λᵀ * η * Λ = η} ∩ ⋂ i : Fin n, ⋂ (_ : (i : ℕ) = 0), {Λ | 1 ≤ Λ i i} := by
    ext Λ
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨h, hpos⟩
      refine ⟨h, fun i hi => ?_⟩
      have h1 := one_le_sq_apply_zero hη h hi
      nlinarith [hpos i hi]
    · rintro ⟨h, h1⟩
      exact ⟨h, fun i hi => lt_of_lt_of_le one_pos (h1 i hi)⟩
  rw [hset]
  refine (isClosed_eq ?_ continuous_const).inter (isClosed_iInter fun i => isClosed_iInter
    fun _ => isClosed_le continuous_const (continuous_id.matrix_elem i i))
  exact (continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_id

end Lorentz

section Wick

variable {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ} {η : Matrix (Fin n) (Fin n) ℝ}

/-- The matrix `diag(-i, 1, …, 1)` is a right inverse of `W = diag(i, 1, …, 1)`. -/
theorem wick_mul_diagonal
    (hW : W = diagonal fun i : Fin n => if (i : ℕ) = 0 then Complex.I else 1) :
    W * (diagonal fun i : Fin n => if (i : ℕ) = 0 then -Complex.I else 1) = 1 := by
  subst hW
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  split_ifs <;> simp

/-- The inverse of `W = diag(i, 1, …, 1)` is `diag(-i, 1, …, 1)`. -/
theorem wick_inv (hW : W = diagonal fun i : Fin n => if (i : ℕ) = 0 then Complex.I else 1) :
    W⁻¹ = diagonal fun i : Fin n => if (i : ℕ) = 0 then -Complex.I else 1 :=
  inv_eq_right_inv (wick_mul_diagonal hW)

/-- The matrix `W = diag(i, 1, …, 1)` is invertible. -/
theorem isUnit_wick (hW : W = diagonal fun i : Fin n => if (i : ℕ) = 0 then Complex.I else 1) :
    IsUnit W :=
  IsUnit.of_mul_eq_one _ (wick_mul_diagonal hW)

/-- `W W⁻¹ = 1` for `W = diag(i, 1, …, 1)`. -/
theorem wick_mul_inv (hW : W = diagonal fun i : Fin n => if (i : ℕ) = 0 then Complex.I else 1) :
    W * W⁻¹ = 1 := by
  rw [wick_inv hW]; exact wick_mul_diagonal hW

/-- `W⁻¹ W = 1` for `W = diag(i, 1, …, 1)`. -/
theorem wick_inv_mul (hW : W = diagonal fun i : Fin n => if (i : ℕ) = 0 then Complex.I else 1) :
    W⁻¹ * W = 1 :=
  mul_eq_one_comm.mp (wick_mul_inv hW)

/-- The matrix `W = diag(i, 1, …, 1)` is symmetric. -/
theorem wick_transpose (hW : W = diagonal fun i : Fin n => if (i : ℕ) = 0 then Complex.I else 1) :
    Wᵀ = W := by
  subst hW; exact diagonal_transpose _

/-- The inverse of `W = diag(i, 1, …, 1)` is symmetric. -/
theorem wick_inv_transpose
    (hW : W = diagonal fun i : Fin n => if (i : ℕ) = 0 then Complex.I else 1) :
    (W⁻¹)ᵀ = W⁻¹ := by
  rw [wick_inv hW]; exact diagonal_transpose _

/-- `W² = -η` for `W = diag(i, 1, …, 1)` and the Lorentz form `η = diag(1, -1, …, -1)`. -/
theorem wick_mul_wick (hW : W = diagonal fun i : Fin n => if (i : ℕ) = 0 then Complex.I else 1)
    (hη : η = diagonal fun i : Fin n => if (i : ℕ) = 0 then 1 else -1) :
    W * W = -η.map (algebraMap ℝ ℂ) := by
  subst hW hη
  rw [diagonal_mul_diagonal, diagonal_map (map_zero _), diagonal_neg]
  congr 1
  funext i
  split_ifs <;> simp

/-- `W⁻² = -η` for `W = diag(i, 1, …, 1)` and the Lorentz form `η = diag(1, -1, …, -1)`. -/
theorem wick_inv_mul_wick_inv
    (hW : W = diagonal fun i : Fin n => if (i : ℕ) = 0 then Complex.I else 1)
    (hη : η = diagonal fun i : Fin n => if (i : ℕ) = 0 then 1 else -1) :
    W⁻¹ * W⁻¹ = -η.map (algebraMap ℝ ℂ) := by
  rw [wick_inv hW]
  subst hη
  rw [diagonal_mul_diagonal, diagonal_map (map_zero _), diagonal_neg]
  congr 1
  funext i
  split_ifs <;> simp

/-- `W η W = -1` for `W = diag(i, 1, …, 1)` and the Lorentz form `η = diag(1, -1, …, -1)`. -/
theorem wick_mul_form_mul_wick
    (hW : W = diagonal fun i : Fin n => if (i : ℕ) = 0 then Complex.I else 1)
    (hη : η = diagonal fun i : Fin n => if (i : ℕ) = 0 then 1 else -1) :
    W * η.map (algebraMap ℝ ℂ) * W = -1 := by
  subst hW hη
  rw [diagonal_map (map_zero _), diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one,
    diagonal_neg]
  congr 1
  funext i
  split_ifs <;> simp

/-- The complexification of the Lorentz form squares to `1`. -/
theorem form_map_mul_form_map
    (hη : η = diagonal fun i : Fin n => if (i : ℕ) = 0 then 1 else -1) :
    η.map (algebraMap ℝ ℂ) * η.map (algebraMap ℝ ℂ) = 1 := by
  subst hη
  rw [diagonal_map (map_zero _), diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  split_ifs <;> simp

/-- The Wick rotation `W A W⁻¹` is multiplicative in `A`. -/
theorem wick_conj_mul (hW : W = diagonal fun i : Fin n => if (i : ℕ) = 0 then Complex.I else 1)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    W * (A * B) * W⁻¹ = W * A * W⁻¹ * (W * B * W⁻¹) := by
  calc W * (A * B) * W⁻¹ = W * A * (W⁻¹ * W) * B * W⁻¹ := by
        rw [wick_inv_mul hW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = W * A * W⁻¹ * (W * B * W⁻¹) := by simp only [Matrix.mul_assoc]

/-- The Wick rotation `A ↦ W A W⁻¹` is injective. -/
theorem wick_conj_injective
    (hW : W = diagonal fun i : Fin n => if (i : ℕ) = 0 then Complex.I else 1)
    {A B : Matrix (Fin n) (Fin n) ℂ} (h : W * A * W⁻¹ = W * B * W⁻¹) : A = B := by
  have h1 : W⁻¹ * (W * A * W⁻¹) * W = W⁻¹ * (W * B * W⁻¹) * W := by rw [h]
  have h2 : ∀ C : Matrix (Fin n) (Fin n) ℂ, W⁻¹ * (W * C * W⁻¹) * W = C := fun C => by
    calc W⁻¹ * (W * C * W⁻¹) * W = (W⁻¹ * W) * C * (W⁻¹ * W) := by
          simp only [Matrix.mul_assoc]
      _ = C := by rw [wick_inv_mul hW, Matrix.one_mul, Matrix.mul_one]
  rwa [h2, h2] at h1

/-- The Wick rotation of a matrix is complex orthogonal exactly when the matrix preserves the
Lorentz form, in the form `A η Aᵀ = η`. -/
theorem wick_conj_mul_transpose
    (hW : W = diagonal fun i : Fin n => if (i : ℕ) = 0 then Complex.I else 1)
    (hη : η = diagonal fun i : Fin n => if (i : ℕ) = 0 then 1 else -1)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (W * A * W⁻¹) * (W * A * W⁻¹)ᵀ = -(W * (A * η.map (algebraMap ℝ ℂ) * Aᵀ) * W) := by
  rw [transpose_mul, transpose_mul, wick_transpose hW, wick_inv_transpose hW]
  calc W * A * W⁻¹ * (W⁻¹ * (Aᵀ * W)) = W * A * (W⁻¹ * W⁻¹) * Aᵀ * W := by
        simp only [Matrix.mul_assoc]
    _ = -(W * (A * η.map (algebraMap ℝ ℂ) * Aᵀ) * W) := by
        rw [wick_inv_mul_wick_inv hW hη]
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

/-- The Wick rotation of a real matrix that preserves the Lorentz form is complex orthogonal. -/
theorem wick_conj_map_mul_transpose
    (hW : W = diagonal fun i : Fin n => if (i : ℕ) = 0 then Complex.I else 1)
    (hη : η = diagonal fun i : Fin n => if (i : ℕ) = 0 then 1 else -1)
    {Λ : Matrix (Fin n) (Fin n) ℝ} (h : Λ * η * Λᵀ = η) :
    (W * Λ.map (algebraMap ℝ ℂ) * W⁻¹) * (W * Λ.map (algebraMap ℝ ℂ) * W⁻¹)ᵀ = 1 := by
  rw [wick_conj_mul_transpose hW hη, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, h,
    wick_mul_form_mul_wick hW hη, neg_neg]

/-- A Wick rotation `W Z W⁻¹` is skew-symmetric exactly when `Zᵀ = -η Z η`. -/
theorem wick_conj_transpose_eq_neg_iff
    (hW : W = diagonal fun i : Fin n => if (i : ℕ) = 0 then Complex.I else 1)
    (hη : η = diagonal fun i : Fin n => if (i : ℕ) = 0 then 1 else -1)
    (Z : Matrix (Fin n) (Fin n) ℂ) :
    (W * Z * W⁻¹)ᵀ = -(W * Z * W⁻¹) ↔
      Zᵀ = -(η.map (algebraMap ℝ ℂ) * Z * η.map (algebraMap ℝ ℂ)) := by
  rw [transpose_mul, transpose_mul, wick_transpose hW, wick_inv_transpose hW]
  constructor
  · intro h
    have h1 : W * (W⁻¹ * (Zᵀ * W)) * W⁻¹ = W * (-(W * Z * W⁻¹)) * W⁻¹ := by rw [h]
    have h2 : W * (W⁻¹ * (Zᵀ * W)) * W⁻¹ = Zᵀ := by
      calc W * (W⁻¹ * (Zᵀ * W)) * W⁻¹ = (W * W⁻¹) * Zᵀ * (W * W⁻¹) := by
            simp only [Matrix.mul_assoc]
        _ = Zᵀ := by rw [wick_mul_inv hW, Matrix.one_mul, Matrix.mul_one]
    have h3 : W * (-(W * Z * W⁻¹)) * W⁻¹ =
        -(η.map (algebraMap ℝ ℂ) * Z * η.map (algebraMap ℝ ℂ)) := by
      calc W * (-(W * Z * W⁻¹)) * W⁻¹ = -((W * W) * Z * (W⁻¹ * W⁻¹)) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = -(η.map (algebraMap ℝ ℂ) * Z * η.map (algebraMap ℝ ℂ)) := by
            rw [wick_mul_wick hW hη, wick_inv_mul_wick_inv hW hη]
            simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    rw [← h2, h1, h3]
  · intro h
    rw [h]
    calc W⁻¹ * (-(η.map (algebraMap ℝ ℂ) * Z * η.map (algebraMap ℝ ℂ)) * W)
        = -(W⁻¹ * (-(W * W)) * Z * (-(W⁻¹ * W⁻¹)) * W) := by
          rw [wick_mul_wick hW hη, wick_inv_mul_wick_inv hW hη]
          simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      _ = -((W⁻¹ * W) * W * Z * W⁻¹ * (W⁻¹ * W)) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      _ = -(W * Z * W⁻¹) := by rw [wick_inv_mul hW, Matrix.one_mul, Matrix.mul_one]

end Wick

section Exp

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Two complex matrices with the same one-parameter group are equal. -/
theorem eq_of_exp_smul_eq {X Y : Matrix n n ℂ}
    (h : ∀ t : ℝ, NormedSpace.exp (t • X) = NormedSpace.exp (t • Y)) : X = Y := by
  have hX : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
  have hY : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • Y)) Y 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) Y (0 : ℝ)
  have hfun : (fun t : ℝ => NormedSpace.exp (t • X)) = fun t : ℝ => NormedSpace.exp (t • Y) :=
    funext h
  rw [hfun] at hX
  exact hX.unique hY

/-- A one-parameter group of complex matrices with values in a finite set is trivial: the Lie
algebra of a finite group of matrices is zero. -/
theorem eq_zero_of_exp_smul_mem_finite {X : Matrix n n ℂ} {F : Set (Matrix n n ℂ)}
    (hF : F.Finite) (h : ∀ t : ℝ, NormedSpace.exp (t • X) ∈ F) : X = 0 := by
  have hc : Continuous fun t : ℝ => NormedSpace.exp (t • X) :=
    continuous_iff_continuousAt.2 fun t =>
      (hasDerivAt_exp_smul_const (𝕂 := ℝ) X t).continuousAt
  have hsub : Set.range (fun t : ℝ => NormedSpace.exp (t • X)) ⊆ F := by
    rintro _ ⟨t, rfl⟩
    exact h t
  have hss := Set.Countable.isTotallyDisconnected hF.countable _ hsub (isPreconnected_range hc)
  refine eq_of_exp_smul_eq fun t => ?_
  have h0 : NormedSpace.exp (t • X) = NormedSpace.exp ((0 : ℝ) • X) := hss ⟨t, rfl⟩ ⟨0, rfl⟩
  rw [h0, zero_smul, smul_zero]

/-- The exponential of complex matrices commutes with the complex conjugation of the entries. -/
theorem exp_map_conj (A : Matrix n n ℂ) :
    (NormedSpace.exp A).map (starRingEnd ℂ) = NormedSpace.exp (A.map (starRingEnd ℂ)) := by
  have h1 : ∀ B : Matrix n n ℂ, B.map (starRingEnd ℂ) = Bᴴᵀ := fun B => by
    ext i j; simp [conjTranspose_apply]
  rw [h1, h1, Matrix.exp_transpose, Matrix.exp_conjTranspose]

/-- The exponential of a matrix is the square of the exponential of its half. -/
theorem exp_smul_eq_mul_self (X : Matrix n n ℂ) (t : ℝ) :
    NormedSpace.exp (t • X) = NormedSpace.exp ((t / 2) • X) * NormedSpace.exp ((t / 2) • X) := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul, add_halves]

/-- The exponential of `-A` is a left inverse of the exponential of `A`. -/
theorem exp_neg_mul_exp (A : Matrix n n ℂ) : NormedSpace.exp (-A) * NormedSpace.exp A = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_left, neg_add_cancel,
    NormedSpace.exp_zero]

/-- The exponential of `-A` is a right inverse of the exponential of `A`. -/
theorem exp_mul_exp_neg (A : Matrix n n ℂ) : NormedSpace.exp A * NormedSpace.exp (-A) = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_right, add_neg_cancel,
    NormedSpace.exp_zero]

/-- The one-parameter group of a skew-symmetric complex matrix consists of complex orthogonal
matrices. -/
theorem exp_smul_mul_transpose {X : Matrix n n ℂ} (hX : Xᵀ = -X) (t : ℝ) :
    NormedSpace.exp (t • X) * (NormedSpace.exp (t • X))ᵀ = 1 := by
  rw [← Matrix.exp_transpose, transpose_smul, hX, smul_neg]
  exact exp_mul_exp_neg _

/-- A complex matrix whose one-parameter group consists of complex orthogonal matrices is
skew-symmetric. -/
theorem transpose_eq_neg_of_exp {X : Matrix n n ℂ}
    (hX : ∀ t : ℝ, NormedSpace.exp (t • X) * (NormedSpace.exp (t • X))ᵀ = 1) : Xᵀ = -X := by
  refine eq_of_exp_smul_eq fun t => ?_
  have h1 := hX t
  rw [← Matrix.exp_transpose, transpose_smul] at h1
  have h2 := exp_mul_exp_neg (t • X)
  rw [← smul_neg] at h2
  exact (Matrix.isUnit_exp (t • X)).mul_right_injective (h1.trans h2.symm)

/-- Conjugation by an invertible matrix commutes with one-parameter groups. -/
theorem exp_smul_conj {U : Matrix n n ℂ} (hU : IsUnit U) (Z : Matrix n n ℂ) (t : ℝ) :
    NormedSpace.exp (t • (U * Z * U⁻¹)) = U * NormedSpace.exp (t • Z) * U⁻¹ := by
  rw [← Matrix.exp_conj U _ hU, Matrix.mul_smul, Matrix.smul_mul]

/-- If `η² = 1` and `Zᵀ = -η Z η`, then the one-parameter group of `Z` preserves the form
`η`. -/
theorem exp_smul_transpose_mul_form {η Z : Matrix n n ℂ} (hη : η * η = 1)
    (hZ : Zᵀ = -(η * Z * η)) (t : ℝ) :
    (NormedSpace.exp (t • Z))ᵀ * η * NormedSpace.exp (t • Z) = η := by
  have hU : IsUnit η := IsUnit.of_mul_eq_one _ hη
  have hinv : η⁻¹ = η := inv_eq_right_inv hη
  have h1 : (NormedSpace.exp (t • Z))ᵀ = η * NormedSpace.exp (t • (-Z)) * η := by
    rw [← Matrix.exp_transpose, transpose_smul, hZ]
    have := exp_smul_conj hU (-Z) t
    rw [hinv] at this
    rw [← this]
    congr 2
    simp only [Matrix.mul_neg, Matrix.neg_mul]
  calc (NormedSpace.exp (t • Z))ᵀ * η * NormedSpace.exp (t • Z)
      = η * NormedSpace.exp (t • (-Z)) * (η * η) * NormedSpace.exp (t • Z) := by
        rw [h1]; simp only [Matrix.mul_assoc]
    _ = η * (NormedSpace.exp (-(t • Z)) * NormedSpace.exp (t • Z)) := by
        rw [hη, Matrix.mul_one, smul_neg, Matrix.mul_assoc]
    _ = η := by rw [exp_neg_mul_exp, Matrix.mul_one]

/-- A complex matrix whose one-parameter group consists of matrices with real entries has real
entries. -/
theorem map_conj_eq_of_exp {X : Matrix n n ℂ}
    (hX : ∀ t : ℝ, (NormedSpace.exp (t • X)).map (starRingEnd ℂ) = NormedSpace.exp (t • X)) :
    X.map (starRingEnd ℂ) = X := by
  refine eq_of_exp_smul_eq fun t => ?_
  rw [← hX t, exp_map_conj]
  congr 1
  ext i j
  simp [Matrix.smul_apply]

/-- The one-parameter group of a complex matrix with real entries consists of matrices with real
entries. -/
theorem exp_smul_map_conj {X : Matrix n n ℂ} (hX : X.map (starRingEnd ℂ) = X) (t : ℝ) :
    (NormedSpace.exp (t • X)).map (starRingEnd ℂ) = NormedSpace.exp (t • X) := by
  rw [exp_map_conj]
  congr 1
  conv_rhs => rw [← hX]
  ext i j
  simp [Matrix.smul_apply]

end Exp

section Real

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
/-- A complex matrix that is fixed by the conjugation of the entries is the complexification of
its real part. -/
theorem map_ofReal_map_re {M : Matrix n n ℂ} (h : M.map (starRingEnd ℂ) = M) :
    (M.map Complex.re).map (algebraMap ℝ ℂ) = M := by
  ext i j
  have hij := congrFun (congrFun h i) j
  simp only [Matrix.map_apply] at hij ⊢
  exact Complex.conj_eq_iff_re.mp hij

omit [Fintype n] [DecidableEq n] in
/-- The complexification of a real matrix is fixed by the conjugation of the entries. -/
theorem map_conj_map_ofReal (A : Matrix n n ℝ) :
    (A.map (algebraMap ℝ ℂ)).map (starRingEnd ℂ) = A.map (algebraMap ℝ ℂ) := by
  ext i j
  simp

omit [Fintype n] [DecidableEq n] in
/-- A complex matrix `X` such that `X` and `i X` have real entries is zero. -/
theorem eq_zero_of_map_conj {X : Matrix n n ℂ} (h : X.map (starRingEnd ℂ) = X)
    (h' : (Complex.I • X).map (starRingEnd ℂ) = Complex.I • X) : X = 0 := by
  ext i j
  have hij := congrFun (congrFun h i) j
  have hij' := congrFun (congrFun h' i) j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, Complex.conj_I] at hij hij'
  have h2 : (2 * Complex.I) * X i j = 0 := by
    linear_combination (-1 : ℂ) * hij' - Complex.I * hij
  simpa using h2

omit [Fintype n] [DecidableEq n] in
/-- In a set of complex matrices that is stable under complex linear combinations and under the
conjugation of the entries, every matrix is `Z₁ + i Z₂` for two matrices `Z₁` and `Z₂` of the set
with real entries. -/
theorem exists_real_add_I_smul_real {P : Set (Matrix n n ℂ)}
    (hlin : ∀ (a b : ℂ) (X Y : Matrix n n ℂ), X ∈ P → Y ∈ P → a • X + b • Y ∈ P)
    (hconj : ∀ X ∈ P, X.map (starRingEnd ℂ) ∈ P) {Z : Matrix n n ℂ} (hZ : Z ∈ P) :
    ∃ Z₁ ∈ P, ∃ Z₂ ∈ P, Z₁.map (starRingEnd ℂ) = Z₁ ∧ Z₂.map (starRingEnd ℂ) = Z₂ ∧
      Z = Z₁ + Complex.I • Z₂ := by
  refine ⟨(1 / 2 : ℂ) • Z + (1 / 2 : ℂ) • Z.map (starRingEnd ℂ),
    hlin _ _ _ _ hZ (hconj Z hZ),
    (-Complex.I / 2 : ℂ) • Z + (Complex.I / 2 : ℂ) • Z.map (starRingEnd ℂ),
    hlin _ _ _ _ hZ (hconj Z hZ), ?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul,
      Complex.conj_conj, map_div₀, map_one, map_ofNat]
    ring
  · ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul,
      Complex.conj_conj, map_div₀, map_neg, Complex.conj_I, map_ofNat]
    ring
  · ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination ((1 / 2 : ℂ) * Z i j - (1 / 2 : ℂ) * (starRingEnd ℂ) (Z i j)) *
      Complex.I_mul_I

/-- Conjugation by the inverse of an invertible matrix commutes with one-parameter groups. -/
theorem exp_smul_conj' {U : Matrix n n ℂ} (hU : IsUnit U) (Z : Matrix n n ℂ) (t : ℝ) :
    NormedSpace.exp (t • (U⁻¹ * Z * U)) = U⁻¹ * NormedSpace.exp (t • Z) * U := by
  rw [← Matrix.exp_conj' U _ hU, Matrix.mul_smul, Matrix.smul_mul]

/-- The one-parameter group of a skew-symmetric matrix with real entries consists of the
complexifications of special orthogonal matrices. -/
theorem exists_mem_specialOrthogonalGroup_of_exp {X : Matrix n n ℂ} (hX : Xᵀ = -X)
    (hXr : X.map (starRingEnd ℂ) = X) (t : ℝ) :
    ∃ A ∈ specialOrthogonalGroup n ℝ,
      A.map (algebraMap ℝ ℂ) = NormedSpace.exp (t • X) := by
  have hM := map_ofReal_map_re (exp_smul_map_conj hXr t)
  have hinj : ∀ B C : Matrix n n ℝ, B.map (algebraMap ℝ ℂ) = C.map (algebraMap ℝ ℂ) → B = C :=
    fun B C h => Matrix.map_injective (algebraMap ℝ ℂ).injective h
  refine ⟨Matrix.map (NormedSpace.exp (t • X)) Complex.re, ?_, hM⟩
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  constructor
  · refine hinj _ _ ?_
    rw [Matrix.map_mul, transpose_map, hM, Matrix.map_one _ (map_zero _) (map_one _)]
    exact exp_smul_mul_transpose hX t
  · have h1 : (algebraMap ℝ ℂ) (Matrix.map (NormedSpace.exp (t • X)) Complex.re).det = 1 := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hM, exp_smul_eq_mul_self, det_mul]
      have h2 := congrArg det (exp_smul_mul_transpose hX (t / 2))
      rw [det_mul, det_transpose, det_one] at h2
      exact h2
    exact (algebraMap ℝ ℂ).injective (by rw [h1, map_one])

end Real

section OneParameter

variable {n : ℕ} {η : Matrix (Fin n) (Fin n) ℝ}

/-- The one-parameter group of a complex matrix `Z` with real entries and `Zᵀ = -η Z η` consists
of the complexifications of orthochronous Lorentz matrices. -/
theorem exists_orthochronous_of_exp
    (hη : η = diagonal fun i : Fin n => if (i : ℕ) = 0 then 1 else -1)
    {Z : Matrix (Fin n) (Fin n) ℂ} (hZr : Z.map (starRingEnd ℂ) = Z)
    (hZ : Zᵀ = -(η.map (algebraMap ℝ ℂ) * Z * η.map (algebraMap ℝ ℂ))) (t : ℝ) :
    ∃ Λ : Matrix (Fin n) (Fin n) ℝ, (Λᵀ * η * Λ = η ∧ ∀ i : Fin n, (i : ℕ) = 0 → 0 < Λ i i) ∧
      Λ.map (algebraMap ℝ ℂ) = NormedSpace.exp (t • Z) := by
  have hinj : ∀ B C : Matrix (Fin n) (Fin n) ℝ,
      B.map (algebraMap ℝ ℂ) = C.map (algebraMap ℝ ℂ) → B = C :=
    fun B C h => Matrix.map_injective (algebraMap ℝ ℂ).injective h
  have hηc := form_map_mul_form_map hη
  have hlor : ∀ s : ℝ, (Matrix.map (NormedSpace.exp (s • Z)) Complex.re)ᵀ * η *
      Matrix.map (NormedSpace.exp (s • Z)) Complex.re = η := by
    intro s
    refine hinj _ _ ?_
    rw [Matrix.map_mul, Matrix.map_mul, transpose_map,
      map_ofReal_map_re (exp_smul_map_conj hZr s)]
    exact exp_smul_transpose_mul_form hηc hZ s
  refine ⟨Matrix.map (NormedSpace.exp (t • Z)) Complex.re, ⟨hlor t, fun i hi => ?_⟩,
    map_ofReal_map_re (exp_smul_map_conj hZr t)⟩
  have hsq : Matrix.map (NormedSpace.exp (t • Z)) Complex.re =
      Matrix.map (NormedSpace.exp ((t / 2) • Z)) Complex.re *
        Matrix.map (NormedSpace.exp ((t / 2) • Z)) Complex.re := by
    refine hinj _ _ ?_
    rw [Matrix.map_mul, map_ofReal_map_re (exp_smul_map_conj hZr t),
      map_ofReal_map_re (exp_smul_map_conj hZr (t / 2))]
    exact exp_smul_eq_mul_self Z t
  rw [hsq]
  have h1 := one_le_sq_apply_zero hη (hlor (t / 2)) hi
  refine mul_apply_zero_pos hη (hlor (t / 2)) (hlor (t / 2)) hi ?_
  have hne : (Matrix.map (NormedSpace.exp ((t / 2) • Z)) Complex.re) i i ≠ 0 := by
    intro h0
    rw [h0] at h1
    norm_num at h1
  exact mul_self_pos.mpr hne

end OneParameter

end LorentzMatrix
