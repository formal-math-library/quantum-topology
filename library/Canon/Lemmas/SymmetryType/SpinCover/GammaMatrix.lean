/-
Recursive gamma matrices: a real matrix representation of the Clifford relations.
-/
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Matrix

/-!
# Gamma matrices

Symmetric real matrices `gammaMatrix m u` of size `2 ^ m`, linear in `u`, with square `u ⬝ u`,
and a symmetric involution `gradingMatrix m` that anticommutes with all of them.  A vector whose
new first coordinate is zero acts in size `2 ^ (m + 1)` as two copies of its matrix in size `2 ^ m`.
-/

noncomputable section

namespace Matrix

/-- The indices of two copies of a space of size `2 ^ m`. -/
def doublingEquiv (m : ℕ) : Fin (2 ^ m) ⊕ Fin (2 ^ m) ≃ Fin (2 ^ (m + 1)) :=
  finSumFinEquiv.trans (finCongr (by rw [pow_succ]; ring))

/-- A block matrix of size `2 ^ (m + 1)` from four blocks of size `2 ^ m`. -/
def quadBlock {m : ℕ} (a b c d : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ) :
    Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) ℝ :=
  (fromBlocks a b c d).submatrix (doublingEquiv m).symm (doublingEquiv m).symm

section quadBlock

variable {m : ℕ} (a b c d a' b' c' d' : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ)

theorem quadBlock_mul : quadBlock a b c d * quadBlock a' b' c' d' =
    quadBlock (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by
  rw [quadBlock, quadBlock, submatrix_mul_equiv, fromBlocks_multiply, quadBlock]

theorem quadBlock_one : quadBlock (m := m) 1 0 0 1 = 1 := by
  rw [quadBlock, fromBlocks_one, submatrix_one_equiv]

theorem quadBlock_add : quadBlock a b c d + quadBlock a' b' c' d' =
    quadBlock (a + a') (b + b') (c + c') (d + d') := by
  rw [quadBlock, quadBlock, quadBlock, ← fromBlocks_add, submatrix_add]
  rfl

theorem smul_quadBlock (r : ℝ) :
    r • quadBlock a b c d = quadBlock (r • a) (r • b) (r • c) (r • d) := by
  rw [quadBlock, quadBlock, ← fromBlocks_smul, submatrix_smul]
  rfl

theorem transpose_quadBlock : (quadBlock a b c d)ᵀ = quadBlock aᵀ cᵀ bᵀ dᵀ := by
  rw [quadBlock, transpose_submatrix, fromBlocks_transpose, quadBlock]

theorem neg_quadBlock : -quadBlock a b c d = quadBlock (-a) (-b) (-c) (-d) := by
  rw [quadBlock, quadBlock, ← fromBlocks_neg, submatrix_neg]
  rfl

end quadBlock

/-- Two copies of a matrix of size `2 ^ m`. -/
def doubled {m : ℕ} (a : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ) :
    Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) ℝ :=
  quadBlock a 0 0 a

theorem doubled_mul {m : ℕ} (a b : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ) :
    doubled (a * b) = doubled a * doubled b := by
  simp [doubled, quadBlock_mul]

theorem doubled_one (m : ℕ) : doubled (m := m) 1 = 1 := quadBlock_one

theorem transpose_doubled {m : ℕ} (a : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ) :
    (doubled a)ᵀ = doubled aᵀ := by simp [doubled, transpose_quadBlock]

theorem doubled_neg_one (m : ℕ) : doubled (m := m) (-1) = -1 := by
  rw [← neg_one_smul ℝ (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ), doubled,
    ← smul_zero (-1 : ℝ), ← smul_quadBlock, quadBlock_one, neg_one_smul]

/-- The grading involution of the gamma matrices of size `2 ^ m`. -/
def gradingMatrix : ∀ m : ℕ, Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ
  | 0 => 1
  | m + 1 => quadBlock (gradingMatrix m) 0 0 (-gradingMatrix m)

/-- The gamma matrix of a vector: the first coordinate exchanges the two halves through the
grading of the remaining coordinates, which act on each half. -/
def gammaMatrix : ∀ m : ℕ, (Fin m → ℝ) → Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ
  | 0, _ => 0
  | m + 1, u => quadBlock (gammaMatrix m (Fin.tail u)) (u 0 • gradingMatrix m)
      (u 0 • gradingMatrix m) (gammaMatrix m (Fin.tail u))

theorem transpose_gradingMatrix : ∀ m : ℕ, (gradingMatrix m)ᵀ = gradingMatrix m
  | 0 => transpose_one
  | m + 1 => by simp [gradingMatrix, transpose_quadBlock, transpose_gradingMatrix m]

theorem gradingMatrix_mul_self : ∀ m : ℕ, gradingMatrix m * gradingMatrix m = 1
  | 0 => one_mul _
  | m + 1 => by simp [gradingMatrix, quadBlock_mul, gradingMatrix_mul_self m, quadBlock_one]

theorem transpose_gammaMatrix : ∀ (m : ℕ) (u : Fin m → ℝ), (gammaMatrix m u)ᵀ = gammaMatrix m u
  | 0, _ => transpose_zero
  | m + 1, u => by
    simp [gammaMatrix, transpose_quadBlock, transpose_gammaMatrix m, transpose_gradingMatrix]

/-- The grading anticommutes with the gamma matrices. -/
theorem gradingMatrix_mul_gammaMatrix : ∀ (m : ℕ) (u : Fin m → ℝ),
    gradingMatrix m * gammaMatrix m u = -(gammaMatrix m u * gradingMatrix m)
  | 0, _ => by simp [gammaMatrix]
  | m + 1, u => by
    have ih := gradingMatrix_mul_gammaMatrix m (Fin.tail u)
    simp [gammaMatrix, gradingMatrix, quadBlock_mul, neg_quadBlock, ih]

/-- The square of a gamma matrix. -/
theorem gammaMatrix_mul_self : ∀ (m : ℕ) (u : Fin m → ℝ),
    gammaMatrix m u * gammaMatrix m u = (u ⬝ᵥ u) • 1
  | 0, u => by simp [gammaMatrix]
  | m + 1, u => by
    have ih := gammaMatrix_mul_self m (Fin.tail u)
    have hc := gradingMatrix_mul_gammaMatrix m (Fin.tail u)
    have hd : u ⬝ᵥ u = Fin.tail u ⬝ᵥ Fin.tail u + u 0 * u 0 := by
      simp [dotProduct, Fin.sum_univ_succ, Fin.tail, add_comm]
    rw [gammaMatrix, quadBlock_mul, ← quadBlock_one, smul_quadBlock]
    simp only [ih, smul_mul_assoc, mul_smul_comm, gradingMatrix_mul_self, smul_zero, hc, smul_neg,
      add_neg_cancel, neg_add_cancel, hd, smul_smul, add_smul]
    congr 1; abel

theorem gammaMatrix_add : ∀ (m : ℕ) (u v : Fin m → ℝ),
    gammaMatrix m (u + v) = gammaMatrix m u + gammaMatrix m v
  | 0, _, _ => (add_zero _).symm
  | m + 1, u, v => by
    rw [gammaMatrix, gammaMatrix, gammaMatrix, quadBlock_add, ← gammaMatrix_add m, ← add_smul]
    rfl

theorem gammaMatrix_smul : ∀ (m : ℕ) (r : ℝ) (u : Fin m → ℝ),
    gammaMatrix m (r • u) = r • gammaMatrix m u
  | 0, _, _ => (smul_zero _).symm
  | m + 1, r, u => by
    rw [gammaMatrix, gammaMatrix, smul_quadBlock, ← gammaMatrix_smul m, smul_smul]
    rfl

theorem gammaMatrix_neg (m : ℕ) (u : Fin m → ℝ) : gammaMatrix m (-u) = -gammaMatrix m u := by
  rw [← neg_one_smul ℝ u, gammaMatrix_smul, neg_one_smul]

theorem gammaMatrix_sub (m : ℕ) (u v : Fin m → ℝ) :
    gammaMatrix m (u - v) = gammaMatrix m u - gammaMatrix m v := by
  rw [sub_eq_add_neg, gammaMatrix_add, gammaMatrix_neg, sub_eq_add_neg]

/-- The Clifford relation of two gamma matrices. -/
theorem gammaMatrix_anticomm (m : ℕ) (u v : Fin m → ℝ) :
    gammaMatrix m u * gammaMatrix m v + gammaMatrix m v * gammaMatrix m u =
      (2 * (u ⬝ᵥ v)) • 1 := by
  have h := gammaMatrix_mul_self m (u + v)
  rw [gammaMatrix_add, mul_add, add_mul, add_mul, gammaMatrix_mul_self, gammaMatrix_mul_self,
    add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm v u] at h
  linear_combination (norm := module) h

/-- A unit vector acts on vectors as minus a reflection. -/
theorem gammaMatrix_conj {m : ℕ} {e : Fin m → ℝ} (he : e ⬝ᵥ e = 1) (w : Fin m → ℝ) :
    gammaMatrix m e * gammaMatrix m w * gammaMatrix m e =
      -gammaMatrix m (w - (2 * (e ⬝ᵥ w)) • e) := by
  rw [eq_sub_of_add_eq (gammaMatrix_anticomm m e w), sub_mul, mul_assoc, gammaMatrix_mul_self, he,
    gammaMatrix_sub, gammaMatrix_smul, smul_mul_assoc, one_mul, one_smul, mul_one]
  abel

theorem gammaMatrix_cons_zero (m : ℕ) (u : Fin m → ℝ) :
    gammaMatrix (m + 1) (Fin.cons 0 u) = doubled (gammaMatrix m u) := by
  simp [gammaMatrix, doubled]

theorem continuous_gammaMatrix : ∀ m : ℕ, Continuous (gammaMatrix m)
  | 0 => continuous_const
  | m + 1 => by
    have := continuous_gammaMatrix m
    show Continuous fun u : Fin (m + 1) → ℝ =>
      (fromBlocks (gammaMatrix m (fun i => u i.succ)) (u 0 • gradingMatrix m)
        (u 0 • gradingMatrix m) (gammaMatrix m (fun i => u i.succ))).submatrix
        (doublingEquiv m).symm (doublingEquiv m).symm
    fun_prop

/-- A unit gamma matrix is orthogonal. -/
theorem gammaMatrix_mem {m : ℕ} {u : Fin m → ℝ} (hu : u ⬝ᵥ u = 1) :
    gammaMatrix m u ∈ orthogonalGroup (Fin (2 ^ m)) ℝ := by
  rw [mem_orthogonalGroup_iff, transpose_gammaMatrix, gammaMatrix_mul_self, hu, one_smul]

end Matrix

end
