import Canon.LinearAlgebra.RootSystem.SymmetrizableCartanMatrix
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Tests for symmetrizable Cartan matrices

A symmetrizable Cartan matrix is a generalized Cartan matrix together with symmetrizing
integers.  The tests give its entries and the law of the integers, the symmetric matrix `D A`,
the matrices that occur (the generalized Cartan matrices for which symmetrizing integers can be
found), the freedom in the choice (every positive multiple, and in type `B₂` nothing else), the
types `A₂`, `B₂`, `G₂` and rank one, a generalized Cartan matrix that is not symmetrizable and
matrices that are not generalized Cartan matrices, and the notion written out for the source's
index set `{1, ..., r}`.
-/

namespace SymmetrizableCartanMatrixSanity

open Matrix

variable {I : Type*}

/-- The entries of a symmetrizable Cartan matrix: `2` on the diagonal, `≤ 0` off the diagonal,
and `a_ij = 0` exactly when `a_ji = 0`. -/
theorem entries (S : SymmetrizableCartanMatrix I) (i j : I) :
    S.toMatrix i i = 2 ∧ (i ≠ j → S.toMatrix i j ≤ 0) ∧
      (S.toMatrix i j = 0 ↔ S.toMatrix j i = 0) :=
  ⟨S.isGeneralizedCartan.diag i, S.isGeneralizedCartan.nonpos i j,
    S.isGeneralizedCartan.eq_zero_iff i j⟩

/-- The symmetrizing integers are positive and `d_i a_ij = d_j a_ji`. -/
theorem symmetriser_pos_symm (S : SymmetrizableCartanMatrix I) (i j : I) :
    0 < S.symmetriser i ∧
      (S.symmetriser i : ℤ) * S.toMatrix i j = S.symmetriser j * S.toMatrix j i :=
  ⟨S.symmetriser.pos i, S.symmetriser.symm i j⟩

/-- **The symmetrized matrix.**  For the diagonal matrix `D` of the symmetrizing integers the
matrix `D A` is symmetric. -/
theorem isSymm_diagonal_mul [Fintype I] [DecidableEq I] (S : SymmetrizableCartanMatrix I) :
    (Matrix.diagonal (fun i => (S.symmetriser i : ℤ)) * S.toMatrix).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.diagonal_mul, Matrix.diagonal_mul]
  exact S.symmetriser.symm j i

/-- **Which matrices occur.**  A matrix of integers is the matrix of a symmetrizable Cartan
matrix exactly when it is a generalized Cartan matrix for which one can find positive integers
`d_i` with `d_i a_ij = d_j a_ji`. -/
theorem exists_toMatrix_eq_iff (A : Matrix I I ℤ) :
    (∃ S : SymmetrizableCartanMatrix I, S.toMatrix = A) ↔
      A.IsGeneralizedCartan ∧
        ∃ d : I → ℕ, (∀ i, 0 < d i) ∧ ∀ i j, (d i : ℤ) * A i j = d j * A j i := by
  constructor
  · rintro ⟨S, rfl⟩
    exact ⟨S.isGeneralizedCartan, S.symmetriser, S.symmetriser.pos, S.symmetriser.symm⟩
  · rintro ⟨hA, d, hd, hs⟩
    exact ⟨⟨A, hA, ⟨d, hd, hs⟩⟩, rfl⟩

/-- The same with the library's `Matrix.IsSymmetrizable`: the matrices of the symmetrizable
Cartan matrices are the generalized Cartan matrices that are symmetrizable. -/
theorem exists_toMatrix_eq_iff_isSymmetrizable (A : Matrix I I ℤ) :
    (∃ S : SymmetrizableCartanMatrix I, S.toMatrix = A) ↔
      A.IsGeneralizedCartan ∧ A.IsSymmetrizable := by
  rw [exists_toMatrix_eq_iff]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨d, hd, hs⟩
    exact ⟨fun i => (d i : ℤ), fun i => Int.natCast_pos.mpr (hd i), hs⟩
  · rintro ⟨d, hd, hs⟩
    refine ⟨fun i => (d i).toNat, fun i => Int.lt_toNat.mpr (hd i), fun i j => ?_⟩
    rw [Int.toNat_of_nonneg (hd i).le, Int.toNat_of_nonneg (hd j).le]
    exact hs i j

/-- A symmetrizable Cartan matrix is its matrix together with its symmetrizing integers, and
nothing more. -/
theorem eq_iff (S S' : SymmetrizableCartanMatrix I) :
    S = S' ↔ S.toMatrix = S'.toMatrix ∧ ∀ i, S.symmetriser i = S'.symmetriser i := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun _ => rfl⟩
  · obtain ⟨A, hA, ⟨d, hd, hs⟩⟩ := S
    obtain ⟨A', hA', ⟨d', hd', hs'⟩⟩ := S'
    rintro ⟨h, h'⟩
    obtain rfl : A = A' := h
    obtain rfl : d = d' := funext h'
    rfl

/-- **The choice is not unique.**  Multiplying the symmetrizing integers by a positive integer
gives a symmetrizable Cartan matrix with the same matrix. -/
theorem exists_smul (S : SymmetrizableCartanMatrix I) (k : ℕ) (hk : 0 < k) :
    ∃ S' : SymmetrizableCartanMatrix I,
      S'.toMatrix = S.toMatrix ∧ ∀ i, S'.symmetriser i = k * S.symmetriser i := by
  refine ⟨⟨S.toMatrix, S.isGeneralizedCartan, ⟨fun i => k * S.symmetriser i,
    fun i => Nat.mul_pos hk (S.symmetriser.pos i), fun i j => ?_⟩⟩, rfl, fun _ => rfl⟩
  push_cast
  rw [mul_assoc, mul_assoc, S.symmetriser.symm i j]

/-- A symmetric generalized Cartan matrix, with all symmetrizing integers equal to `1`, is a
symmetrizable Cartan matrix. -/
theorem exists_of_isSymm (A : Matrix I I ℤ) (hA : A.IsGeneralizedCartan) (h : A.IsSymm) :
    ∃ S : SymmetrizableCartanMatrix I, S.toMatrix = A ∧ ∀ i, S.symmetriser i = 1 :=
  ⟨⟨A, hA, ⟨fun _ => 1, fun _ => Nat.one_pos, fun i j => by
    rw [Nat.cast_one, one_mul, one_mul, ← h.apply i j]⟩⟩, rfl, fun _ => rfl⟩

/-- If all symmetrizing integers are `1`, the matrix is symmetric. -/
theorem isSymm_of_symmetriser_eq_one (S : SymmetrizableCartanMatrix I)
    (h : ∀ i, S.symmetriser i = 1) : S.toMatrix.IsSymm := by
  ext i j
  have hs := S.symmetriser.symm j i
  rw [h i, h j, Nat.cast_one, one_mul, one_mul] at hs
  exact hs

/-- A matrix of size two with diagonal `2`, `2` and negative entries `-a`, `-b` off the
diagonal, symmetrized by `(b, a)`. -/
theorem exists_rank_two (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ∃ S : SymmetrizableCartanMatrix (Fin 2),
      S.toMatrix = !![2, -(a : ℤ); -(b : ℤ), 2] ∧ S.symmetriser 0 = b ∧ S.symmetriser 1 = a := by
  refine ⟨⟨!![2, -(a : ℤ); -(b : ℤ), 2], ⟨fun i => ?_, fun i j hij => ?_, fun i j => ?_⟩,
    ⟨![b, a], fun i => ?_, fun i j => ?_⟩⟩, rfl, rfl, rfl⟩
  · fin_cases i <;> rfl
  · fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | (simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]; omega)
  · fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> omega
  · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> assumption
  · fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> ring

/-- **The types `A₂`, `B₂` and `G₂`**, with the symmetrizing integers `(1, 1)`, `(1, 2)` and
`(1, 3)`. -/
theorem exists_A2_B2_G2 :
    (∃ S : SymmetrizableCartanMatrix (Fin 2),
      S.toMatrix = !![2, -1; -1, 2] ∧ S.symmetriser 0 = 1 ∧ S.symmetriser 1 = 1) ∧
    (∃ S : SymmetrizableCartanMatrix (Fin 2),
      S.toMatrix = !![2, -2; -1, 2] ∧ S.symmetriser 0 = 1 ∧ S.symmetriser 1 = 2) ∧
    ∃ S : SymmetrizableCartanMatrix (Fin 2),
      S.toMatrix = !![2, -3; -1, 2] ∧ S.symmetriser 0 = 1 ∧ S.symmetriser 1 = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨S, h, h0, h1⟩ := exists_rank_two 1 1 Nat.one_pos Nat.one_pos
    exact ⟨S, by rw [h]; norm_num, h0, h1⟩
  · obtain ⟨S, h, h0, h1⟩ := exists_rank_two 2 1 two_pos Nat.one_pos
    exact ⟨S, by rw [h]; norm_num, h0, h1⟩
  · obtain ⟨S, h, h0, h1⟩ := exists_rank_two 3 1 three_pos Nat.one_pos
    exact ⟨S, by rw [h]; norm_num, h0, h1⟩

/-- **In type `B₂` the symmetrizing integers are `(d, 2d)`**: every choice is a multiple of
`(1, 2)`, so the integers cannot all be `1`. -/
theorem symmetriser_B2 (S : SymmetrizableCartanMatrix (Fin 2))
    (h : S.toMatrix = !![2, -2; -1, 2]) : S.symmetriser 1 = 2 * S.symmetriser 0 := by
  have hs := S.symmetriser.symm 0 1
  have e01 : S.toMatrix 0 1 = -2 := by rw [h]; rfl
  have e10 : S.toMatrix 1 0 = -1 := by rw [h]; rfl
  rw [e01, e10] at hs
  omega

/-- **Rank one.**  The matrix is `(2)`, and the choices of the symmetrizing integer are exactly
the positive integers. -/
theorem rank_one :
    (∀ S : SymmetrizableCartanMatrix (Fin 1), S.toMatrix = !![2] ∧ 0 < S.symmetriser 0) ∧
      ∀ n : ℕ, 0 < n → ∃ S : SymmetrizableCartanMatrix (Fin 1), S.symmetriser 0 = n := by
  refine ⟨fun S => ⟨?_, S.symmetriser.pos 0⟩, fun n hn => ?_⟩
  · ext i j
    fin_cases i; fin_cases j
    exact S.isGeneralizedCartan.diag 0
  · exact ⟨⟨!![2], ⟨fun i => by fin_cases i; rfl, fun i j hij => absurd (Subsingleton.elim i j) hij,
      fun i j => by fin_cases i; fin_cases j; exact Iff.rfl⟩,
      ⟨fun _ => n, fun _ => hn, fun i j => by fin_cases i; fin_cases j; rfl⟩⟩, rfl⟩

/-- **The symmetrizing integers are part of the notion**: there are two symmetrizable Cartan
matrices with the same matrix. -/
theorem exists_ne_toMatrix_eq :
    ∃ S S' : SymmetrizableCartanMatrix (Fin 1), S.toMatrix = S'.toMatrix ∧ S ≠ S' := by
  obtain ⟨S, hS⟩ := rank_one.2 1 Nat.one_pos
  obtain ⟨S', hS'⟩ := rank_one.2 2 two_pos
  refine ⟨S, S', ((rank_one.1 S).1).trans ((rank_one.1 S').1).symm, fun h => ?_⟩
  rw [h, hS'] at hS
  exact absurd hS (by decide)

/-- **A generalized Cartan matrix that is not symmetrizable**: the triangle whose edges carry
`-1` in one direction of rotation and `-2` in the other is a generalized Cartan matrix, and it is
the matrix of no symmetrizable Cartan matrix: the integers would satisfy
`d₀ = 2 d₁ = 4 d₂ = 8 d₀`. -/
theorem not_exists_triangle :
    (!![2, -1, -2; -2, 2, -1; -1, -2, 2] : Matrix (Fin 3) (Fin 3) ℤ).IsGeneralizedCartan ∧
      ¬ ∃ S : SymmetrizableCartanMatrix (Fin 3),
        S.toMatrix = !![2, -1, -2; -2, 2, -1; -1, -2, 2] := by
  refine ⟨⟨fun i => ?_, fun i j hij => ?_, fun i j => ?_⟩, ?_⟩
  · fin_cases i <;> rfl
  · fin_cases i <;> fin_cases j <;> first | decide | exact absurd rfl hij
  · fin_cases i <;> fin_cases j <;> decide
  rintro ⟨S, h⟩
  have h01 := S.symmetriser.symm 0 1
  have h12 := S.symmetriser.symm 1 2
  have h20 := S.symmetriser.symm 2 0
  have hp := S.symmetriser.pos 0
  have e01 : S.toMatrix 0 1 = -1 := by rw [h]; rfl
  have e10 : S.toMatrix 1 0 = -2 := by rw [h]; rfl
  have e12 : S.toMatrix 1 2 = -1 := by rw [h]; rfl
  have e21 : S.toMatrix 2 1 = -2 := by rw [h]; rfl
  have e20 : S.toMatrix 2 0 = -1 := by rw [h]; rfl
  have e02 : S.toMatrix 0 2 = -2 := by rw [h]; rfl
  rw [e01, e10] at h01
  rw [e12, e21] at h12
  rw [e20, e02] at h20
  omega

/-- **Matrices that are no generalized Cartan matrices** are the matrix of no symmetrizable
Cartan matrix, though the first two are symmetric: the identity matrix (diagonal `1`), a matrix
with positive entries off the diagonal, and a matrix with `a₀₁ ≠ 0 = a₁₀`. -/
theorem not_exists_of_not_cartan :
    (¬ ∃ S : SymmetrizableCartanMatrix (Fin 2), S.toMatrix = 1) ∧
    (¬ ∃ S : SymmetrizableCartanMatrix (Fin 2), S.toMatrix = !![2, 1; 1, 2]) ∧
    ¬ ∃ S : SymmetrizableCartanMatrix (Fin 2), S.toMatrix = !![2, -1; 0, 2] := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨S, h⟩
    have := S.isGeneralizedCartan.diag 0
    rw [h] at this
    norm_num at this
  · rintro ⟨S, h⟩
    have := S.isGeneralizedCartan.nonpos 0 1 (by decide)
    rw [h] at this
    norm_num at this
  · rintro ⟨S, h⟩
    have := (S.isGeneralizedCartan.eq_zero_iff 1 0).1
    rw [h] at this
    norm_num at this

/-- **The notion on the source's index set.**  For `r × r` matrices: integers `a_ij` and `d_i`,
for `i, j` in `{1, ..., r}`, are the matrix and the symmetrizing integers of a symmetrizable
Cartan matrix exactly when `a_ii = 2`, `a_ij ≤ 0` for `i ≠ j`, `a_ij = 0` exactly when
`a_ji = 0`, `d_i > 0`, and `d_i a_ij = d_j a_ji`. -/
theorem exists_fin_iff (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (d : Fin r → ℕ) :
    (∃ S : SymmetrizableCartanMatrix (Fin r), S.toMatrix = A ∧ ∀ i, S.symmetriser i = d i) ↔
      (∀ i, A i i = 2) ∧ (∀ i j, i ≠ j → A i j ≤ 0) ∧ (∀ i j, A i j = 0 ↔ A j i = 0) ∧
        (∀ i, 0 < d i) ∧ ∀ i j, (d i : ℤ) * A i j = d j * A j i := by
  constructor
  · rintro ⟨S, rfl, hd⟩
    refine ⟨S.isGeneralizedCartan.diag, S.isGeneralizedCartan.nonpos,
      S.isGeneralizedCartan.eq_zero_iff, fun i => hd i ▸ S.symmetriser.pos i, fun i j => ?_⟩
    rw [← hd i, ← hd j]
    exact S.symmetriser.symm i j
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨A, ⟨h1, h2, h3⟩, ⟨d, h4, h5⟩⟩, rfl, fun _ => rfl⟩

end SymmetrizableCartanMatrixSanity
