import Canon.Other.Proofs.Lemmas.LinearAlgebra.Unimodular.Diagonal
import Canon.Other.Proofs.Lemmas.LinearAlgebra.Unimodular.Induction
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Clearing a unimodular block by slides over it

A symmetric integer matrix has a first block, the components that may be slid over, and a second
block. Congruences by transvections towards the first block, sign changes there and split entries
`±1` make the first block a diagonal of units that meets the second block in zeros.

## Main results

* `Canon.exists_cleared_of_unimodular`
-/

namespace Canon

open Matrix

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- A property kept by the transvections towards the first block is kept by the congruence with
any block upper unitriangular matrix. -/
theorem congruence_fromBlocks_one {m : Type*} [Fintype m] [DecidableEq m]
    {p : Matrix (m ⊕ σ) (m ⊕ σ) ℤ → Prop}
    (hslide : ∀ Λ, p Λ → ∀ (b : m) (a : σ) (c : ℤˣ),
      p ((transvection (Sum.inl b) (Sum.inr a) (c : ℤ))ᵀ * Λ *
        transvection (Sum.inl b) (Sum.inr a) (c : ℤ)))
    {Λ : Matrix (m ⊕ σ) (m ⊕ σ) ℤ} (hΛ : p Λ) (Y : Matrix m σ ℤ) :
    p ((fromBlocks 1 Y 0 1)ᵀ * Λ * fromBlocks 1 Y 0 1) := by
  induction Y using Matrix.induction_on' generalizing Λ with
  | h_zero => simpa [fromBlocks_one] using hΛ
  | h_add Y Z hY hZ =>
    rw [show fromBlocks (1 : Matrix m m ℤ) (Y + Z) 0 (1 : Matrix σ σ ℤ) =
      fromBlocks 1 Z 0 1 * fromBlocks 1 Y 0 1 by simp [fromBlocks_multiply]]
    simpa [transpose_mul, Matrix.mul_assoc] using hY (hZ hΛ)
  | h_std_basis b a x =>
    have hone : ∀ y : ℤ, fromBlocks (1 : Matrix m m ℤ) (single b a y) 0 (1 : Matrix σ σ ℤ) =
        transvection (Sum.inl b) (Sum.inr a) y := fun y => by
      ext (i | i) (j | j) <;> simp [transvection, single, one_apply]
    induction x using Int.induction_on generalizing Λ with
    | zero => simpa [hone] using hΛ
    | succ x ih =>
      have := hslide _ (ih hΛ) b a 1
      rw [hone] at this ⊢
      rw [← transvection_mul_transvection_same _ _ Sum.inl_ne_inr]
      simpa [transpose_mul, Matrix.mul_assoc] using this
    | pred x ih =>
      have := hslide _ (ih hΛ) b a (-1)
      rw [hone] at this ⊢
      rw [sub_eq_add_neg, ← transvection_mul_transvection_same _ _ Sum.inl_ne_inr]
      simpa [transpose_mul, Matrix.mul_assoc] using this

/-- If the first block is unimodular then slides over it, sign changes in it and split entries
`±1` lead to a diagonal of units there and zeros between the blocks. -/
theorem exists_cleared_of_unimodular
    (p : ∀ (m : Type) [Fintype m] [DecidableEq m], Matrix (m ⊕ σ) (m ⊕ σ) ℤ → Prop)
    (hblow : ∀ (m : Type) [Fintype m] [DecidableEq m] (A : Matrix m m ℤ) (B : Matrix m σ ℤ)
      (C : Matrix σ σ ℤ), p m (fromBlocks A B Bᵀ C) → ∀ (k : ℕ) (e : Fin k → ℤ),
        (∀ i, IsUnit (e i)) → p (m ⊕ Fin k) (fromBlocks (fromBlocks A 0 0 (diagonal e))
          (fromRows B 0) (fromRows B 0)ᵀ C))
    (hslide : ∀ (m : Type) [Fintype m] [DecidableEq m] (Λ : Matrix (m ⊕ σ) (m ⊕ σ) ℤ),
      p m Λ → ∀ (b : m) (a : m ⊕ σ), a ≠ Sum.inl b → ∀ c : ℤˣ,
        p m ((transvection (Sum.inl b) a (c : ℤ))ᵀ * Λ * transvection (Sum.inl b) a (c : ℤ)))
    (hsign : ∀ (m : Type) [Fintype m] [DecidableEq m] (Λ : Matrix (m ⊕ σ) (m ⊕ σ) ℤ),
      p m Λ → ∀ i : m, p m ((negCoordinate (Sum.inl i))ᵀ * Λ * negCoordinate (Sum.inl i)))
    {m : Type} [Fintype m] [DecidableEq m] {A : Matrix m m ℤ} {B : Matrix m σ ℤ}
    {C : Matrix σ σ ℤ} (hA : A.IsSymm) (hu : IsUnit A.det) (hC : C.IsSymm)
    (h : p m (fromBlocks A B Bᵀ C)) :
    ∃ (k : ℕ) (d : m ⊕ Fin k → ℤ) (C' : Matrix σ σ ℤ), (∀ i, IsUnit (d i)) ∧ C'.IsSymm ∧
      p (m ⊕ Fin k) (fromBlocks (diagonal d) 0 0 C') := by
  obtain ⟨k, e, d, P, he, hd, hP, hPd⟩ := exists_stable_diagonal_of_unimodular hA hu
  -- congruences of the first block alone
  have hblock : ∀ Q : Matrix (m ⊕ Fin k) (m ⊕ Fin k) ℤ, ∀ X Z,
      (fromBlocks Q 0 0 (1 : Matrix σ σ ℤ))ᵀ * fromBlocks X Z Zᵀ C * fromBlocks Q 0 0 1 =
        fromBlocks (Qᵀ * X * Q) (Qᵀ * Z) (Qᵀ * Z)ᵀ C := fun Q X Z => by
    simp [fromBlocks_transpose, fromBlocks_multiply, transpose_mul, Matrix.mul_assoc]
  obtain ⟨Z, hZ⟩ := congruence_induction
    (p := fun X => ∃ Z, p (m ⊕ Fin k) (fromBlocks X Z Zᵀ C))
    (fun i j hij c X ⟨Z, hZ⟩ => ⟨_, by
      have htr : fromBlocks (transvection i j (c : ℤ)) 0 0 (1 : Matrix σ σ ℤ) =
          transvection (Sum.inl i) (Sum.inl j) (c : ℤ) := by
        ext (a | a) (b | b) <;> simp [transvection, single, one_apply]
      rw [← hblock, htr]
      exact hslide _ _ hZ i (Sum.inl j) (by simpa using hij.symm) c⟩)
    (fun i X ⟨Z, hZ⟩ => ⟨_, by
      have hneg : fromBlocks (negCoordinate i) 0 0 (1 : Matrix σ σ ℤ) =
          negCoordinate (Sum.inl i) := by
        ext (a | a) (b | b) <;>
          simp [negCoordinate, diagonal_apply, Function.update_apply, one_apply]
      rw [← hblock, hneg]
      exact hsign _ _ hZ i⟩)
    ⟨fromRows B 0, hblow m A B C h k e he⟩ P hP
  rw [hPd] at hZ
  refine ⟨k, d, C - Zᵀ * diagonal d * Z, hd, hC.sub (by
    simp [IsSymm, transpose_mul, Matrix.mul_assoc]), ?_⟩
  have hdd : diagonal d * diagonal d = (1 : Matrix (m ⊕ Fin k) (m ⊕ Fin k) ℤ) := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    ext i
    exact Int.units_mul_self (hd i).unit |> congrArg Units.val
  have h₁ : diagonal d * -(diagonal d * Z) + Z = 0 := by
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, hdd, Matrix.one_mul, neg_add_cancel]
  have h₂ : (-(diagonal d * Z))ᵀ * diagonal d + Zᵀ = 0 := by
    rw [transpose_neg, transpose_mul, diagonal_transpose, Matrix.neg_mul, Matrix.mul_assoc, hdd,
      Matrix.mul_one, neg_add_cancel]
  have hcong := congruence_fromBlocks_one
    (fun Λ hΛ b a c => hslide _ Λ hΛ b (Sum.inr a) Sum.inr_ne_inl c) hZ (-(diagonal d * Z))
  convert hcong using 1
  rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp only [transpose_one, transpose_zero, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_one,
    Matrix.mul_zero, add_zero, h₁, h₂, Matrix.zero_mul, zero_add]
  rw [transpose_neg, transpose_mul, diagonal_transpose, Matrix.neg_mul, ← sub_eq_neg_add]

end Canon
