/-
Projective representations of the modular group from two matrices.
-/
import Canon.Lemmas.ModularGroup.Presentation
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective

/-!
# Projective representations of `SL(2, ℤ)` from a pair of matrices

A projective representation of a group `Γ` on `k ^ n` is a homomorphism from `Γ` to Mathlib's
`Matrix.ProjGenLinGroup n k`, the quotient of `GL n k` by its centre. By the presentation
`SL(2, ℤ) = ⟨s, t | (st)³ = s², s⁴ = 1⟩` (`ModularGroup.presentationEquiv`) two invertible
matrices `A`, `B` with `(A B)³ = a A²` and `A⁴ = b` for invertible scalars `a`, `b` give exactly
one such homomorphism with `S ↦ [A]` and `T ↦ [B]`.

## Main results

* `ModularGroup.projLift`: the homomorphism `SL(2, ℤ) →* PGL(n, k)` from such `A B : GL n k`.
* `ModularGroup.existsUnique_projLift`: its existence and uniqueness.
* `ModularGroup.exists_projLift_of_matrix`: the same from plain matrices over a field.
-/

open Matrix MatrixGroups

namespace ModularGroup

section projective

variable {n k : Type*} [Fintype n] [DecidableEq n] [CommRing k]

/-- Two invertible matrices `A`, `B` satisfying `(A B)³ = a A²` and `A⁴ = b` for invertible
scalars `a`, `b` define a homomorphism from `SL(2, ℤ)` to the projective general linear group,
sending `S` to the class of `A` and `T` to the class of `B`. -/
noncomputable def projLift (A B : GL n k) (a b : kˣ)
    (h₁ : (A * B) ^ 3 = GeneralLinearGroup.scalar n a * A ^ 2)
    (h₂ : A ^ 4 = GeneralLinearGroup.scalar n b) : SL(2, ℤ) →* ProjGenLinGroup n k :=
  lift (ProjGenLinGroup.mk A) (ProjGenLinGroup.mk B)
    (by rw [← map_mul, ← map_pow, h₁, map_mul, ProjGenLinGroup.mk_scalar, one_mul, map_pow])
    (by rw [← map_pow, h₂, ProjGenLinGroup.mk_scalar])

/-- The projective lift sends `S` to the class of the first matrix. -/
theorem projLift_S (A B : GL n k) (a b : kˣ)
    (h₁ : (A * B) ^ 3 = GeneralLinearGroup.scalar n a * A ^ 2)
    (h₂ : A ^ 4 = GeneralLinearGroup.scalar n b) :
    projLift A B a b h₁ h₂ S = ProjGenLinGroup.mk A :=
  lift_S _ _ _ _

/-- The projective lift sends `T` to the class of the second matrix. -/
theorem projLift_T (A B : GL n k) (a b : kˣ)
    (h₁ : (A * B) ^ 3 = GeneralLinearGroup.scalar n a * A ^ 2)
    (h₂ : A ^ 4 = GeneralLinearGroup.scalar n b) :
    projLift A B a b h₁ h₂ T = ProjGenLinGroup.mk B :=
  lift_T _ _ _ _

/-- Existence and uniqueness of the projective representation of `SL(2, ℤ)` with `S ↦ [A]`,
`T ↦ [B]`, for invertible matrices with `(A B)³ = a A²` and `A⁴ = b`. -/
theorem existsUnique_projLift (A B : GL n k) (a b : kˣ)
    (h₁ : (A * B) ^ 3 = GeneralLinearGroup.scalar n a * A ^ 2)
    (h₂ : A ^ 4 = GeneralLinearGroup.scalar n b) :
    ∃! ρ : SL(2, ℤ) →* ProjGenLinGroup n k,
      ρ S = ProjGenLinGroup.mk A ∧ ρ T = ProjGenLinGroup.mk B :=
  ⟨projLift A B a b h₁ h₂, ⟨projLift_S A B a b h₁ h₂, projLift_T A B a b h₁ h₂⟩, fun _ hg =>
    monoidHom_ext (hg.1.trans (projLift_S A B a b h₁ h₂).symm)
      (hg.2.trans (projLift_T A B a b h₁ h₂).symm)⟩

end projective

section field

variable {n k : Type*} [Fintype n] [DecidableEq n] [Field k]

/-- Matrix form over a field: if `(M N)³ = a M²` and `M⁴ = b` with `a`, `b` nonzero scalars and
`N` invertible, then `M` is invertible and there is exactly one projective representation of
`SL(2, ℤ)` sending `S` to the class of `M` and `T` to the class of `N`. -/
theorem exists_projLift_of_matrix (M N : Matrix n n k) (a b : k) (ha : a ≠ 0) (hb : b ≠ 0)
    (hN : IsUnit N) (h₁ : (M * N) ^ 3 = a • M ^ 2) (h₂ : M ^ 4 = b • (1 : Matrix n n k)) :
    ∃ A B : GL n k, (A : Matrix n n k) = M ∧ (B : Matrix n n k) = N ∧
      ∃! ρ : SL(2, ℤ) →* ProjGenLinGroup n k,
        ρ S = ProjGenLinGroup.mk A ∧ ρ T = ProjGenLinGroup.mk B := by
  have hM : IsUnit M := by
    have h : M * (b⁻¹ • M ^ 3) = 1 := by
      rw [Matrix.mul_smul, ← pow_succ', h₂, smul_smul, inv_mul_cancel₀ hb, one_smul]
    exact IsUnit.of_mul_eq_one _ h
  obtain ⟨A, rfl⟩ := hM
  obtain ⟨B, rfl⟩ := hN
  refine ⟨A, B, rfl, rfl, ?_⟩
  refine existsUnique_projLift A B (Units.mk0 a ha) (Units.mk0 b hb) ?_ ?_
  · apply Units.ext
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, GeneralLinearGroup.coe_scalar,
      Units.val_mk0]
    rw [h₁, Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul]
  · apply Units.ext
    simp only [Units.val_pow_eq_pow_val, GeneralLinearGroup.coe_scalar, Units.val_mk0]
    rw [h₂, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]

end field

end ModularGroup
