import Canon.Lemmas.TensorCat.ModularRepresentation
import Canon.Lemmas.TensorCat.ModularUnitary

/-!
# Unitarity of the projective modular representation

For a modular category over `ℂ` and a square root `D` of the sum of the squares of the
dimensions, the projective modular representation sends `S` and `T` to the classes of unitary
matrices, the matrix `(s_{a^*, b})` divided by `D` and the diagonal matrix of the twists.

## Main results

* `TensorCat.IsModular.exists_modularRep_smul`: a nonzero multiple of `(s_{a^*, b})` represents
  the image of `S`.
* `TensorCat.IsModular.inv_smul_dualSMatrix_mem_unitaryGroup`,
  `TensorCat.IsModular.twistMatrix_mem_unitaryGroup`: the two matrices are unitary.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory Matrix MatrixGroups

section Field

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]

/-- The projective modular representation sends `S` to the class of any nonzero multiple of the
matrix `(s_{a^*, b})` and `T` to that of the diagonal matrix of the twists. -/
theorem IsModular.exists_modularRep_smul {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) {c : k}
    (hc : c ≠ 0) :
    ∃ A B : GL (SimpleClass C) k,
      (A : Matrix (SimpleClass C) (SimpleClass C) k) = c • dualSMatrix k θ ∧
      (B : Matrix (SimpleClass C) (SimpleClass C) k) = twistMatrix k θ ∧
      modularRep k θ ModularGroup.S = ProjGenLinGroup.mk A ∧
      modularRep k θ ModularGroup.T = ProjGenLinGroup.mk B := by
  obtain ⟨A', B, hA', hB, hS, hT⟩ := h.exists_modularRep k
  let A : GL (SimpleClass C) k :=
    ⟨c • (A' : Matrix (SimpleClass C) (SimpleClass C) k),
      c⁻¹ • ((A'⁻¹ : GL (SimpleClass C) k) : Matrix (SimpleClass C) (SimpleClass C) k),
      by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
        ← Units.val_mul, mul_inv_cancel, Units.val_one],
      by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
        ← Units.val_mul, inv_mul_cancel, Units.val_one]⟩
  refine ⟨A, B, by rw [← hA'], hB, hS.trans (inv_mul_eq_one.mp ?_), hT⟩
  rw [← map_inv, ← map_mul]
  apply ModularData.mk_eq_one_of_coe_eq_smul_one (c := c)
  rw [Units.val_mul]
  show _ * c • (A' : Matrix (SimpleClass C) (SimpleClass C) k) = _
  rw [Matrix.mul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one]

end Field

section Complex

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Fintype (SimpleClass C)]
  [DecidableEq (SimpleClass C)]

/-- The matrix `(s_{a^*, b})` of a modular category over `ℂ`, divided by a square root of the sum
of the squares of the dimensions, is unitary. -/
theorem IsModular.inv_smul_dualSMatrix_mem_unitaryGroup {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular ℂ θ)
    {D : ℂ} (hD : D ^ 2 = ∑ x : SimpleClass C, ribbonScalarDim ℂ θ x.out ^ 2) :
    D⁻¹ • dualSMatrix ℂ θ ∈ Matrix.unitaryGroup (SimpleClass C) ℂ := by
  have := h.1.1
  rw [dualSMatrix_eq_dualMatrix_mul, ← Matrix.mul_smul]
  refine mul_mem ?_ (h.inv_smul_sMatrix_mem_unitaryGroup hD)
  have hinv := SimpleClass.dual_involutive (C := C) ℂ
  rw [Matrix.mem_unitaryGroup_iff']
  ext a b
  simp [Matrix.mul_apply, ModularData.dualMatrix, Matrix.star_apply, Matrix.one_apply,
    hinv.injective.eq_iff, apply_ite (starRingEnd ℂ), eq_comm]

/-- The diagonal matrix of the twists of a modular category over `ℂ` is unitary. -/
theorem IsModular.twistMatrix_mem_unitaryGroup {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular ℂ θ) :
    twistMatrix ℂ θ ∈ Matrix.unitaryGroup (SimpleClass C) ℂ :=
  ModularData.diagonal_mem_unitaryGroup_of_pow_eq_one fun a =>
    h.exists_twistScalar_pow_eq_one ℂ a

/-- The entries of the two matrices of the projective modular representation are algebraic. -/
theorem IsModular.isAlgebraic_dualSMatrix_twistMatrix {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular ℂ θ)
    {D : ℂ} (hD : IsAlgebraic ℚ D) (a b : SimpleClass C) :
    IsAlgebraic ℚ ((D⁻¹ • dualSMatrix ℂ θ) a b) ∧ IsAlgebraic ℚ (twistMatrix ℂ θ a b) := by
  have := h.1.1
  refine ⟨?_, ?_⟩
  · rw [Matrix.smul_apply, smul_eq_mul, dualSMatrix_apply_eq_sMatrix]
    exact hD.inv.mul (h.1.isAlgebraic_sMatrix ℂ _ b)
  · rcases eq_or_ne a b with rfl | hab
    · obtain ⟨n, hn, ha⟩ := h.exists_twistScalar_pow_eq_one ℂ a
      rw [twistMatrix, Matrix.diagonal_apply_eq]
      exact (IsIntegral.of_pow hn (by rw [ha]; exact isIntegral_one)).isAlgebraic
    · rw [twistMatrix, Matrix.diagonal_apply_ne _ hab]
      exact isAlgebraic_zero

end Complex

end TensorCat
