/-
The S-matrix and the T-matrix of a modular category give a projective representation of the
modular group.
-/
import Canon.Lemmas.ModularGroup.ProjectiveLift
import Canon.Lemmas.ModularData.ProjectiveRep
import Canon.Lemmas.TensorCat.GaussSum
import Canon.Lemmas.TensorCat.ModularRelations
import Canon.Lemmas.TensorCat.ModularRep

/-!
# The projective representation of the modular group given by the S-matrix and the T-matrix

In a modular category over an algebraically closed field the S-matrix `S = (s_{a, b})` and the
T-matrix `T` of the inverse twists satisfy `(S T)³ = τ⁻ S²` and `S⁴ = dim(C)² • 1`.  So every
scalar multiple of `S` that is not zero, and `T`, are invertible, and a homomorphism from
`SL(2, ℤ)` to the projective general linear group sends the two standard generators to their
classes.
-/

open Matrix
open scoped MatrixGroups

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]

/-- In a modular category over an algebraically closed field, a scalar multiple `c • S` of the
S-matrix with `c ≠ 0` and the T-matrix of the inverse twists are invertible, and there is a
homomorphism from `SL(2, ℤ)` to the projective general linear group that sends the generators
`S` and `T` to their classes. -/
theorem IsModular.exists_projRep_sMatrix_tMatrix {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) {c : k}
    (hc : c ≠ 0) :
    ∃ (ρ : SL(2, ℤ) →* ProjGenLinGroup (SimpleClass C) k) (A B : GL (SimpleClass C) k),
      (A : Matrix (SimpleClass C) (SimpleClass C) k) = c • sMatrix k θ ∧
      (B : Matrix (SimpleClass C) (SimpleClass C) k) = tMatrix k θ ∧
      ρ ModularGroup.S = ProjGenLinGroup.mk A ∧ ρ ModularGroup.T = ProjGenLinGroup.mk B := by
  have := h.1.1
  have : Nonempty (SimpleClass C) := ⟨SimpleClass.unit k C⟩
  have h3 := h.sMatrix_mul_tMatrix_pow_three k
  have h4 := h.sMatrix_pow_four k
  have hττ := h.gaussSum_mul_gaussSum k
  have hD : premodularDim k θ ≠ 0 := fun h0 => by
    have h4' := congrArg Matrix.det h4
    rw [Matrix.det_pow, Matrix.det_smul, Matrix.det_one, mul_one, h0, zero_pow two_ne_zero,
      zero_pow Fintype.card_ne_zero] at h4'
    exact (h.isUnit_det_sMatrix k).ne_zero (pow_eq_zero_iff (by norm_num) |>.mp h4')
  have hm0 : gaussSum k θ (-1) ≠ 0 := fun h0 => hD (by rw [← hττ, h0, mul_zero])
  have hT : IsUnit (tMatrix k θ) :=
    IsUnit.of_mul_eq_one_right _ (twistMatrix_mul_tMatrix k θ (twistScalar_out_ne_zero k θ))
  obtain ⟨A', B', hA', hB', ρ, ⟨hS, hT'⟩, -⟩ := ModularGroup.exists_projLift_of_matrix
    (sMatrix k θ) (tMatrix k θ) _ _ hm0 (pow_ne_zero 2 hD) hT h3 h4
  -- the scalar multiple of the S-matrix, as an invertible matrix
  let A : GL (SimpleClass C) k :=
    ⟨c • (A' : Matrix (SimpleClass C) (SimpleClass C) k),
      c⁻¹ • ((A'⁻¹ : GL (SimpleClass C) k) : Matrix (SimpleClass C) (SimpleClass C) k),
      by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
        ← Units.val_mul, mul_inv_cancel, Units.val_one],
      by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
        ← Units.val_mul, inv_mul_cancel, Units.val_one]⟩
  have hAA' : ProjGenLinGroup.mk A = ProjGenLinGroup.mk A' := by
    have h1 : ProjGenLinGroup.mk (A * A'⁻¹) = 1 := by
      apply ModularData.mk_eq_one_of_coe_eq_smul_one (c := c)
      rw [Units.val_mul]
      show c • (A' : Matrix (SimpleClass C) (SimpleClass C) k) * _ = _
      rw [Matrix.smul_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [map_mul, map_inv, mul_inv_eq_one] at h1
    exact h1
  exact ⟨ρ, A, B', by rw [← hA'], hB', hS.trans hAA'.symm, hT'⟩

end TensorCat
