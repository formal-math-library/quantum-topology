import Canon.TensorCat.GaussSum
import Canon.Lemmas.ModularData.Twist
import Canon.Lemmas.TensorCat.Premodular
import Canon.Lemmas.TensorCat.SMatrixSymmetry
import Canon.Lemmas.TensorCat.TwistScalar
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The relations of the modular group in a modular category

For a ribbon structure `θ` on a braided fusion category over an algebraically closed field, with
S-matrix `TensorCat.sMatrix k θ`, T-matrix `TensorCat.tMatrix k θ` (the diagonal matrix of the
inverse twists) and Gauss sums `TensorCat.gaussSum k θ ε`, this file proves the two matrix
identities of Theorem 8.16.1 of Etingof–Gelaki–Nikshych–Ostrik when the S-matrix is invertible:

* `TensorCat.IsModular.sMatrix_mul_tMatrix_pow_three`: `(S T)^3 = τ⁻ S^2`;
* `TensorCat.IsModular.sMatrix_pow_four`: `S^4 = dim(C)^2`.

They are the identities of `Canon.Lemmas.ModularData.Twist` for the numerical data of the
category: the fusion multiplicities, the S-matrix, the dimensions and the twists of the classes
of simple objects; `dim(C)` is `TensorCat.premodularDim k θ`.  Also: the Gauss sums and the
dimension of the category as finite sums (`TensorCat.IsPremodular.gaussSum_eq_sum`,
`TensorCat.IsPremodular.premodularDim_eq_sum`) and the invertibility of the S-matrix of a modular
category (`TensorCat.IsModular.isUnit_det_sMatrix`).
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

section GaussSum

variable [Fintype (SimpleClass C)]

/-- With finitely many classes of simple objects, the sum `∑ θ_X^ε · dim(X)^2` over the classes
is a finite sum. -/
theorem gaussSumAux_eq_sum (θ : 𝟭 C ≅ 𝟭 C) (ε : ℤˣ) :
    gaussSumAux k θ ε =
      ∑ a : SimpleClass C, twistScalar k θ a.out ^ (ε : ℤ) * ribbonScalarDim k θ a.out ^ 2 :=
  finsum_eq_sum_of_fintype _

/-- With finitely many classes of simple objects, the Gauss sum of a pre-modular category is a
finite sum. -/
theorem IsPremodular.gaussSum_eq_sum {θ : 𝟭 C ≅ 𝟭 C} (h : IsPremodular k θ) (ε : ℤˣ) :
    gaussSum k θ ε =
      ∑ a : SimpleClass C, twistScalar k θ a.out ^ (ε : ℤ) * ribbonScalarDim k θ a.out ^ 2 := by
  rw [gaussSum, if_pos h, gaussSumAux_eq_sum]

/-- With finitely many classes of simple objects, the sum of the squares of the dimensions of
the classes is a finite sum. -/
theorem premodularDimAux_eq_sum (θ : 𝟭 C ≅ 𝟭 C) :
    premodularDimAux k θ = ∑ a : SimpleClass C, ribbonScalarDim k θ a.out ^ 2 :=
  finsum_eq_sum_of_fintype _

/-- With finitely many classes of simple objects, the dimension of a pre-modular category is
the finite sum of the squares of the dimensions of the classes. -/
theorem IsPremodular.premodularDim_eq_sum {θ : 𝟭 C ≅ 𝟭 C} (h : IsPremodular k θ) :
    premodularDim k θ = ∑ a : SimpleClass C, ribbonScalarDim k θ a.out ^ 2 := by
  rw [premodularDim, if_pos h, premodularDimAux_eq_sum]

end GaussSum

section Modular

variable [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]

/-- The S-matrix of a modular category is invertible. -/
theorem IsModular.isUnit_det_sMatrix {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) :
    IsUnit (sMatrix k θ).det := by
  obtain ⟨_, _, hnd⟩ := h
  exact isUnit_iff_ne_zero.mpr (Matrix.nondegenerate_iff_det_ne_zero.mp hnd)

variable [IsAlgClosed k] [IsFusion k C]

/-- The first relation of EGNO Theorem 8.16.1: `(S T)^3 = τ⁻ S^2`, for a ribbon structure on a
braided fusion category with invertible S-matrix; `T` is the diagonal matrix of the inverse
twists and `τ⁻` the Gauss sum of the inverse twists. -/
theorem IsRibbon.sMatrix_mul_tMatrix_pow_three {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ)
    (hdet : IsUnit (sMatrix k θ).det) :
    (sMatrix k θ * tMatrix k θ) ^ 3 = gaussSum k θ (-1) • sMatrix k θ ^ 2 := by
  have hτ : gaussSum k θ (-1) =
      ∑ a : SimpleClass C, (twistScalar k θ a.out)⁻¹ * ribbonScalarDim k θ a.out ^ 2 := by
    rw [IsPremodular.gaussSum_eq_sum k ⟨inferInstance, h⟩]
    simp
  rw [hτ, pow_two]
  exact ModularData.S_mul_T_pow_three (N := fun x y z : SimpleClass C =>
      fusionCoeff k x.out y.out z.out) (dual := SimpleClass.dual k) (one := SimpleClass.unit k C)
    (d := fun x => ribbonScalarDim k θ x.out) (θ := fun x => twistScalar k θ x.out)
    hdet (SimpleClass.dual_involutive k) (SimpleClass.fusionCoeff_dual_unit k)
    (SimpleClass.fusionCoeff_dual_frobenius k) (fun x y z => fusionCoeff_comm k x.out y.out z.out)
    (sMatrix_mul_sMatrix k θ h.1) (sMatrix_symm k θ) (sMatrix_unit_right k θ)
    (h.sMatrix_dual_dual k) (fun x => ribbonScalarDim_ne_zero k θ x.out)
    (h.ribbonScalarDim_dual_out k) (ribbonScalarDim_unit_out k θ h.1)
    (h.1.twistScalar_mul_twistScalar_mul_sMatrix k) (h.twistScalar_dual_out k)
    (h.1.twistScalar_unit_out k) (twistScalar_out_ne_zero k θ)

/-- The second relation of EGNO Theorem 8.16.1: `S^4 = dim(C)^2`, for a ribbon structure on a
braided fusion category with invertible S-matrix, where `dim(C)` is the sum of the squares of
the dimensions of the simple objects. -/
theorem IsRibbon.sMatrix_pow_four {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ)
    (hdet : IsUnit (sMatrix k θ).det) :
    sMatrix k θ ^ 4 = premodularDim k θ ^ 2 •
      (1 : Matrix (SimpleClass C) (SimpleClass C) k) := by
  rw [IsPremodular.premodularDim_eq_sum k ⟨inferInstance, h⟩]
  exact ModularData.S_pow_four (N := fun x y z : SimpleClass C =>
      fusionCoeff k x.out y.out z.out) (dual := SimpleClass.dual k) (one := SimpleClass.unit k C)
    (d := fun x => ribbonScalarDim k θ x.out)
    hdet (SimpleClass.dual_involutive k) (SimpleClass.fusionCoeff_dual_unit k)
    (SimpleClass.fusionCoeff_dual_frobenius k) (fun x y z => fusionCoeff_comm k x.out y.out z.out)
    (sMatrix_mul_sMatrix k θ h.1) (sMatrix_symm k θ) (sMatrix_unit_right k θ)
    (h.sMatrix_dual_dual k) (fun x => ribbonScalarDim_ne_zero k θ x.out)
    (h.ribbonScalarDim_dual_out k) (ribbonScalarDim_unit_out k θ h.1)

end Modular

section IsModular

variable [IsAlgClosed k] [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]

/-- **The relations of the modular group** (EGNO Theorem 8.16.1) in a modular category over an
algebraically closed field: `(S T)^3 = τ⁻ S^2`, where `T` is the diagonal matrix of the inverse
twists and `τ⁻` the Gauss sum of the inverse twists. -/
theorem IsModular.sMatrix_mul_tMatrix_pow_three {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) :
    (sMatrix k θ * tMatrix k θ) ^ 3 = gaussSum k θ (-1) • sMatrix k θ ^ 2 :=
  have := h.1.1
  h.1.2.sMatrix_mul_tMatrix_pow_three k (h.isUnit_det_sMatrix k)

/-- **The relations of the modular group** (EGNO Theorem 8.16.1) in a modular category over an
algebraically closed field: `S^4 = dim(C)^2`, where `dim(C)` is the sum of the squares of the
dimensions of the simple objects. -/
theorem IsModular.sMatrix_pow_four {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) :
    sMatrix k θ ^ 4 = premodularDim k θ ^ 2 •
      (1 : Matrix (SimpleClass C) (SimpleClass C) k) :=
  have := h.1.1
  h.1.2.sMatrix_pow_four k (h.isUnit_det_sMatrix k)

end IsModular

end TensorCat
