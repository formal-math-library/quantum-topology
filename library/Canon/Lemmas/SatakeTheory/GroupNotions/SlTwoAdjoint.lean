/-
The matrix of the adjoint representation of `SL₂`.
-/
import Canon.LanglandsStatement.Satake.Realisation
import Canon.Lemmas.LanglandsTheory.RunDetExamples.AdjointTwist

/-!
# The adjoint representation of `SL₂` as a matrix

In the basis `e, h, f` of its tangent vectors the adjoint representation of `SL₂` has a matrix of
quadratic polynomials in the entries of the group. Together with the standard representation it
realises `SL₂` as a group of matrices.

## Main definitions

* `SatakeTheory.slTwoAdjoint`: the matrix.
* `SatakeTheory.slTwoRealisation`: the realisation.

## Main results

* `SatakeTheory.coact_sl2Basis`: the adjoint coaction in the basis `e, h, f`.
-/

noncomputable section

namespace SatakeTheory

open HopfAlgebra HopfAlgebra.SpecialLinearFunctions LanglandsTheory.RunDetExamples LanglandsStatement
  TensorProduct WithConv

variable (k : Type) [Field k]

/-- The matrix of the adjoint representation of `SL₂` in the basis `e, h, f`: its columns are the
coordinates of `g e g⁻¹`, `g h g⁻¹` and `g f g⁻¹`. -/
def slTwoAdjoint : Matrix (Fin 3) (Fin 3) (SpecialLinearFunctions k 2) :=
  !![entry k 2 0 0 ^ 2, -(2 * entry k 2 0 0 * entry k 2 0 1), -entry k 2 0 1 ^ 2;
    -(entry k 2 0 0 * entry k 2 1 0), entry k 2 0 0 * entry k 2 1 1 + entry k 2 0 1 * entry k 2 1 0,
      entry k 2 0 1 * entry k 2 1 1;
    -entry k 2 1 0 ^ 2, 2 * entry k 2 1 0 * entry k 2 1 1, entry k 2 1 1 ^ 2]

/-- The adjoint coaction of `SL₂` in the basis `e, h, f`. -/
theorem coact_sl2Basis (i : Fin 3) :
    (adjointComodule k (SpecialLinearFunctions k 2)).coact (sl2Basis k i) =
      ∑ a, sl2Basis k a ⊗ₜ[k] slTwoAdjoint k a i := by
  apply (TensorProduct.comm k _ _).injective
  apply entryValues_injective
  have h := entryValues_coefficientTwist (toConv (AlgHom.id k (SpecialLinearFunctions k 2)))
    ((1 : SpecialLinearFunctions k 2) ⊗ₜ[k] sl2Basis k i)
  rw [LanglandsTheory.coefficientTwist_tmul, one_smul, entryValues_tmul, one_smul,
    tangentMatrix_sl2Basis] at h
  have hid : ∀ z : adjointComodule k (SpecialLinearFunctions k 2) ⊗[k] SpecialLinearFunctions k 2,
      (AlgHom.id k (SpecialLinearFunctions k 2)).toLinearMap.lTensor _ z = z :=
    fun z => LinearMap.lTensor_id_apply _ _ z
  rw [ofConv_toConv, hid] at h
  refine h.trans ?_
  rw [map_sum, map_sum]
  simp only [TensorProduct.comm_tmul, entryValues_tmul, tangentMatrix_sl2Basis, Fin.sum_univ_three]
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [slTwoAdjoint, generic, Matrix.mul_apply, Matrix.adjugate_fin_two, Fin.sum_univ_two] <;>
    ring

/-- `SL₂` realised by its standard representation and the adjoint matrix. -/
def slTwoRealisation : MatrixRealisation k (SpecialLinearFunctions k 2) where
  count := 2
  size := fun
    | 0 => 2
    | 1 => 3
  coeff := fun
    | 0 => entry k 2
    | 1 => slTwoAdjoint k
  isComatrix := fun
    | 0 => ⟨comulAlg_entry k 2, fun i j => (counitAlg_entry k 2 i j).trans Matrix.one_apply⟩
    | 1 => by
      have h : FDComod.coeff (adjointComodule k (SpecialLinearFunctions k 2)) (sl2Basis k) =
          slTwoAdjoint k := by
        funext a i
        rw [FDComod.coeff, coact_sl2Basis, map_sum]
        simp [FDComod.coordTensor_basis_tmul]
      exact h ▸ FDComod.isComatrix_coeff (adjointComodule k _) (sl2Basis k)
  generates := by
    refine eq_top_iff.2 ?_
    rintro f -
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective k _ f
    change SpecialLinearFunctions.mk k 2 p ∈ _
    induction p using MvPolynomial.induction_on with
    | C r => exact (AlgHom.commutes (SpecialLinearFunctions.mk k 2) r).symm ▸
        Subalgebra.algebraMap_mem _ r
    | add p q hp hq => exact map_add (SpecialLinearFunctions.mk k 2) p q ▸ add_mem hp hq
    | mul_X p ij hp =>
      rw [map_mul]
      exact mul_mem hp (Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨(0 : Fin 2), Set.mem_iUnion.2
        ⟨ij.1, Set.mem_iUnion.2 ⟨ij.2, Or.inl rfl⟩⟩⟩))

end SatakeTheory

end
