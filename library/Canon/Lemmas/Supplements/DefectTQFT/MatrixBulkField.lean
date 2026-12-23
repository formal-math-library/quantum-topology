import Canon.DefectTQFT.FRS.BoundaryFields
import Canon.Lemmas.TensorCat.FRS.FGFrobenius
import Mathlib.Data.Matrix.Basis

/-!
# Bulk fields of a matrix algebra

A bulk field is a morphism of bimodules. For the matrix algebra, whose centre are the scalars, this
makes every bulk field a scalar, whatever its two objects are.

## Main results

* `Supplements.MatrixBulkField.exists_smul`: bulk fields of the matrix algebra are scalars.
* `Supplements.MatrixBulkField.exists_notMem`: not every morphism is a bulk field.
-/

open CategoryTheory MonoidalCategory DefectTQFT TensorProduct

namespace Supplements.MatrixBulkField

/-- The algebra of two by two matrices. -/
abbrev matrixAlgebra : FGModuleCat ℚ := FGModuleCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)

/-- Its multiplication. -/
noncomputable abbrev matrixMonObj : MonObj matrixAlgebra := FGModuleCat.matrixFrobenius.toMonObj

attribute [local instance] matrixMonObj

/-- A bulk field of the matrix algebra multiplies the matrices by a number, which depends on the
vectors of the two objects. -/
theorem exists_smul {U V : FGModuleCat ℚ} {φ : (U ⊗ matrixAlgebra) ⊗ V ⟶ matrixAlgebra}
    (hφ : φ ∈ bulkFields ℚ matrixAlgebra U V) (u : U) (v : V) :
    ∃ c : ℚ, ∀ a : Matrix (Fin 2) (Fin 2) ℚ, φ.hom.hom ((u ⊗ₜ[ℚ] a) ⊗ₜ[ℚ] v) = c • a := by
  have hl (a b : Matrix (Fin 2) (Fin 2) ℚ) : a * φ.hom.hom ((u ⊗ₜ[ℚ] b) ⊗ₜ[ℚ] v) =
      φ.hom.hom ((u ⊗ₜ[ℚ] (a * b)) ⊗ₜ[ℚ] v) :=
    congrArg (fun g => g.hom.hom (a ⊗ₜ[ℚ] ((u ⊗ₜ[ℚ] b) ⊗ₜ[ℚ] v))) hφ.1
  have hr (a b : Matrix (Fin 2) (Fin 2) ℚ) : φ.hom.hom ((u ⊗ₜ[ℚ] a) ⊗ₜ[ℚ] v) * b =
      φ.hom.hom ((u ⊗ₜ[ℚ] (a * b)) ⊗ₜ[ℚ] v) :=
    congrArg (fun g => g.hom.hom (((u ⊗ₜ[ℚ] a) ⊗ₜ[ℚ] v) ⊗ₜ[ℚ] b)) hφ.2
  have hc (a : Matrix (Fin 2) (Fin 2) ℚ) :
      Commute a (φ.hom.hom ((u ⊗ₜ[ℚ] (1 : Matrix (Fin 2) (Fin 2) ℚ)) ⊗ₜ[ℚ] v)) := by
    rw [Commute, SemiconjBy, hl, hr, mul_one, one_mul]
  obtain ⟨c, h⟩ := Matrix.mem_range_scalar_iff_commute_single'.2 fun i j => hc _
  refine ⟨c, fun a => ?_⟩
  rw [← one_mul a, ← hr, ← h, one_mul]
  simp [Matrix.smul_eq_diagonal_mul]

/-- Without the condition on the actions this fails: some morphism is no bulk field. -/
theorem exists_notMem : ∃ φ : (𝟙_ (FGModuleCat ℚ) ⊗ matrixAlgebra) ⊗ 𝟙_ (FGModuleCat ℚ) ⟶
    matrixAlgebra, φ ∉ bulkFields ℚ matrixAlgebra (𝟙_ (FGModuleCat ℚ)) (𝟙_ (FGModuleCat ℚ)) := by
  let f : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
    (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℚ ℚ).toLinearMap
  refine ⟨(ρ_ _).hom ≫ (λ_ matrixAlgebra).hom ≫ FGModuleCat.ofHom f, fun h => ?_⟩
  obtain ⟨c, hc⟩ := exists_smul h (1 : ℚ) (1 : ℚ)
  have h1 (a : Matrix (Fin 2) (Fin 2) ℚ) : a.transpose = c • a := by
    refine (Eq.trans ?_ (hc a))
    change _ = f ((λ_ matrixAlgebra).hom.hom.hom ((1 : ℚ) • ((1 : ℚ) ⊗ₜ[ℚ] a)))
    rw [one_smul]
    change _ = f ((1 : ℚ) • a)
    rw [one_smul]
    rfl
  have h2 := congrFun (congrFun (h1 !![0, 1; 0, 0]) 1) 0
  simp at h2

end Supplements.MatrixBulkField
