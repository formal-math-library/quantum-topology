import Canon.RingTheory.HopfAlgebra.PointDerivation
import Canon.RingTheory.HopfAlgebra.SpecialLinearGroup
import Mathlib.Algebra.DualNumber

/-!
# Off-diagonal tangent vectors of `SL₂`

## Main results

* `StatementNotions.exists_offDiagonal_tangent`: every off-diagonal matrix is a tangent vector of
  `SL₂` at the unit.
-/

noncomputable section

open Coalgebra Matrix HopfAlgebra TensorProduct

namespace StatementNotions

/-- The tangent vector at the unit of `SL₂` given by the point `!![1, a ε; b ε, 1]`. -/
theorem exists_offDiagonal_tangent (a b : ℚ) :
    ∃ ξ : PointDerivation ℚ (SpecialLinearFunctions ℚ 2), ∀ i j,
      PointDerivation.toForm ℚ _ ξ (SpecialLinearFunctions.entry ℚ 2 i j) =
        !![0, a; b, 0] i j := by
  let N : Matrix (Fin 2) (Fin 2) (DualNumber ℚ) :=
    !![1, TrivSqZeroExt.inr a; TrivSqZeroExt.inr b, 1]
  have hN : N.det = 1 := by simp [N, Matrix.det_fin_two]
  let F := SpecialLinearFunctions.lift (k := ℚ) N hN
  have hF : (TrivSqZeroExt.fstHom ℚ ℚ ℚ).comp F =
      Bialgebra.counitAlgHom ℚ (SpecialLinearFunctions ℚ 2) :=
    SpecialLinearFunctions.algHom_ext fun i j => by
      show TrivSqZeroExt.fst (F _) = SpecialLinearFunctions.counitAlg ℚ 2 _
      rw [SpecialLinearFunctions.counitAlg_entry, SpecialLinearFunctions.lift_entry]
      fin_cases i <;> fin_cases j <;> simp [N]
  have h1 : ∀ x, (F x).fst = counit (R := ℚ) x := fun x => DFunLike.congr_fun hF x
  refine ⟨PointDerivation.mk (TrivSqZeroExt.sndHom ℚ ℚ ∘ₗ F.toLinearMap) fun x y => by
    simp [h1], fun i j => ?_⟩
  simp only [PointDerivation.toForm_mk, LinearMap.comp_apply, AlgHom.toLinearMap_apply, F,
    SpecialLinearFunctions.lift_entry, TrivSqZeroExt.sndHom_apply]
  fin_cases i <;> fin_cases j <;> simp [N]

end StatementNotions

end
