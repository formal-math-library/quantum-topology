import Canon.Lemmas.Khovanov.Odd.WedgeBasis
import Canon.OblomkovRozansky.KoszulMatrices.Sanity

/-!
# The sign of the correction of the blob

The matrix of the blob determines the change of `θ₁` along the radical of the first copy.
-/

noncomputable section

open Matrix MatrixFactorization FurtherTheory

namespace OblomkovRozansky.KoszulMatricesSanity

open TwoStrands

variable {χ : Root 2 2 → StrongGroup (GL (Fin 2) ℂ) 2 2 → ℂˣ}
  {X : MixedFactorization (configurationSpace 2 2) (potential 2)}

/-- The coefficient of `θ₂` in the correction `θ₁ ↦ κ θ₂`. -/
theorem correctionCoeff_of_change {a b : Root 2 2 → (configurationSpace 2 2).Point → ℂ}
    {κ : (configurationSpace 2 2).Point → ℂ} {P : KoszulPresentation a b (weightAction χ) X}
    (h : P.HasCorrections (change κ)) (z : (configurationSpace 2 2).Point) :
    correctionCoeff P matrixRoot matrixRoot ownRoot z = κ z := by
  have h1 : generatorChange matrixRoot ownRoot ((Pi.basisFun ℂ _).ExteriorAlgebra {matrixRoot}) =
      (Pi.basisFun ℂ _).ExteriorAlgebra {ownRoot} := by
    rw [KhovanovOdd.basis_wedge_singleton, KhovanovOdd.basis_wedge_singleton,
      generatorChange_apply, show ExteriorAlgebra.ι ℂ (Pi.basisFun ℂ (Root 2 2) matrixRoot) =
        CliffordAlgebra.ι 0 (Pi.basisFun ℂ (Root 2 2) matrixRoot) from rfl,
      CliffordAlgebra.contractLeft_ι]
    simp
  rw [correctionCoeff, h _ (Finset.singleton_ne_empty _), LinearEquiv.symm_apply_apply, change,
    Forms.single_apply_self]
  simp [h1]

/-- So no factorization has this matrix and the opposite correction. -/
theorem blob_opposite_change
    (P : KoszulPresentation (column (fun z => framedX z 1 0) fun z => transition z 1 0 * tildeX z)
      (column yEntry fun z => z.Y 1 0 1 / (transition z).det) (weightAction χ) X) :
    ¬ P.HasCorrections (change fun z => -(2 * transition z 1 0 * transition z 0 0)) := by
  intro h
  let z : (configurationSpace 2 2).Point :=
    (⟨0, ![1, Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, 1] (by simp)],
      fun _ => !![0, 1; 0, 0], fun _ i j h => by fin_cases i <;> fin_cases j <;> simp_all⟩ :
      ConfigPoint 2 2)
  have hu : transition z = !![1, 0; 1, 1] := by
    simp [transition, z, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  have hx : framedX z = 0 := by simp [framedX, z]
  have hy : z.Y 0 0 1 = 1 ∧ z.Y 1 0 1 = 1 := by simp [z]
  have h1 := blob_change P (z := z) (by simp [hx]) (by simp [tildeX, hx])
    (by simp [yEntry, hu, hy]) (by simp [hu, hy])
  rw [correctionCoeff_of_change h] at h1
  norm_num [hu] at h1

end OblomkovRozansky.KoszulMatricesSanity
