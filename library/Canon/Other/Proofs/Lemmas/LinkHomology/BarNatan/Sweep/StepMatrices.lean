import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.FirstMove
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.SecondMove
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.MovieMatrices

/-!
# Matrices of first and second moves

Bar-Natan's maps of the first and second moves and their retractions are matrices of the steps and
of the inverse steps.

## Main results

* `LinkHomology.ReidemeisterOneData.hasMatrix_move`,
  `LinkHomology.ReidemeisterOneData.hasMatrix_unmove`;
* `LinkHomology.ReidemeisterTwoData.hasMatrix_move`,
  `LinkHomology.ReidemeisterTwoData.hasMatrix_unmove`.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory
open VirtualTangleDiagram (ofLinkDiagram)

variable {D E : LinkDiagram} (hD : (ofLinkDiagram D).IsPlanar) (hE : (ofLinkDiagram E).IsPlanar)

namespace ReidemeisterOneData

variable (M : ReidemeisterOneData D E)

/-- Bar-Natan's map of a first move is a matrix of the step. -/
theorem hasMatrix_move :
    (MovieStep.move (.one M)).HasMatrix
      (M.formalEntry ℤ hD hE : allStates ℤ hD ⟶ allStates ℤ hE) := by
  obtain ⟨R, ⟨hg, -⟩, -, -, hentry⟩ := M.exists_retraction ℤ hD hE
  obtain ⟨φ, hφ⟩ := exists_hom_of_matrix hg R.comm_g
  have e : R.g = M.formalEntry ℤ hD hE := funext fun B => funext fun B' => hentry B B'
  exact ⟨e ▸ hg, φ, fun r B B' => (hφ r B B').trans (hentry _ _),
    fun r B B' => (hφ r B B').trans (hentry _ _)⟩

/-- Its retraction is a matrix of the inverse step. -/
theorem hasMatrix_unmove :
    (MovieStep.unmove (.one M)).HasMatrix
      (M.retractEntry ℤ hD hE : allStates ℤ hE ⟶ allStates ℤ hD) := by
  obtain ⟨R, -, ⟨hf, -⟩, hret, -⟩ := M.exists_retraction ℤ hD hE
  obtain ⟨ψ, hψ⟩ := exists_hom_of_matrix hf R.comm_f
  have e : R.f = M.retractEntry ℤ hD hE := funext fun B' => funext fun B => hret B' B
  exact ⟨e ▸ hf, ψ, fun r B' B => (hψ r B' B).trans (hret _ _),
    fun r B' B => (hψ r B' B).trans (hret _ _)⟩

end ReidemeisterOneData

namespace ReidemeisterTwoData

variable (M : ReidemeisterTwoData D E)

/-- Bar-Natan's map of a second move is a matrix of the step. -/
theorem hasMatrix_move :
    (MovieStep.move (.two M)).HasMatrix
      (M.formalEntry ℤ hD hE : allStates ℤ hD ⟶ allStates ℤ hE) := by
  obtain ⟨R, ⟨hg, -⟩, -, -, hentry⟩ := M.exists_retraction ℤ hD hE
  obtain ⟨φ, hφ⟩ := exists_hom_of_matrix hg R.comm_g
  have e : R.g = M.formalEntry ℤ hD hE := funext fun B => funext fun B' => hentry B B'
  exact ⟨e ▸ hg, φ, fun r B B' => (hφ r B B').trans (hentry _ _),
    fun r B B' => (hφ r B B').trans (hentry _ _)⟩

/-- Its retraction is a matrix of the inverse step. -/
theorem hasMatrix_unmove :
    (MovieStep.unmove (.two M)).HasMatrix
      (M.retractEntry ℤ hD hE : allStates ℤ hE ⟶ allStates ℤ hD) := by
  obtain ⟨R, -, ⟨hf, -⟩, hret, -⟩ := M.exists_retraction ℤ hD hE
  obtain ⟨ψ, hψ⟩ := exists_hom_of_matrix hf R.comm_f
  have e : R.f = M.retractEntry ℤ hD hE := funext fun B' => funext fun B => hret B' B
  exact ⟨e ▸ hf, ψ, fun r B' B => (hψ r B' B).trans (hret _ _),
    fun r B' B => (hψ r B' B).trans (hret _ _)⟩

end ReidemeisterTwoData

end Canon.LinkHomology

end
