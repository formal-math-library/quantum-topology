import Canon.Lemmas.Links3.Proofs.TensorMorita.Model
import Canon.TensorCat.TC.Presentation.Proofs.ZeroUniverse.Flip
import Canon.TensorCat.TC.Presentation.Proofs.ZeroUniverse.SymmetryModel

/-!
# The cell data of the Morita 3-category in the proofs and officially

A condition on level diagrams, whose strings form a diagram of categories, and the cells of finite
tensor categories in this diagram give a model of the Morita 3-category.  Its cells give an official
presentation of the 3-category of finite tensor categories.

## Main results

* `exists_presentation_moritaCellData`: a presentation with the cells of the data as its labels.
-/

noncomputable section

open CategoryTheory HigherCat HigherCat.Bridge TensorCat Canon
open FusionFieldTheory.ZeroUniverse
open Canon.MultiSimplicialSpace (Object mapHom)

namespace Published3.Links.TensorMoritaCellData

open TensorMoritaModel

variable (k : Type) [Field k] [PerfectField k]

/-- **The cell data.** The model of the Morita 3-category that they give presents the 3-category of
finite tensor categories, with the cells of the data as its labels, if its space is this
3-category. -/
theorem exists_presentation_moritaCellData :
    let T := (moritaCellData k).tensorMoritaModel moritaCondition.isStringDiagram
      (moritaStrings.isSegalDiagram k)
    ComparisonTheorems.TCPresentation.IsTC k (ofGammaSpace T.category.space) →
      ∃ P : TCPresentation k (ofGammaSpace T.category.space),
        presentationLabels P = modelLabels T := by
  intro T hT
  let d := moritaCellData k
  let ψ := (moritaStrings k).anchoredMap
  let L := (Functor.curry.map ψ).app (SegalGamma.mk 2)
  have hA := isSymmetricMonoidalComplete_ofGammaSpace T.category.symmetricMonoidal
  refine (exists_presentation_iff T hT).2 (isSymmetricTensorFamily_of_cells T.cells hA.1
    (isCompleteNFoldSegal_one T) T.bimoduleComposition.1
    (fun C C' Q e => Object.map L (d.productCells.anchor.objProd e)) (fun e => ?_)
    (fun e => map_objProd_exchange d (restrGamma_exchange_objProd e))
    (fun C C' Q D D' Q' eC eD M M' R e =>
      Object.map (mapHom L _ _) (d.productCells.anchor.bimoduleProd e))
    fun e => mapCell₁_map_bimoduleProd d.productCells.anchor ψ e)
  obtain ⟨e₁, e₂, e₃⟩ := d.productCells.anchor.faces_objProd e
  exact ⟨map_levelMap_of_levelMap ψ _ e₁, map_levelMap_of_levelMap ψ _ e₂,
    map_levelMap_of_levelMap ψ _ e₃⟩

end Published3.Links.TensorMoritaCellData
