import Canon.Lemmas.PrTensor.Proofs.Labelling.TensCells
import Canon.Lemmas.PrTensor.Proofs.Labelling.Transport
import Canon.Lemmas.PrTensor.Proofs.MoritaPr.Unique
import Canon.PrTensor.Presentation.Proofs.Model.Bridge.CompositeFamily
import Canon.PrTensor.Presentation.Proofs.Model.Bridge.Model

/-!
# Strings of algebras that label a completion

Let a diagram of strings have the cells of the 3-category of tensor categories.  If these cells
label a diagram of uple Segal spaces, the ends of strings over a point go to one component, and the
completions of the underlying fold Segal spaces are the Morita 3-category of algebras in `Pr`, these
completions are equivalent to a functor that is presented as the 3-category of tensor categories.

## Main results

* `PrTensor.Labelling.LabelsStrings`: the labelling.
* `PrTensor.Labelling.LabelsStrings.exists_tensPresentation`: the presentation.
-/

universe u v

open CategoryTheory Simplicial Opposite Canon.MultiSimplicialSpace
open Canon hiding objPoint
open Canon.GammaSpace hiding anchored anchorObj
open HigherCat (underlyingSegal NUpleSimplicialSpace IsSymmetricMonoidalComplete)
open HigherCat.Bridge
open ComparisonTheorems.TCPresentation (onObject levelTrans
  isSymmetricMonoidalCompleteNFoldSegalSpace_of_ofGammaSpace)
open BraidedDualizability.BrTensModel
open BraidedDualizability.BrTensModel.Universe
open BraidedDualizability.BrTensModel.Universe.GammaSpace
open BraidedDualizability.BrTensModel.Universe.TensorMoritaDiagram
open BraidedDualizability.BrTensModel.Small (UTrans)
open BraidedDualizability.TensModel

namespace PrTensor.Labelling

variable {k : Type u} [Field k] {P : Universe.TensorMoritaDiagram.{u + 1}} (d : CellData k P)

/-- A natural family of maps from the anchored strings of a diagram is a labelling by the cells of
tensor categories when the images of the cells exhaust its target, their ends are Kan fibrations and
the ends of a string over a point go to one component. -/
structure LabelsStrings {T : GammaSpace.{v} 3} (U : UTrans (anchored P.stringSpace) T) : Prop where
  /-- The ends of the cells are Kan fibrations. -/
  hasFibrantEnds : ((ofTens d.cells.anchor).map (levelTrans U 1)).HasFibrantEnds
  /-- The cells exhaust the space. -/
  isExhaustive : ((ofTens d.cells.anchor).map (levelTrans U 1)).IsExhaustive
  /-- The ends of a string over a point go to one component. -/
  joinsEnds (f : P.cat 1 0 1) :
    SSet.π₀.mk (onObject (levelTrans U 1)
        (anchorObj (objPoint ((P.restrB 1 0 (SimplexCategory.δ 1)).obj f) :
          (P.stringSpace.level 1).Object))) =
      SSet.π₀.mk (onObject (levelTrans U 1)
        (anchorObj (objPoint ((P.restrB 1 0 (SimplexCategory.δ 0)).obj f) :
          (P.stringSpace.level 1).Object)))

variable {d} {Y B : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{u + 2} 3}
  {U : UTrans (anchored P.stringSpace) (toGammaSpace Y)} (hU : LabelsStrings d U)
  (h : P.IsStringDiagram) (kY : ∀ m M, SSet.KanComplex ((Y.obj m).obj M))
  (hY : ∀ m, HigherCat.IsNUpleSegal (Y.obj m)) (j : Y ⋙ underlyingSegal 3 ⟶ B)
  (hj : ∀ m, HigherCat.IsCompletion (j.app m)) (hB : IsSymmetricMonoidalComplete B)
  (hM : IsMoritaPr k 1 B)

include hU h kY hY j hj hB hM

/-- If the completions of the fold Segal spaces underlying a diagram of uple Segal spaces labelled
by the cells of tensor categories are the Morita 3-category of algebras in `Pr`, they are levelwise
equivalent to a functor in the universe of the strings that is presented as the 3-category of tensor
categories. -/
theorem LabelsStrings.exists_tensPresentation :
    ∃ A : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 3,
      Nonempty (TensPresentation k A) ∧ IsLevelwiseEquivalent A B := by
  let J : Set (((anchored P.stringSpace).level 1).Object ×
      ((anchored P.stringSpace).level 1).Object) := Set.range fun f : P.cat 1 0 1 ↦
    (anchorObj (objPoint ((P.restrB 1 0 (SimplexCategory.δ 1)).obj f) :
      (P.stringSpace.level 1).Object), anchorObj (objPoint
        ((P.restrB 1 0 (SimplexCategory.δ 0)).obj f) : (P.stringSpace.level 1).Object))
  have hJ : IsLabelling (ofTens d.cells.anchor) J U :=
    ⟨hU.hasFibrantEnds, hU.isExhaustive, by
      rintro _ ⟨f, rfl⟩
      exact hU.joinsEnds f⟩
  obtain ⟨Z, F, hZ, hA, hE, hJ, hZB⟩ := hJ.exists_model.{u + 2, u + 1, u + 2} kY hY j hj hB
    (map_ofTens_toGlobular d.cells.anchor)
  have hE' := isExhaustive_of_ofTens
    (ofTens_map F (d.cells.anchor.map (toGlobular P.stringSpace)) ▸ hE)
  rw [TensCells.map_map] at hE'
  let M := d.modelOfMap h hZ (isSymmetricMonoidalCompleteNFoldSegalSpace_of_ofGammaSpace hZ hA)
    (fun f ↦ hJ _ _ ⟨f, rfl⟩) hE'
  exact ⟨ofGammaSpace M.category.space, M.nonempty_tensPresentation (TensCells.matchesComposition
    M.isCompleteNFoldSegal_value M.functorComposition M.bimoduleComposition M.labelsIdentities
      M.isInjectivelyFibrant) (hM.of_isLevelwiseEquivalent (fun m K ↦ (hA.2 m).2.1 K.unop) hZB),
    hZB⟩

end PrTensor.Labelling
