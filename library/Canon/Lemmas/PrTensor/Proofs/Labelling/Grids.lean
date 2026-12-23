import Canon.Lemmas.PrTensor.Proofs.Labelling.Presentation

/-!
# Grids of algebras that label a completion

Let a diagram of categories of strings of grids have the cells of a sub-4-category of `BrTens`, with
their composites and products.  If these cells label a diagram of uple Segal spaces and the ends of
invertible strings over a point go to one component, the completions of the underlying fold Segal
spaces are labelled by this sub-4-category.

## Main results

* `PrTensor.Labelling.LabelsGrids`: the labelling.
* `PrTensor.Labelling.LabelsGrids.exists_brTensLabels`: the labels of the completions.
-/

universe u v

open CategoryTheory Simplicial Opposite Canon Canon.MultiSimplicialSpace Canon.GammaSpace
open HigherCat (underlyingSegal NUpleSimplicialSpace IsSymmetricMonoidalComplete)
open HigherCat.Bridge
open ComparisonTheorems.TCPresentation (Cells onObject levelTrans)
open BraidedDualizability.BrTensModel BraidedDualizability.BrTensModel.GridDiagram
open BraidedDualizability.BrTensModel.Small (UTrans)

namespace PrTensor.Labelling

variable {k : Type u} [Field k] {S : SubBrTens k} {G : GridDiagram.{u + 1}} (L : CellLabels4 S G)

/-- A natural family of maps from the vertices of the spaces of strings of grids is a labelling by
the cells of a sub-4-category of `BrTens` when the images of the cells exhaust its target, their
ends are Kan fibrations and the ends of an invertible string over a point go to one component. -/
structure LabelsGrids {T : GammaSpace.{v} 4} (U : UTrans G.constantPoints T) : Prop where
  /-- The ends of the cells are Kan fibrations. -/
  hasFibrantEnds : ((ofStrict L.cells).map (levelTrans U 1)).HasFibrantEnds
  /-- The cells exhaust the space. -/
  isExhaustive : ((ofStrict L.cells).map (levelTrans U 1)).IsExhaustive
  /-- The ends of an invertible string over a point go to one component. -/
  joinsEnds (f : G.cat 1 0 0 1) (hf : Universe.IsInvertibleString
      (G.column (Canon.SegalGamma.mk 1) (op ⦋0⦌) (op ⦋0⦌)) f) :
    SSet.π₀.mk (onObject (levelTrans U 1)
        (objectConstantPoint ((G.restrS 1 0 0 (SimplexCategory.δ 1)).obj f))) =
      SSet.π₀.mk (onObject (levelTrans U 1)
        (objectConstantPoint ((G.restrS 1 0 0 (SimplexCategory.δ 0)).obj f)))

variable {L}

/-- The category of vector spaces goes to the component of the image of a grid over no point. -/
theorem LabelsGrids.exists_isLabelling {T : GammaSpace.{v} 4} {U : UTrans G.constantPoints T}
    (hU : LabelsGrids L U) (P : L.Products) :
    ∃ e, IsLabelling (ofStrict L.cells)
      {(Object.map (Canon.GammaSpace.unitMap G.constantPoints) e,
        L.cells.obj ⟨BrTensCat.vect k, S.obj_vect⟩)} U := by
  let φ : (Canon.SegalGamma.mk 1, op ⦋0⦌, op ⦋0⦌, op ⦋0⦌) ⟶
      (Canon.SegalGamma.mk 0, op ⦋0⦌, op ⦋0⦌, op ⦋0⦌) := (⟨fun _ ↦ none⟩, 𝟙 _, 𝟙 _, 𝟙 _)
  let x := (G.map φ).toFunctor.obj (L.obj ⟨BrTensCat.vect k, S.obj_vect⟩)
  refine ⟨objectConstantPoint x, hU.hasFibrantEnds, hU.isExhaustive, ?_⟩
  rintro _ rfl
  obtain ⟨f, hf, h₁, h₀⟩ := P.exists_unit x
  have h := hU.joinsEnds f hf
  rw [h₁, h₀] at h
  refine Eq.trans (congrArg (fun y ↦ SSet.π₀.mk (onObject (levelTrans U 1) y)) ?_) h
  exact Subtype.ext (ComposableArrows.ext₀ (congrArg Core.mk (ComposableArrows.ext₀ rfl)))

/-- The completions of the fold Segal spaces underlying a diagram of uple Segal spaces labelled by
the cells of a sub-4-category of `BrTens` in grids are levelwise equivalent to a functor in the
universe of the grids that is labelled by this sub-4-category. -/
theorem LabelsGrids.exists_brTensLabels
    {Y B : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{u + 2} 4}
    {U : UTrans G.constantPoints (toGammaSpace Y)} (hU : LabelsGrids L U) (C : L.Composites)
    (P : L.Products) (kY : ∀ m M, SSet.KanComplex ((Y.obj m).obj M))
    (hY : ∀ m, HigherCat.IsNUpleSegal (Y.obj m)) (j : Y ⋙ underlyingSegal 4 ⟶ B)
    (hj : ∀ m, HigherCat.IsCompletion (j.app m)) (hB : IsSymmetricMonoidalComplete B) :
    ∃ A : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4,
      Nonempty (BrTensLabels S A) ∧ IsLevelwiseEquivalent A B := by
  obtain ⟨e, h⟩ := hU.exists_isLabelling P
  exact h.exists_brTensLabels C.cells P.cells e kY hY j hj hB

end PrTensor.Labelling
