import Canon.HigherFusion.GappedBoundary.CatCPresentation
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.CompleteObjects
import Canon.Lemmas.Supplements.HomotopyBicategory.Arrows

/-!
# The labels of a presentation of `Cat_ℂ` in the homotopy 2-category

In a presentation of `Cat_ℂ` right exact linear functors label the 1-morphisms of `K⟨1⟩` and natural
transformations its 2-morphisms.  Between two labelled objects this is an equivalence with the
category of 1-morphisms of the homotopy 2-category, and it takes composition of functors and
horizontal composition of transformations to those of the homotopy 2-category.

## Main definitions and results

* `Supplements.CatC.label P A B`: the labels, as a functor.
* `Supplements.CatC.isEquivalence_label`: it is an equivalence.
* `Supplements.CatC.nonempty_compIso`: it takes horizontal composition to horizontal composition.
-/

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace HigherFusion CobordismLurie
  LabelledSimplex
open FurtherTheory.FusionLoops.HigherCat (isCompleteNFoldSegal_homSpace
  isEquivalentObj_iff_of_isCompleteNFoldSegal)

noncomputable section

namespace Supplements.CatC

variable {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2} (P : CatCPresentation K)

include P in
/-- The cells of a presented `Cat_ℂ` are a 2-fold Segal space. -/
theorem isNFoldSegal_cells : IsNFoldSegal (catCCells K) :=
  isNFoldSegal_of_complete (P.monoidal.2 (1 : ℕ))

/-- The category of arrows between two objects, with the classes of 2-morphisms. -/
abbrev Arrows (x y : (catCCells K).Obj) : Type 1 :=
  HomCat (isNFoldSegal_cells P) x y

/-- Its comparison with the homotopy category of the mapping object. -/
abbrev toHo (x y : (catCCells K).Obj) : Arrows P x y ⥤ hoCat ((catCCells K).homSpace x y) :=
  FirstHoCat.toHoCat

instance (x y : (catCCells K).Obj) : (toHo P x y).IsEquivalence :=
  FirstHoCat.isEquivalence_toHoCat

/-- The class of the 2-morphism labelled by a natural transformation. -/
def twoClass {A B : CatCObj} {F G : A ⟶ B} (η : F ⟶ G) :
    (⟨P.one F⟩ : Arrows P (P.obj A) (P.obj B)) ⟶ ⟨P.one G⟩ :=
  SSet.π₀.mk (P.two η)

/-- The labels of right exact linear functors and natural transformations, as a functor to the
category of arrows. -/
def arrowLabel (A B : CatCObj) : (A ⟶ B) ⥤ Arrows P (P.obj A) (P.obj B) where
  obj F := ⟨P.one F⟩
  map η := twoClass P η
  map_id F := (toHo P _ _).map_injective
    ((P.isCatC.two_id F).trans ((toHo P _ _).map_id _).symm)
  map_comp η θ := (toHo P _ _).map_injective ((P.isCatC.two_comp η θ).symm.trans
    ((toHo P _ _).map_comp (twoClass P η) (twoClass P θ)).symm)

instance isEquivalence_arrowLabel (A B : CatCObj) : (arrowLabel P A B).IsEquivalence where
  faithful := ⟨fun h => (P.isCatC.two_bijective _ _).1 (congrArg (toHo P _ _).map h)⟩
  full := ⟨fun u => by
    obtain ⟨η, hη⟩ := (P.isCatC.two_bijective _ _).2 ((toHo P _ _).map u)
    exact ⟨η, (toHo P _ _).map_injective hη⟩⟩
  essSurj := ⟨fun y => by
    obtain ⟨F, hF⟩ := P.isCatC.one_essSurj y.obj
    have h := isCompleteNFoldSegal_homSpace (P.monoidal.2 (1 : ℕ)) (P.obj A) (P.obj B)
    have := h.2.1 (zeroIndex 1)
    exact ⟨F, FirstHoCat.nonempty_iso_of_π₀_eq
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal h _ _).1 hF)⟩⟩

/-- The labels as a functor to the category of 1-morphisms of the homotopy 2-category. -/
def label (A B : CatCObj) :
    (A ⟶ B) ⥤ level (simplexDiagram (isNFoldSegal_cells P)).toFunctor (pair (P.obj A) (P.obj B)) :=
  arrowLabel P A B ⋙ toHom (isNFoldSegal_cells P) _ _

/-- The labels are an equivalence between the category of right exact linear functors and natural
transformations and the category of 1-morphisms between two labelled objects. -/
instance isEquivalence_label (A B : CatCObj) : (label P A B).IsEquivalence :=
  inferInstanceAs (arrowLabel P A B ⋙ toHom (isNFoldSegal_cells P) _ _).IsEquivalence

/-- The labels take composition of functors and horizontal composition of transformations to those
of the homotopy 2-category: composing before and after labelling are naturally isomorphic. -/
theorem nonempty_compIso (A B C : CatCObj) :
    Nonempty ((label P A B).prod (label P B C) ⋙
        (isSegalDiagram_simplexDiagram (isNFoldSegal_cells P)).compFunctor _ _ _ ≅
      Functor.uncurry.obj (precomposing A B C) ⋙ label P A C) := by
  obtain ⟨t, a, b, c, h⟩ := P.isCatC.composition A B C
  exact nonempty_iso_of_witnesses (isNFoldSegal_cells P) _ _ _ (arrowLabel P A B)
    (arrowLabel P B C) (arrowLabel P A C) (Functor.uncurry.obj (precomposing A B C)) t a b c
    fun f => h f.1 f.2

end Supplements.CatC

end
