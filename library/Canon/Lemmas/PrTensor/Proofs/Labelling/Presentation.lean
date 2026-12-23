import Canon.Lemmas.HigherCat.UnderlyingSegalCounit
import Canon.Lemmas.PrTensor.Proofs.Labelling.Cells
import Canon.Lemmas.PrTensor.Proofs.Labelling.SmallModel
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.Presentation

/-!
# Labelled completions have the labels of braided tensor categories

Let the cells of a sub-4-category of `BrTens`, with their composites and products, be cells of a
diagram over finite pointed sets.  The completions of the fold Segal spaces underlying a diagram of
uple Segal spaces that these cells label are labelled by this sub-4-category.

## Main results

* `PrTensor.Labelling.brTensLabelsOfCells`
* `PrTensor.Labelling.IsLabelling.exists_brTensLabels`
-/

universe u v

noncomputable section

open CategoryTheory Opposite Canon Canon.MultiSimplicialSpace Canon.GammaSpace
open HigherCat (underlyingSegal underlyingSegalCounit NUpleSimplicialSpace
  IsSymmetricMonoidalComplete)
open HigherCat.Bridge
open ComparisonTheorems.TCPresentation (Cells ofHom)
open BraidedDualizability.BrTensModel
open BraidedDualizability.BrTensModel.Small (UTrans UHom)

namespace PrTensor.Labelling

variable {k : Type u} [Field k] {S : SubBrTens k}

/-- A complete fold Segal space is the completion of its underlying fold Segal space. -/
theorem isCompletion_counit {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 1)}
    (hX : HigherCat.IsCompleteNFoldSegal X) :
    HigherCat.IsCompletion ((underlyingSegalCounit (n + 1)).app X) :=
  have hU := HigherCat.isNFoldSegal_underlyingSegal (n + 1) X (fun k => hX.2.1 k.unop) hX.1.1
  ⟨hU, hX, HigherCat.isDwyerKanEquivalence_of_forall_isWeakEquivalence _
    (fun K => hU.1.kanComplex_obj 0 K.unop) (fun K => hX.2.1 K.unop)
    (HigherCat.isWeakEquivalence_underlyingSegalCounit_app_app (n + 1) X (fun k => hX.2.1 k.unop)
      hX.1.2)⟩

/-- The category of vector spaces labels a unit object if it goes to the component of the unit. -/
theorem isUnitObj_label_vect {W Z : GammaSpace.{u + 1} 4} {K : StrictCells4 S W}
    (e : (W.level 0).Object) (F : W ⟶ Z) (hA : IsSymmetricMonoidalComplete (ofGammaSpace Z))
    (he : SSet.π₀.mk ((e.map (unitMap W)).map
        ((Functor.curry.map F).app (SegalGamma.mk 1))) =
      SSet.π₀.mk ((K.obj ⟨BrTensCat.vect k, S.obj_vect⟩).map
        ((Functor.curry.map F).app (SegalGamma.mk 1)))) :
    TensorCat.IsUnitObj (ofGammaSpace Z) ((K.map F).globular.labelObj ((completionMap
      (Functor.whiskerLeft (ofGammaSpace Z) (underlyingSegalCounit 4))).app (1 : ℕ))
        ⟨BrTensCat.vect k, S.obj_vect⟩) := by
  refine (K.map F).isUnitObj_globular_labelObj _ _ (isUnitObj_of_π₀_eq _ hA
    (e.map ((Functor.curry.map F).app (SegalGamma.mk 0))) _ (Eq.trans ?_ he) _ rfl)
  have h : (ofGammaSpace Z).map (HigherCat.SegalGamma.unitHom (1 : ℕ)) = unitMap Z :=
    congrArg (Functor.curry.obj Z).map GridDiagram.toCanonGamma_map_unitHom
  rw [h]
  exact congrArg (fun t ↦ SSet.π₀.mk (Object.map t e))
    ((Functor.curry.map F).naturality (⟨Fin.elim0⟩ : SegalGamma.mk 0 ⟶ SegalGamma.mk 1)).symm

/-- The labels of an injectively fibrant symmetric monoidal complete fold Segal space exhausted by
the images of cells with composites and products, if the category of vector spaces goes to the
component of the unit. -/
def brTensLabelsOfCells {W Z : GammaSpace.{u + 1} 4} {K : StrictCells4 S W}
    (C : K.Composites) (P : K.Products) (e : (W.level 0).Object) (F : W ⟶ Z)
    (hZ : IsInjectivelyFibrant Z) (hA : IsSymmetricMonoidalComplete (ofGammaSpace Z))
    (hK : ((ofStrict K).map
      (ofHom ((Functor.curry.map F).app (SegalGamma.mk 1)))).IsExhaustive)
    (he : SSet.π₀.mk ((e.map (unitMap W)).map
        ((Functor.curry.map F).app (SegalGamma.mk 1))) =
      SSet.π₀.mk ((K.obj ⟨BrTensCat.vect k, S.obj_vect⟩).map
        ((Functor.curry.map F).app (SegalGamma.mk 1)))) :
    BrTensLabels S (ofGammaSpace Z) :=
  (isExhaustive_of_ofStrict hK : (K.map F).IsExhaustive).labels hZ
    (Functor.whiskerLeft (ofGammaSpace Z) (underlyingSegalCounit 4))
    (fun m ↦ isCompletion_counit (hA.2 m)) hA (C.map F) (P.map F) (isUnitObj_label_vect e F hA he)

variable {V : GammaSpace.{u + 1} 4} {K : StrictCells4 S V}
  {Y B : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{u + 2} 4} {U : UTrans V (toGammaSpace Y)}

/-- Let cells with composites and products label a diagram of uple Segal spaces, the category of
vector spaces going to the component of the unit.  The completions of the fold Segal spaces
underlying this diagram are levelwise equivalent to a functor in the universe of the cells that is
labelled by the sub-4-category of `BrTens` of these cells. -/
theorem IsLabelling.exists_brTensLabels (C : K.Composites) (P : K.Products)
    (e : (V.level 0).Object)
    (hU : IsLabelling (ofStrict K)
      {(e.map (unitMap V), K.obj ⟨BrTensCat.vect k, S.obj_vect⟩)} U)
    (kY : ∀ m M, SSet.KanComplex ((Y.obj m).obj M)) (hY : ∀ m, HigherCat.IsNUpleSegal (Y.obj m))
    (j : Y ⋙ underlyingSegal 4 ⟶ B) (hj : ∀ m, HigherCat.IsCompletion (j.app m))
    (hB : IsSymmetricMonoidalComplete B) :
    ∃ A : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4,
      Nonempty (BrTensLabels S A) ∧ IsLevelwiseEquivalent A B := by
  obtain ⟨Z, F, hZ, hA, hE, hJ, hZB⟩ :=
    hU.exists_model.{u + 2, u + 1, u + 2} kY hY j hj hB (map_ofStrict_globular K)
  exact ⟨ofGammaSpace Z, ⟨brTensLabelsOfCells C.globular P.globular
    (globularObject e) F hZ hA hE (hJ _ _ rfl)⟩, hZB⟩

end PrTensor.Labelling
