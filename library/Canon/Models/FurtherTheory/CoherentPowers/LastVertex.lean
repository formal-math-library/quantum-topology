import Canon.Lemmas.InfinityCat.LocalizationIsoSource
import Canon.Lemmas.InfinityCat.Monadicity.Comonadic
import Canon.Lemmas.InfinityCat.PathObjectLocalization.Projection
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.SSet.NerveOppositeCategory
import Canon.Models.FurtherTheory.FirstVertex.Localization
import Mathlib.CategoryTheory.Category.ULift

/-!
# The last vertex map

The opposite of a localization is the localization at the reversed edges. So the first vertex map
of the opposite of a quasicategory `A` gives the last vertex map, from the nerve of the category of
simplices of `A` to `A`, and this is the localization at the operators that fix last vertices.

## Main results

* `FurtherTheory.isLocalizationAt_opFunctor_map`
* `FurtherTheory.isLocalizationAt_lastVertex`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite

noncomputable section

namespace FurtherTheory

open InfinityCat LocalizationExistence CobordismGeneral.Localisation CobordismGeneral.FirstVertex

variable {X L E : SSet.{u}}

/-- An edge is inverted by a map exactly when the reversed edge is inverted by the opposite map. -/
theorem isInvertibleEdge_opFunctor_map_iff [Quasicategory E] (f : X ⟶ E) (e : X _⦋1⦌) :
    E.op.IsInvertibleEdge ((opFunctor.map f).app _ (opObjEquiv.symm e)) ↔
      E.IsInvertibleEdge (f.app _ e) := by
  have : Quasicategory E.op := JoyalHorn.quasicategory_op
  exact ((isInvertibleEdge_iff_edge (opEdge (Edge.mk' (f.app _ e)))).symm.trans
    (isInvertibleEdge_opEdge_iff _)).trans (isInvertibleEdge_iff_edge (Edge.mk' (f.app _ e)))

/-- The opposite of a localization is the localization at the reversed edges. -/
theorem isLocalizationAt_opFunctor_map [Quasicategory X] [Quasicategory L] {S : X _⦋1⦌ → Prop}
    {i : X ⟶ L} (hi : IsLocalizationAt S i) :
    IsLocalizationAt (fun e => S (opObjEquiv e)) (opFunctor.map i) := by
  have : Quasicategory X.op := JoyalHorn.quasicategory_op
  have : Quasicategory L.op := JoyalHorn.quasicategory_op
  refine isLocalizationAt_of_extension
    (fun e he => (isInvertibleEdge_opFunctor_map_iff i _).2 (hi.1 _ he))
    (fun E _ f hf => ?_) fun E _ f g h => ?_
  all_goals have : Quasicategory E.op := JoyalHorn.quasicategory_op
  · obtain ⟨g, hg⟩ := exists_extension hi ‹Quasicategory E.op›
      ((opFunctorCompOpFunctorIso.app X).inv ≫ opFunctor.map f) fun e he =>
        (isInvertibleEdge_opFunctor_map_iff f _).2 (hf (opObjEquiv.symm e) he)
    refine ⟨opFunctor.map g ≫ (opFunctorCompOpFunctorIso.app E).hom, ?_⟩
    have h := natEquiv_comp_right (natEquiv_opFunctor_map hg)
      (opFunctorCompOpFunctorIso.app E).hom
    rwa [comp_doubleOp_eq, Functor.map_comp, Category.assoc] at h
  · have key : ∀ k : L.op ⟶ E, i ≫ (opFunctorCompOpFunctorIso.app L).inv ≫ opFunctor.map k =
        (opFunctorCompOpFunctorIso.app X).inv ≫ opFunctor.map (opFunctor.map i ≫ k) := fun _ => rfl
    have h' := natEquiv_comp_left (opFunctorCompOpFunctorIso.app X).inv (natEquiv_opFunctor_map h)
    rw [← key, ← key] at h'
    have h'' := natEquiv_comp_right
      (natEquiv_opFunctor_map (natEquiv_of_comp hi ‹Quasicategory E.op› h'))
      (opFunctorCompOpFunctorIso.app E).hom
    rwa [comp_doubleOp_eq, comp_doubleOp_eq] at h''

/-- The nerve of a category does not see the universe of the morphisms. -/
def nerveLiftIso (C : Type u) [Category.{0} C] : nerve (ULiftHom.{u} C) ≅ nerve C where
  hom := { app := fun _ => ↾fun X => (X ⋙ ULiftHom.down : ComposableArrows C _) }
  inv := { app := fun _ => ↾fun X => (X ⋙ ULiftHom.up : ComposableArrows (ULiftHom.{u} C) _) }
  hom_inv_id := rfl
  inv_hom_id := rfl

variable (A : SSet.{u})

/-- The category of simplices of the opposite, reversed. -/
abbrev ReversedSimplices : Type u := ULiftHom.{u} (A.op.Elements)ᵒᵖ

/-- The last vertex map on the category of simplices: the first vertex map of the opposite,
reversed. -/
def lastVertex : nerve (ReversedSimplices A) ⟶ A :=
  (nerveLiftIso (A.op.Elements)ᵒᵖ).hom ≫ (nerveOppositeIso A.op.Elements).hom ≫
    opFunctor.map (firstVertex A.op) ≫ (opFunctorCompOpFunctorIso.app A).hom

/-- The operators that fix last vertices, read in the opposite. -/
def fixesLast : MorphismProperty (ReversedSimplices A) :=
  fun _ _ f => f.down.unop.1.unop.toOrderHom 0 = 0

/-- The last vertex map is a localization at the operators that fix last vertices. -/
theorem isLocalizationAt_lastVertex [Quasicategory A] :
    IsLocalizationAt (nerveEdges (fixesLast A)) (lastVertex A) := by
  have : Quasicategory A.op := JoyalHorn.quasicategory_op
  have : Quasicategory A.op.op := JoyalHorn.quasicategory_op
  have : Quasicategory (nerve A.op.Elements).op := JoyalHorn.quasicategory_op
  let S : MorphismProperty (A.op.Elements)ᵒᵖ := fun _ _ f => f.unop.1.unop.toOrderHom 0 = 0
  refine isLocalizationAt_iso_comp (T := nerveEdges S) (nerveLiftIso (A.op.Elements)ᵒᵖ)
    (fun x => Iff.rfl) (isLocalizationAt_iso_comp (nerveOppositeIso A.op.Elements)
      (fun x => Iff.rfl)
      (isLocalizationAt_comp_of_isEquivalence
        (isLocalizationAt_opFunctor_map (isLocalizationAt_firstVertex A.op))
        (isEquivalence_of_isIso _)))

end FurtherTheory
