/-
The braided crossed extension of a central structure.
-/
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.CentralCrossed
import Canon.TensorCat.Picard.CrossedExtension

/-!
# Braided crossed extensions from central structures

* `TensorCat.GradedExtension.CentralStructure.crossed_trivialBraiding`: the braiding of an object
  of degree one with any object is the inverse half-braiding of the latter.
* `TensorCat.GradedExtension.CentralStructure.crossedExtension`: the extension as a braided crossed
  extension of `C`.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]
  {G : Type t} [Group G] {E : GradedExtension C G}

namespace GradedExtension.CentralStructure

open Grading Grading.Crossing

variable (κ : E.CentralStructure) (a : ∀ g, Anchor k E.grading g)
  [IsIdempotentComplete E.total.carrier]

/-- The unit isomorphism of the translations is that of the relative centre. -/
theorem crossed_unitIso_hom_app (Y : E.total.carrier) :
    (κ.crossed a).action.unitIso.hom.app Y =
      ((Crossing.action a fun g A => Crossing.ofAnchor (a g) A).unitIso.hom.app
        (κ.toGCentre.obj Y)).f := by
  let cr : ∀ (g : G) (A : E.grading.GCentre), Crossing E.grading g A :=
    fun g A => Crossing.ofAnchor (a g) A
  let u := (Crossing.action a cr).unitIso.hom.app (κ.toGCentre.obj Y)
  have : ((κ.crossed a).action.F 1).IsEquivalence := (κ.crossed a).action.isEquivalence 1
  apply ((κ.crossed a).action.F 1).map_injective
  refine ((κ.crossed a).action.map_unitIso_hom_app Y).trans ?_
  have h : κ.toGCentre.map u.f = (κ.sectionIso a cr 1).hom.app Y ≫ u :=
    GCentre.hom_ext (Category.id_comp _).symm
  have hu : (Crossing.functor a cr 1).map u =
      ((Crossing.action a cr).γ 1 1).hom.app (κ.toGCentre.obj Y) ≫
        ((Crossing.action a cr).congrIso (one_mul 1)).hom.app (κ.toGCentre.obj Y) :=
    (Crossing.action a cr).map_unitIso_hom_app (κ.toGCentre.obj Y)
  change _ = ((Crossing.functor a cr 1).map (κ.toGCentre.map u.f)).f
  refine Eq.trans ?_ (congrArg RelativeCenter.Hom.f
    (((congrArg (Crossing.functor a cr 1).map h).trans ((Crossing.functor a cr 1).map_comp _ _)).trans
      (congrArg (((Crossing.functor a cr 1).map ((κ.sectionIso a cr 1).hom.app Y)) ≫ ·) hu))).symm
  refine (congrArg (_ ≫ ·) ((κ.crossed a).action.congrIso_hom_app (one_mul 1) Y)).trans ?_
  refine Eq.trans ?_ (congrArg (fun t : _ ⟶ _ =>
    (((Crossing.functor a cr 1).map ((κ.sectionIso a cr 1).hom.app Y)) ≫
      ((Crossing.action a cr).γ 1 1).hom.app (κ.toGCentre.obj Y) ≫ t).f)
        ((Crossing.action a cr).congrIso_hom_app (one_mul 1) (κ.toGCentre.obj Y))).symm
  exact (congrArg (_ ≫ ·) (eqToHom_map (GCentre.forget E.grading) _).symm).trans
    (Category.assoc _ _ _)

/-- The braiding of an object of degree one with an object is the inverse half-braiding of the
latter. -/
theorem crossed_trivialBraiding (X : E.total.carrier) (hX : E.grading.component 1 X)
    (Y : E.total.carrier) :
    ((κ.crossed a).trivialBraiding X hX Y).hom = ((κ.σ Y).β X hX).inv := by
  refine ((κ.crossed a).trivialBraiding_hom X hX Y).trans
    ((congrArg (fun u => ((κ.crossed a).braiding 1 X hX Y).hom ≫ u ▷ X)
      (κ.crossed_unitIso_hom_app a Y)).trans ?_)
  exact (isOver_unitIso a (fun g A => Crossing.ofAnchor (a g) A) (κ.toGCentre.obj Y) X hX).trans
    (Crossing.whiskerLeft_id_f_comp X (κ.toGCentre.obj Y) _)

/-- The extension as a braided crossed fusion category. -/
abbrev crossedFusion : BraidedGCrossedFusion.{w, t, w, w + 1} k G where
  carrier := E.total.carrier
  isFusion := E.isFusion
  crossed := κ.crossed a

/-- The extension as a braided crossed extension. -/
def crossedExtension : BraidedGCrossedExtension k G C.carrier where
  total := κ.crossedFusion a
  isFaithful := E.isFaithful
  emb := E.ι
  monoidal := E.ιMonoidal
  isTensorFunctor := E.ι_isTensorFunctor
  isEquivalence := E.ι_isEquivalence
  map_braiding X Y := by
    refine ObjectProperty.hom_ext _ ?_
    change (μ E.ι X Y).hom ≫ (E.ι.map (β_ X Y).hom).hom =
      ((κ.crossed a).trivialBraiding (E.ι.obj X).obj (E.ι.obj X).property (E.ι.obj Y).obj).hom ≫
        (μ E.ι Y X).hom
    rw [crossed_trivialBraiding]
    rw [Iso.eq_inv_comp]
    have h := κ.braiding Y X
    rw [Functor.LaxMonoidal.comp_μ, Functor.OplaxMonoidal.comp_δ] at h
    simp only [ObjectProperty.ι_μ, ObjectProperty.ι_δ, Functor.comp_map, ObjectProperty.ι_map,
      Category.comp_id, Category.assoc] at h
    erw [h]
    simp [← ObjectProperty.FullSubcategory.comp_hom]

end GradedExtension.CentralStructure

end TensorCat

end
