import Canon.CobordismProgram.NaturalWeakEquivalence
import Canon.Lemmas.AdditionalLemmas.Completion.Witnesses.Rows
import Canon.Lemmas.Supplements.CobordismAction.Proofs.RigidBraidedObjects
import Canon.Lemmas.Supplements.PresentableMorita.StrictChains
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.UliftFibration

/-!
# Complete Segal spaces as strict diagrams of infinity-categories

A complete Segal space with fibrant restrictions is equivalent to the classifying diagram of its
first row, a quasicategory, by a zigzag that is natural in the Segal space. So a diagram of complete
Segal spaces is equivalent to the classifying diagrams of a strict diagram of infinity-categories.
In particular a rigid braided category, given by its double delooping, is a strict diagram of
infinity-categories indexed by two simplices, naturally.

## Main definitions

* `Supplements.rowCategories Φ`: the infinity-categories of a diagram of Segal spaces.
* `Supplements.RigidBraided.categories`: those of the rigid braided categories.

## Main results

* `Supplements.isWeakEquivalence_toCoreDiagonal_app_app`: the first half of the zigzag.
* `Supplements.areWeaklyEquivalent_rowCategories`
* `Supplements.RigidBraided.areWeaklyEquivalent_categories`
-/

universe v u w t

open CategoryTheory Simplicial Opposite
open HigherCat HigherFusion InfinityCat AdditionalLemmas AdditionalLemmas.SegalCompletion
open CobordismProgram (AreWeaklyEquivalent)

noncomputable section

namespace Supplements

section Rows

variable {Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}}

/-- A complete Segal space with fibrant restrictions is equivalent to the diagonals of the spaces of
simplices of its rows. -/
theorem isWeakEquivalence_toCoreDiagonal_app_app (hY : HasFibrantRestrictions Y)
    (hS : IsCompleteSegalSpace Y) (k : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence ((toCoreDiagonal.app Y).app k) := by
  have hr := isWeakEquivalence_replacementUnit_app_app (coreDiagonal.obj Y)
  obtain ⟨h₁, h₂⟩ := isCompleteSegalSpace_replacement_coreDiagonal hY hS.1
  refine (hr k).of_comp_right ?_
  induction k using Opposite.rec with | _ k
  induction k using SimplexCategory.rec with | _ m
  refine ((Completion.isFullyFaithful_iff_forall_mapSpace (hS.1.1 0) (hS.1.1 1) (h₁.1.1 0)
    (h₁.1.1 1)).2 h₂).isWeakEquivalence_app hS h₁ (fun p => ?_) m
  obtain ⟨q, rfl⟩ := (hr (op ⦋0⦌)).bijective_mapπ₀.2 p
  obtain ⟨d, rfl⟩ := SSet.π₀.mk_surjective q
  have := isIso_firstRowMap_toCoreDiagonal Y
  obtain ⟨y, rfl⟩ := ((isIso_iff_bijective ((firstRowMap (toCoreDiagonal.app Y)).app
    (op ⦋0⦌))).1 inferInstance).2 d
  exact ⟨SSet.π₀.mk y, SSet.mapπ₀_comp_apply _ _ _⟩

/-- The classifying diagrams of the first rows map to the diagonals, naturally. -/
def fromFirstRow : (flipFunctor _ _ _ ⋙ (evaluation _ _).obj (op ⦋0⦌)) ⋙
    classifyingFunctor.{u} ⟶ coreDiagonal where
  app := fromClassifyingDiagram
  naturality _ _ φ := NatTrans.ext (funext fun k => toDiag.naturality ((cores.map φ).app k))

/-- The replacement of a Segal space is a Segal space. -/
theorem isSegalSpace_replacement (h : IsSegalSpace Y) : IsSegalSpace (replacement.obj Y) :=
  (isSegalSpace_iff_of_isWeakEquivalence (replacementUnit.app Y)
    (fun _ => isWeakEquivalence_replacementUnit_app_app Y _) h.1
      fun _ => (hasFibrantRestrictions_replacement Y).kanComplex _).1 h

variable {E : Type w} [Category.{t} E] (Φ : E ⥤ SimplexCategoryᵒᵖ ⥤ SSet.{u})

/-- The infinity-categories of a diagram of Segal spaces: the first rows of their replacements. -/
def rowCategories (h : ∀ e, IsSegalSpace (Φ.obj e)) : E ⥤ CatObj.{u} where
  obj e := (⟨(replacement.obj (Φ.obj e)).flip.obj (op ⦋0⦌), quasicategory_flip_obj
    (hasFibrantRestrictions_replacement _) (isSegalSpace_replacement (h e)) _⟩ : SSet.QCat.{u})
  map f := firstRowMap (replacement.map (Φ.map f))
  map_id e := by
    rw [Φ.map_id, replacement.map_id]
    rfl
  map_comp f g := by
    rw [Φ.map_comp, replacement.map_comp]
    rfl

/-- **A diagram of complete Segal spaces is equivalent to the classifying diagrams of its
infinity-categories.** -/
theorem areWeaklyEquivalent_rowCategories (h : ∀ e, IsCompleteSegalSpace (Φ.obj e)) :
    AreWeaklyEquivalent (Functor.uncurry.obj Φ)
      (Functor.uncurry.obj (rowCategories Φ (fun e => (h e).1) ⋙ chainsFunctor)) := by
  let β : rowCategories Φ (fun e => (h e).1) ⋙ chainsFunctor ⟶ Φ ⋙ replacement ⋙ coreDiagonal :=
    Functor.whiskerLeft (Φ ⋙ replacement) fromFirstRow
  refine .trans _ _ _ (.rel _ _ ⟨Functor.uncurry.map (Functor.whiskerLeft Φ (replacementUnit ≫
    Functor.whiskerLeft replacement toCoreDiagonal)), fun x => ?_⟩)
      (.symm _ _ (.rel _ _ ⟨Functor.uncurry.map β, fun x => ?_⟩))
  · refine (isWeakEquivalence_replacementUnit_app_app (Φ.obj x.1) x.2).comp
      (isWeakEquivalence_toCoreDiagonal_app_app (hasFibrantRestrictions_replacement _) ?_ x.2)
    exact (isCompleteSegalSpace_iff_of_isWeakEquivalence (replacementUnit.app (Φ.obj x.1))
      (fun _ => isWeakEquivalence_replacementUnit_app_app _ _) (h x.1).1.1
        (isSegalSpace_replacement (h x.1).1).1).1 (h x.1)
  · exact isWeakEquivalence_fromClassifyingDiagram_app (hasFibrantRestrictions_replacement _)
      (isSegalSpace_replacement (h x.1).1) x.2

end Rows

/-- Composition with a functor in the second variable. -/
theorem uncurry_obj_comp_whiskeringRight {A B C D : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] (F : A ⥤ B ⥤ C) (U : C ⥤ D) :
    Functor.uncurry.obj (F ⋙ (Functor.whiskeringRight _ _ _).obj U) = Functor.uncurry.obj F ⋙ U :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => by simp

/-- Restrictions of weakly equivalent diagrams are weakly equivalent in every larger universe. -/
theorem areWeaklyEquivalent_comp_uliftFunctor {C D : Type*} [Category* C] [Category* D] (P : C ⥤ D)
    {F G : D ⥤ SSet.{u}} (h : AreWeaklyEquivalent F G) : AreWeaklyEquivalent
      (P ⋙ F ⋙ SSet.uliftFunctor.{v}) (P ⋙ G ⋙ SSet.uliftFunctor.{v}) := by
  induction h with
  | rel F G h =>
    obtain ⟨τ, hτ⟩ := h
    exact .rel _ _ ⟨Functor.whiskerLeft P (Functor.whiskerRight τ _), fun x =>
      SatakeTheory.AnimatedEquivalence.isWeakEquivalence_uliftFunctor_map (hτ _)⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'

variable {A : Type w} [Category.{t} A] (Φ : A ⥤ NUpleSimplicialSpace.{u} 3)

/-- The infinity-categories in the last direction of a diagram of 3-uple simplicial spaces. -/
def lastCategories (h : ∀ x, IsSegalSpace ((lastRows Φ).obj x)) :
    A ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ CatObj.{u} :=
  Functor.curry.obj (rowCategories (lastRows Φ) h)

/-- Diagrams of 3-uple simplicial spaces that are complete in the last direction are equivalent to
the spaces of chains of their infinity-categories, in every larger universe. -/
theorem areWeaklyEquivalent_lastCategories (h : ∀ x, IsCompleteSegalSpace ((lastRows Φ).obj x)) :
    AreWeaklyEquivalent
      (Functor.uncurry.obj (Φ ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{v}))
      (Functor.uncurry.obj (strictChains (lastCategories Φ (fun x => (h x).1) ⋙
        (Functor.whiskeringRight _ _ _).obj liftCategories.{v}))) := by
  rw [strictChains, Functor.uncurry_obj_curry_obj, uncurry_obj_comp_whiskeringRight,
    uncurry_obj_comp_whiskeringRight, lastCategories, Functor.uncurry_obj_curry_obj]
  have e : Functor.uncurry.obj (rowCategories (lastRows Φ) (fun x => (h x).1) ⋙ chainsFunctor) ⋙
      SSet.uliftFunctor.{v} ≅ Functor.uncurry.obj
        ((rowCategories (lastRows Φ) (fun x => (h x).1) ⋙ liftCategories) ⋙ chainsFunctor) := by
    rw [← uncurry_obj_comp_whiskeringRight]
    exact Functor.uncurry.mapIso (Functor.isoWhiskerLeft (rowCategories _ _) liftChains)
  exact .trans _ _ _ (.rel _ _ ⟨Functor.whiskerRight (lastRowsIso Φ).hom _, fun _ =>
    isWeakEquivalence_of_isIso _⟩) (.trans _ _ _ (areWeaklyEquivalent_comp_uliftFunctor
      (lastSplit A) (areWeaklyEquivalent_rowCategories _ h))
        (.rel _ _ ⟨Functor.whiskerLeft (lastSplit A) e.hom, fun _ => isWeakEquivalence_of_isIso _⟩))

namespace RigidBraided

/-- The simplicial spaces of which a rigid braided category consists are complete Segal spaces. -/
theorem isCompleteSegalSpace_lastRows (x : RigidBraided × (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsCompleteSegalSpace ((lastRows (EquivalenceCategory.forget _)).obj x) :=
  Supplements.isCompleteSegalSpace_lastRows (fun C => C.property.1.1.2.2.1 2 le_rfl) x

/-- The rigid braided categories as strict diagrams of infinity-categories. -/
def categories : RigidBraided ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ CatObj.{0} :=
  lastCategories (EquivalenceCategory.forget _) fun x => (isCompleteSegalSpace_lastRows x).1

/-- **The rigid braided categories are the spaces of chains of strict diagrams of
infinity-categories, naturally.** -/
theorem areWeaklyEquivalent_categories : AreWeaklyEquivalent (Functor.uncurry.obj liftedDiagram)
    (Functor.uncurry.obj (strictChains (categories ⋙
      (Functor.whiskeringRight _ _ _).obj liftCategories.{1}))) :=
  areWeaklyEquivalent_lastCategories (EquivalenceCategory.forget _) isCompleteSegalSpace_lastRows

end RigidBraided

end Supplements

end
