import Canon.Lemmas.Supplements.MoritaObjects.Proofs.CompletedMonoids
import Canon.Lemmas.Supplements.MoritaObjects.Proofs.EndomorphismMonoid
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.Zigzag

/-!
# Rigid braided categories with one object are strict monoids

The completion in the last direction is inverse to the endomorphisms of the unit object.

## Main definition

* `Supplements.completeMonoid`: the rigid braided category of a strict monoid.

## Main results

* `Supplements.isWeakEquivalence_nerveMap_endomorphismMonoid`: the rigid braided categories with
  one object and the strict monoids have equivalent ∞-groupoids.
* `Supplements.exists_endomorphismMonoid`
-/

universe u

open CategoryTheory Simplicial Opposite CartesianMonoidalCategory HigherCat
open FurtherTheory.FusionLoops.HigherCat AdditionalLemmas.Completion

noncomputable section

namespace Supplements

section Diagrams

variable {X Y Z : NUpleSimplicialSpace.{u} 3} {f : X ⟶ Y}

/-- The diagrams with three compatible multiplications are the monoids in three directions. -/
theorem isKMonoidal_three_iff : IsKMonoidal 3 0 Y ↔ IsIteratedMonoid 3 (k := 0) Y :=
  ⟨fun h => isIteratedMonoid_zero_iff.2 ⟨fun i x hx =>
    TangleGeneral.Free.isWeakEquivalence_toUnit_of_zero h.1.1 h.2 le_rfl x i.2 hx, h.1.1.1⟩,
    Published2.Links.HigherCat.isHybrid_and_isJConnected_of_isIteratedMonoid⟩

/-- The completion of a strict monoid is a rigid braided category. -/
theorem IsLastCompletion.isKMonoidal (hf : IsLastCompletion f) (hX : IsKMonoidal 3 0 X) :
    IsKMonoidal 2 0 Y ∧ HasAdjoints Y :=
  have hX := isKMonoidal_three_iff.1 hX
  ⟨Published2.Links.HigherCat.isHybrid_and_isJConnected_of_isIteratedMonoid
    (hf.isIteratedMonoid hX), hf.hasAdjoints hX⟩

/-- A levelwise weak equivalence is a Dwyer–Kan equivalence in the last direction. -/
theorem isDwyerKanEquivalence_lastDirection (hX : ∀ K, SSet.KanComplex (X.obj K))
    (hY : ∀ K, SSet.KanComplex (Y.obj K)) (hf : ∀ K, IsWeakEquivalence (f.app K)) (κ) :
    IsDwyerKanEquivalence (Functor.whiskerLeft (lastDirection κ).op f) :=
  isDwyerKanEquivalence_of_forall_isWeakEquivalence _ (fun _ => hX _) (fun _ => hY _) fun _ => hf _

/-- Completions in the last direction compose. -/
theorem IsLastCompletion.comp {g : Y ⟶ Z} (hf : IsLastCompletion f) (hg : IsLastCompletion g) :
    IsLastCompletion (f ≫ g) := fun κ => by
  have h := (hf κ).2.2.comp_of_isNFoldSegal (hg κ).2.2 (hg κ).2.1.1
  rw [← Functor.whiskerLeft_comp] at h
  exact ⟨(hf κ).1, (hg κ).2.1, h⟩

/-- Discarding the objects of a strict monoid gives a strict monoid. -/
theorem isKMonoidal_discardObjects (hX : IsKMonoidal 3 0 X) :
    IsKMonoidal 3 0 (discardObjects.obj X) := by
  have kX (K) : SSet.KanComplex (X.obj K) := hX.1.2.1 K.unop
  have h := isKMonoidal_three_iff.1 hX
  exact isKMonoidal_three_iff.2 ((isIteratedMonoid_iff_of_levelwise (n := 3) (k := 0)
    (discardObjectsι.app X) (kanComplex_discardObjects_obj kX) kX
      (isWeakEquivalence_discardObjectsι_app h)).2 h)

/-- The endomorphisms of the unit object do not change under completion. -/
theorem IsLastCompletion.isWeakEquivalence_discardObjects_map (hf : IsLastCompletion f)
    (hX : IsKMonoidal 3 0 X) (h : ∀ κ, IsFullyFaithful
      (Functor.whiskerRight (splitThird.map f) ((evaluation _ _).obj κ))) (K) :
    IsWeakEquivalence ((discardObjects.map f).app K) :=
  isWeakEquivalence_discardObjects_map_of_isFullyFaithful hX.1.1.1 (hf.isKMonoidal hX).1.1.1.1
    ((isKMonoidal_three_iff.1 hX).2.1 (0 : Fin 3) (zeroIndex 3) rfl)
    ((hf.isIteratedMonoid (isKMonoidal_three_iff.1 hX)).2.1 (0 : Fin 2) (zeroIndex 3) rfl) h K

end Diagrams

/-- Natural levelwise weak equivalences of rigid braided categories with one object. -/
def hasOneObject.liftHom {J : Type*} [Category* J] {F G : J ⥤ hasOneObject.FullSubcategory}
    (α : F ⋙ hasOneObject.ι ⋙ EquivalenceCategory.forget _ ⟶
      G ⋙ hasOneObject.ι ⋙ EquivalenceCategory.forget _)
    (hα : ∀ j K, IsWeakEquivalence ((α.app j).app K)) : F ⟶ G where
  app j := ObjectProperty.homMk ⟨α.app j, hα j⟩
  naturality _ _ f := ObjectProperty.hom_ext _ (Subtype.ext (α.naturality f))

variable {L : NUpleSimplicialSpace.{0} 3 ⥤ NUpleSimplicialSpace.{0} 3} {η : 𝟭 _ ⟶ L}

/-- The rigid braided category of a strict monoid is its completion in the last direction. -/
def completeMonoid (hL : ∀ X, IsNUpleSegal X → IsLastCompletion (η.app X)) :
    StrictMonoid 3 ⥤ hasOneObject.FullSubcategory :=
  hasOneObject.lift (EquivalenceCategory.lift (EquivalenceCategory.forget _ ⋙ L)
    (fun M => (hL M.diagram M.property.1.1.1).isKMonoidal M.property)
      fun {M M'} f => (hL M.diagram M.property.1.1.1).isWeakEquivalence_app
        (hL M'.diagram M'.property.1.1.1) (η.naturality f.1).symm
          (isDwyerKanEquivalence_lastDirection M.kanComplex M'.kanComplex f.2))
    fun M => (hL M.diagram M.property.1.1.1).subsingleton_π₀ (isKMonoidal_three_iff.1 M.property)
      rfl

/-- A rigid braided category with one object is equivalent to that of its strict monoid. -/
theorem zigzag_endomorphismMonoid_comp
    (hL : ∀ X, IsNUpleSegal X → IsLastCompletion (η.app X)) :
    Zigzag (endomorphismMonoid ⋙ completeMonoid hL) (𝟭 _) := by
  have hη (C : hasOneObject.FullSubcategory) : IsLastCompletion (η.app C.obj.diagram) :=
    hL _ C.obj.property.1.1.1.1
  have hi (C : hasOneObject.FullSubcategory) :
      IsLastCompletion (discardObjectsι.app C.obj.diagram) := isLastCompletion_endomorphismMonoidι C
  have hA (C : hasOneObject.FullSubcategory) :
      IsKMonoidal 3 0 (discardObjects.obj C.obj.diagram) := (endomorphismMonoid.obj C).property
  let H : hasOneObject.FullSubcategory ⥤ hasOneObject.FullSubcategory :=
    hasOneObject.lift (EquivalenceCategory.lift
      (hasOneObject.ι ⋙ EquivalenceCategory.forget _ ⋙ L)
      (fun C => ((hi C).comp (hη C)).isKMonoidal (hA C)) fun {C D} f =>
        (hη C).isWeakEquivalence_app (hη D) (η.naturality f.hom.1).symm
          (isDwyerKanEquivalence_lastDirection (fun K => C.obj.property.1.1.2.1 K.unop)
            (fun K => D.obj.property.1.1.2.1 K.unop) f.hom.2))
      fun C => ((hi C).comp (hη C)).subsingleton_π₀ (isKMonoidal_three_iff.1 (hA C)) rfl
  let a : endomorphismMonoid ⋙ completeMonoid hL ⟶ H :=
    hasOneObject.liftHom (Functor.whiskerRight endomorphismMonoidι L) fun C =>
      (hL _ (hA C).1.1.1).isWeakEquivalence_app (hη C) (η.naturality _).symm fun κ => (hi C κ).2.2
  let b : 𝟭 _ ⟶ H :=
    hasOneObject.liftHom (Functor.whiskerLeft (hasOneObject.ι ⋙ EquivalenceCategory.forget _) η)
      fun C => (hi C).isWeakEquivalence_app ((hi C).comp (hη C)) (Category.id_comp _).symm
        (isDwyerKanEquivalence_lastDirection (fun K => (hA C).1.2.1 K.unop)
          (fun K => (hA C).1.2.1 K.unop) fun _ => isWeakEquivalence_id _)
  exact (Zigzag.of_hom a).trans (Zigzag.of_inv b)

/-- A strict monoid is equivalent to that of its completion.  Here `A` stands for the endomorphisms
of the unit object. -/
theorem zigzag_completeMonoid_comp {A : NUpleSimplicialSpace.{0} 3 ⥤ NUpleSimplicialSpace.{0} 3}
    (i : A ⟶ 𝟭 _) (hL : ∀ X, IsNUpleSegal X → IsLastCompletion (η.app X))
    (hA : ∀ C : hasOneObject.FullSubcategory, IsKMonoidal 3 0 (A.obj C.obj.diagram))
    (hA' : ∀ {C D : hasOneObject.FullSubcategory} (f : C ⟶ D) K,
      IsWeakEquivalence ((A.map f.hom.1).app K))
    (hM : ∀ M : StrictMonoid 3, IsKMonoidal 3 0 (A.obj M.diagram))
    (hM' : ∀ {M M' : StrictMonoid 3} (f : M ⟶ M') K, IsWeakEquivalence ((A.map f.1).app K))
    (hη : ∀ (M : StrictMonoid 3) K, IsWeakEquivalence ((A.map (η.app M.diagram)).app K))
    (hi : ∀ (M : StrictMonoid 3) K, IsWeakEquivalence ((i.app M.diagram).app K)) :
    Zigzag (completeMonoid hL ⋙ EquivalenceCategory.lift
      (hasOneObject.ι ⋙ EquivalenceCategory.forget _ ⋙ A) hA hA') (𝟭 (StrictMonoid 3)) := by
  let K : StrictMonoid 3 ⥤ StrictMonoid 3 :=
    EquivalenceCategory.lift (EquivalenceCategory.forget _ ⋙ A) hM hM'
  let a : K ⟶ completeMonoid hL ⋙ EquivalenceCategory.lift
      (hasOneObject.ι ⋙ EquivalenceCategory.forget _ ⋙ A) hA hA' :=
    EquivalenceCategory.liftHom
      (Functor.whiskerLeft (EquivalenceCategory.forget _) (Functor.whiskerRight η A)) hη
  let b : K ⟶ 𝟭 _ :=
    EquivalenceCategory.liftHom (Functor.whiskerLeft (EquivalenceCategory.forget _) i) hi
  exact (Zigzag.of_inv a).trans (Zigzag.of_hom b)

/-- **The rigid braided categories with one object are the strict monoids**: they have equivalent
∞-groupoids. -/
theorem isWeakEquivalence_nerveMap_endomorphismMonoid :
    IsWeakEquivalence (nerveMap endomorphismMonoid) := by
  obtain ⟨L, η, h⟩ := exists_functor_isLastCompletion.{0}
  have hL (X) (hX : IsNUpleSegal X) : IsLastCompletion (η.app X) := (h X hX).1
  exact FurtherProofs.MultifusionClassification.isWeakEquivalence_nerveMap_of_zigzag _
    (completeMonoid hL) (zigzag_endomorphismMonoid_comp hL)
    (zigzag_completeMonoid_comp discardObjectsι hL (fun C => (endomorphismMonoid.obj C).property)
      (fun f => (endomorphismMonoid.map f).2)
      (fun M => isKMonoidal_discardObjects M.property)
      (fun {M M'} f => isWeakEquivalence_discardObjects_map f.1 M.kanComplex M'.kanComplex f.2)
      (fun M => (hL _ M.property.1.1.1).isWeakEquivalence_discardObjects_map M.property
        (h _ M.property.1.1.1).2)
      fun M => isWeakEquivalence_discardObjectsι_app (isKMonoidal_three_iff.1 M.property))

/-- **A rigid braided category with one object is the completion of the strict monoid of the
endomorphisms of its unit object**, and these monoids have the same ∞-groupoid. -/
theorem exists_endomorphismMonoid :
    ∃ (F : hasOneObject.FullSubcategory ⥤ StrictMonoid 3)
      (α : F ⋙ EquivalenceCategory.forget _ ⟶ hasOneObject.ι ⋙ EquivalenceCategory.forget _),
      (∀ C, IsLastCompletion (α.app C)) ∧ IsWeakEquivalence (nerveMap F) :=
  ⟨endomorphismMonoid, endomorphismMonoidι, isLastCompletion_endomorphismMonoidι,
    isWeakEquivalence_nerveMap_endomorphismMonoid⟩

end Supplements
