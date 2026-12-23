import Canon.Lemmas.HigherCat.OneFoldSegal
import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.Invariance
import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.StrictDiagrams
import Canon.Lemmas.InfinityCat.CatInftyTimes.Proofs.CartesianStructure
import Canon.Lemmas.InfinityCat.Monadicity.OppositeAdjunction
import Canon.Lemmas.InfinityCat.SectionsFunctor.Comparison
import Canon.Lemmas.InfinityCat.SegalRow.Proofs.Localization
import Canon.Lemmas.Supplements.PresentableMorita.Opposite
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.MonoidDiagrams
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.StrictCategories
import Canon.Lemmas.Supplements.PresentableMorita.StrictFamilies
import Canon.Lemmas.Links2.Proofs.HigherCat.KTuplyMonoidal

/-!
# The opposites of the rigid braided categories

The points of an algebra of presheaves have opposite arrows.  So we need the opposites of the rigid
braided categories, as strict diagrams of infinity-categories indexed by two simplices.  For each
category the diagram is a monoid in both directions.

## Main definition

* `Supplements.RigidBraided.oppositeCategories`

## Main results

* `Supplements.RigidBraided.isMonoidDiagram_oppositeCategories`
* `Supplements.RigidBraided.isEquivalence_oppositeCategories_map`
* `Supplements.RigidBraided.areWeaklyEquivalent_oppositeCategories`
-/

universe u w t

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  InfinityCat AdditionalLemmas.SegalCompletion
open CobordismProgram (AreWeaklyEquivalent)

noncomputable section

namespace Supplements

/-- Isomorphic diagrams of infinity-categories have isomorphic spaces of chains. -/
def strictChainsIso {A : Type w} [Category.{t} A]
    {Φ Ψ : A ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ CatObj.{u}} (e : Φ ≅ Ψ) :
    strictChains Φ ≅ strictChains Ψ :=
  Functor.curry.mapIso (Functor.isoWhiskerLeft (lastSplit A)
    (Functor.uncurry.mapIso (Functor.isoWhiskerRight (Functor.uncurry.mapIso e) chainsFunctor)))

/-- The opposite of the opposite of an infinity-category, in a larger universe. -/
def doubleOpposite : CatObj.strictOpposite.{0} ⋙ liftCategories.{1} ⋙ CatObj.strictOpposite.{1} ≅
    liftCategories.{1} :=
  NatIso.ofComponents (fun X =>
    { hom := SSet.opFunctorCompOpFunctorIso.hom.app (SSet.uliftFunctor.{1}.obj X.carrier)
      inv := SSet.opFunctorCompOpFunctorIso.inv.app (SSet.uliftFunctor.{1}.obj X.carrier)
      hom_inv_id := SSet.opFunctorCompOpFunctorIso.hom_inv_id_app _
      inv_hom_id := SSet.opFunctorCompOpFunctorIso.inv_hom_id_app _ })
    fun {X Y} f => SSet.opFunctorCompOpFunctorIso.hom.naturality
      (SSet.uliftFunctor.{1}.map (show X.carrier ⟶ Y.carrier from f))

/-- The chains of a diagram of infinity-categories are those of the opposites of its opposite
diagram, in the next universe. -/
theorem areWeaklyEquivalent_doubleOpposite {A : Type w} [Category.{t} A]
    (Φ : A ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ CatObj.{0}) : AreWeaklyEquivalent
      (Functor.uncurry.obj (strictChains (Φ ⋙ (Functor.whiskeringRight _ _ _).obj
        liftCategories.{1})))
      (Functor.uncurry.obj (strictChains ((Φ ⋙ (Functor.whiskeringRight _ _ _).obj
        CatObj.strictOpposite) ⋙ (Functor.whiskeringRight _ _ _).obj
          (liftCategories.{1} ⋙ CatObj.strictOpposite)))) := by
  let e := Functor.uncurry.mapIso (strictChainsIso (Functor.isoWhiskerLeft Φ
    ((Functor.whiskeringRight (Fin 2 → SimplexCategory)ᵒᵖ _ _).mapIso doubleOpposite.symm)))
  exact .rel _ _ ⟨e.hom, fun x => isWeakEquivalence_of_isIso (e.hom.app x)⟩

section Small

variable {n : ℕ}

/-- A strict diagram of infinity-categories, as a diagram in the infinity-category of these. -/
abbrev strictMember (G : (Fin n → SimplexCategory)ᵒᵖ ⥤ CatObj.{0}) : NDelta.{1} n ⟶ CatInfty.{0} :=
  nerveMap (Functor.op { obj := DeltaN.shape, map := fun f => f : DeltaN.{1} n ⥤ _ } ⋙ G) ≫
    CoherentNerve.ofNerve CatObj.{0}

variable {A : Type 1} [Category.{0} A] (Φ : A ⥤ (Fin n → SimplexCategory)ᵒᵖ ⥤ CatObj.{0})

/-- The member of a family of strict diagrams at an object. -/
theorem const_comp_smallCategories (C : A) :
    lift (SSet.const (nerveEquiv.symm C)) (𝟙 _) ≫ smallCategories Φ = strictMember (Φ.obj C) := by
  refine Eq.trans ?_ (congrArg (· ≫ CoherentNerve.ofNerve CatObj.{0})
    (a₁ := lift (SSet.const (nerveEquiv.symm C)) (𝟙 _) ≫ nerveProd A (DeltaN.{1} n)ᵒᵖ ≫
      nerveMap ((𝟭 A).prod (Functor.op { obj := DeltaN.shape, map := fun f => f }) ⋙
        Functor.uncurry.obj Φ)) ?_)
  · simp only [smallCategories, Category.assoc]
    rfl
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun s => ?_
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun a b f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine (congrArg (fun t => t.app _ ≫ _) (Φ.map_id C)).trans ?_
  exact Category.id_comp _

/-- A family of strict diagrams has invertible transitions when its arrows are equivalences. -/
theorem isInvertibleEdge_smallCategories (h : ∀ {C D : A} (f : C ⟶ D) I, InfinityCat.IsEquivalence
      (show ((Φ.obj C).obj I).carrier ⟶ ((Φ.obj D).obj I).carrier from (Φ.map f).app I))
    (e : (nerve A) _⦋1⦌) (I : (NDelta.{1} n) _⦋0⦌) :
    CatInfty.{0}.IsInvertibleEdge ((smallCategories Φ).app _ (e, (NDelta.{1} n).σ 0 I)) := by
  let t : ComposableArrows CatObj.{0} 1 := (nerveProd A (DeltaN.{1} n)ᵒᵖ ≫ nerveMap
    ((𝟭 _).prod (Functor.op { obj := DeltaN.shape, map := fun f => f }) ⋙
      Functor.uncurry.obj Φ)).app _ (e, (NDelta.{1} n).σ 0 I)
  have ht : InfinityCat.IsEquivalence (show t.left.carrier ⟶ t.right.carrier from t.hom) := by
    let J : ComposableArrows CatObj.{0} 0 := (I : ComposableArrows (DeltaN.{1} n)ᵒᵖ 0) ⋙
      Functor.op { obj := DeltaN.shape, map := fun f => f } ⋙ Φ.obj (ComposableArrows.right e)
    have h' : t.hom = (Φ.map (ComposableArrows.hom e)).app _ :=
      (congrArg ((Φ.map (ComposableArrows.hom e)).app _ ≫ ·) (J.map_id 0)).trans
        (Category.comp_id _)
    rw [h']
    exact h _ _
  have : (SimplicialNerve CatObj.{0}).Quasicategory := Straightening.quasicategory_catInfty
  have ht' : ComposableArrows.mk₁ t.hom = t := ComposableArrows.ext₁ rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact (congrArg (fun s => CatInfty.{0}.IsInvertibleEdge
    ((CoherentNerve.ofNerve CatObj.{0}).app _ s)) ht').mp
      ((isInvertibleEdge_iff_edge _).1 (CatObj.isInvertibleEdge_ofNerve t.hom ht))

/-- The opposite of a monoid diagram is one. -/
theorem isMonoidDiagram_strictMember_opposite {G : (Fin n → SimplexCategory)ᵒᵖ ⥤ CatObj.{0}}
    (h : IsMonoidDiagram (strictMember G)) :
    IsMonoidDiagram (strictMember (G ⋙ CatObj.strictOpposite)) := by
  have : SSet.Quasicategory CatInfty.{0} := Straightening.quasicategory_catInfty
  have : (SimplicialNerve CatObj.{0}).Quasicategory := Straightening.quasicategory_catInfty
  obtain ⟨T, hT⟩ := exists_isOpposite.{0}
  exact (h.comp_isEquivalence hT.isEquivalence).of_areNaturallyEquivalent
    (hT.areNaturallyEquivalent_ofNerve.comp_left (nerveMap (Functor.op
      { obj := DeltaN.shape, map := fun f => f : DeltaN.{1} n ⥤ _ } ⋙ G)))

end Small

namespace RigidBraided

/-- The levels of a rigid braided category in its first two directions. -/
def levels (C : RigidBraided) : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ InftyNCat.{0} 1 :=
  ObjectProperty.lift _ (CategoryTheory.Prod.sectR C _ ⋙ lastRows (EquivalenceCategory.forget _) ⋙
    NUpleSimplicialSpace.ofSimplicial) fun I =>
      (NUpleSimplicialSpace.isCompleteNFoldSegal_ofSimplicial_iff _).2
        (isCompleteSegalSpace_lastRows (C, I))

/-- The infinity-categories of a rigid braided category are those of its levels. -/
theorem categories_obj (C : RigidBraided) : categories.obj C = C.levels ⋙ segalRow := rfl

/-- The levels determine the rigid braided category. -/
def joinLevelsIso (C : RigidBraided) :
    (joinLevels 2 1).obj (C.levels ⋙ ObjectProperty.ι _) ≅ C.diagram :=
  Functor.isoWhiskerLeft (CategoryTheory.Prod.sectR C _)
      (lastRowsIso (EquivalenceCategory.forget _)).symm ≪≫
    NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact Category.id_comp (C.diagram.map f)

/-- A rigid braided category is a monoid in both directions. -/
theorem isMonoidDiagram_categories (C : RigidBraided) :
    IsMonoidDiagram (strictMember (categories.obj C)) := by
  have : SSet.Quasicategory CatInfty.{0} := Straightening.quasicategory_catInfty
  have : (SimplicialNerve CatObj.{0}).Quasicategory := Straightening.quasicategory_catInfty
  rw [categories_obj]
  refine (isMonoidDiagram_nerveDiagram_iff isLocalizationAt_segalRow (fun m a =>
    ComplementaryLemmas.CartesianStructure.exists_isProductCone
      CatInftyTimes.isCartesianStructure_product a) C.levels).2 ?_
  refine (isIteratedMonoid_iff_of_levelwise (n := 2) (k := 1) C.joinLevelsIso.hom
    (fun K => C.property.1.1.2.1 _) (fun K => C.property.1.1.2.1 _)
    fun K => isWeakEquivalence_of_isIso _).2 ?_
  exact ((Published2.Links.HigherCat.isKTuplyMonoidal_iff_isHybrid (k := 2) (n := 1)).symm.trans
    Published2.Links.HigherCat.isKTuplyMonoidal_iff_isIteratedMonoid).1 C.property.1

/-- The opposites of the rigid braided categories, as strict diagrams of infinity-categories. -/
def oppositeCategories : RigidBraided ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ CatObj.{0} :=
  categories ⋙ (Functor.whiskeringRight _ _ _).obj CatObj.strictOpposite

/-- **The opposite of a rigid braided category is a monoid in both directions.** -/
theorem isMonoidDiagram_oppositeCategories (C : RigidBraided) : IsMonoidDiagram
    (lift (SSet.const (nerveEquiv.symm C)) (𝟙 _) ≫ smallCategories oppositeCategories) := by
  rw [const_comp_smallCategories]
  exact isMonoidDiagram_strictMember_opposite C.isMonoidDiagram_categories

/-- Equivalences of rigid braided categories give equivalences of the infinity-categories. -/
theorem isEquivalence_oppositeCategories_map {C D : RigidBraided} (f : C ⟶ D) (I) :
    InfinityCat.IsEquivalence (show ((oppositeCategories.obj C).obj I).carrier ⟶
      ((oppositeCategories.obj D).obj I).carrier from (oppositeCategories.map f).app I) := by
  let g : C.levels.obj I ⟶ D.levels.obj I := ObjectProperty.homMk
    (NUpleSimplicialSpace.ofSimplicial.map ((lastRows (EquivalenceCategory.forget _)).map
      ((f, 𝟙 I) : (C, I) ⟶ (D, I))))
  refine InfinityCat.IsEquivalence.op ((isEquivalence_segalRow_map_iff g).2 fun K => ?_)
  refine (f.2 _).comp ((congrArg IsWeakEquivalence (NatTrans.congr_app
    (CategoryTheory.Functor.map_id ((EquivalenceCategory.forget _ ⋙ splitThird ⋙
      flipFunctor _ _ _).obj D) I) _)).mpr (isWeakEquivalence_id _))

/-- **The rigid braided categories are the chains of the opposites of the infinity-categories**, in
the next universe, naturally. -/
theorem areWeaklyEquivalent_oppositeCategories :
    AreWeaklyEquivalent (Functor.uncurry.obj liftedDiagram) (Functor.uncurry.obj
      (strictChains (oppositeCategories ⋙ (Functor.whiskeringRight _ _ _).obj
        (liftCategories.{1} ⋙ CatObj.strictOpposite)))) :=
  areWeaklyEquivalent_categories.trans _ _ _ (areWeaklyEquivalent_doubleOpposite categories)

end RigidBraided

end Supplements

end
