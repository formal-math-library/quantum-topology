import Canon.Lemmas.InfinityCat.CatInftyTimes.NextUniverse
import Canon.Lemmas.Supplements.PresentableMorita.Opposite
import Canon.Lemmas.Supplements.PresentableMorita.StrictChains
import Canon.Lemmas.Supplements.PresentableMorita.StrictFamilies

/-!
# Strict families of infinity-categories: larger universes and opposites

## Main results

* `Supplements.map_smallCategories_comp_raise`: strict families in the next universe.
* `Supplements.IsOpposite.areNaturallyEquivalent_strictCategories_comp`: the opposites of the
  members of a strict family.
* `Supplements.areNaturallyEquivalent_strictCategories`: both together, when the members are
  products of families of infinity-categories.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial SimplicialCategory Opposite HigherCat InfinityCat

noncomputable section

namespace Supplements

/-- A strict diagram of small infinity-categories is one in the next universe. -/
theorem map_ofNerve_comp_raise {I : Type 1} [Category.{0} I] (G : I ⥤ CatObj.{0}) :
    SSet.uliftFunctor.{2}.map (nerveMap G ≫ CoherentNerve.ofNerve CatObj.{0}) ≫ CatInfty.raise =
      strictDiagram (G ⋙ liftCategories.{1}) := by
  ext d S
  refine CoherentNerve.enrichedFunctor_ext_of_sigma fun i j e s => ?_
  refine congrArg (fun t => (⟨_, _, t⟩ : Σ X Y : CatObj.{1}, (sHom X Y).obj e)) ?_
  exact Subtype.ext (Functor.functorHom_ext fun c f => rfl)

/-- **Families of small infinity-categories in the next universe.** -/
theorem map_smallCategories_comp_raise {A : Type 1} [Category.{0} A] {n : ℕ}
    (Φ : A ⥤ (Fin n → SimplexCategory)ᵒᵖ ⥤ CatObj.{0}) :
    SSet.uliftFunctor.{2}.map (smallCategories Φ) ≫ CatInfty.raise =
      strictCategories (Φ ⋙ (Functor.whiskeringRight _ _ _).obj liftCategories.{1}) :=
  congrArg (SSet.uliftFunctor.{2}.map (nerveProd A (DeltaN.{1} n)ᵒᵖ) ≫ ·)
    (map_ofNerve_comp_raise _)

namespace IsOpposite

variable {T : CatInfty.{u} ⟶ CatInfty.{u}} (hT : IsOpposite T)

include hT

/-- The opposites of the members of a strict diagram. -/
theorem areNaturallyEquivalent_strictDiagram {I : Type u} [Category.{0} I] (G : I ⥤ CatObj.{u}) :
    AreNaturallyEquivalent (strictDiagram G ≫ T) (strictDiagram (G ⋙ CatObj.strictOpposite)) :=
  hT.areNaturallyEquivalent_ofNerve.comp_left
    (show SSet.uliftFunctor.{u + 1}.obj (nerve I) ⟶ nerve CatObj.{u} from
      { app _ := ↾fun x => (show ComposableArrows I _ from x.down) ⋙ G
        naturality _ _ _ := rfl })

/-- The opposites of the members of a strict family. -/
theorem areNaturallyEquivalent_strictCategories_comp {A : Type u} [Category.{0} A] {n : ℕ}
    (Φ : A ⥤ (Fin n → SimplexCategory)ᵒᵖ ⥤ CatObj.{u}) :
    AreNaturallyEquivalent (strictCategories Φ ≫ T)
      (strictCategories (Φ ⋙ (Functor.whiskeringRight _ _ _).obj CatObj.strictOpposite)) :=
  (hT.areNaturallyEquivalent_strictDiagram _).comp_left
    (SSet.uliftFunctor.{u + 1}.map (nerveProd A (DeltaN.{u} n)ᵒᵖ))

end IsOpposite

/-- **The opposites of the members of a strict family of small infinity-categories.**  If these are
the products of families of infinity-categories, so are they in the next universe. -/
theorem areNaturallyEquivalent_strictCategories {T : CatInfty.{1} ⟶ CatInfty.{1}}
    (hT : IsOpposite T) {A : Type 1} [Category.{0} A] {n : ℕ}
    (Φ : A ⥤ (Fin n → SimplexCategory)ᵒᵖ ⥤ CatObj.{0})
    {a : nerve A ⊗ NDelta.{1} n ⟶ CatInftyTimes.{0}}
    (ha : AreNaturallyEquivalent (a ≫ CatInftyTimes.product) (smallCategories Φ)) :
    AreNaturallyEquivalent
      (strictCategories (Φ ⋙ (Functor.whiskeringRight _ _ _).obj
        (liftCategories.{1} ⋙ CatObj.strictOpposite)))
      (SSet.uliftFunctor.{2, 1}.map a ≫ CatInftyTimes.raise ≫ CatInftyTimes.product ≫ T) := by
  have : SSet.Quasicategory CatInfty.{1} := Straightening.quasicategory_catInfty
  have h := (areNaturallyEquivalent_raise_product.{0}.comp_left
    (SSet.uliftFunctor.{2}.map a)).trans
      ((SSet.Ulift.areNaturallyEquivalent_map.{2} ha).comp_right CatInfty.raise)
  rw [map_smallCategories_comp_raise] at h
  rw [show Φ ⋙ (Functor.whiskeringRight _ _ _).obj (liftCategories.{1} ⋙ CatObj.strictOpposite) =
    (Φ ⋙ (Functor.whiskeringRight _ _ _).obj liftCategories) ⋙
      (Functor.whiskeringRight _ _ _).obj CatObj.strictOpposite from rfl]
  exact (hT.areNaturallyEquivalent_strictCategories_comp _).symm.trans (h.comp_right T).symm

end Supplements

end
