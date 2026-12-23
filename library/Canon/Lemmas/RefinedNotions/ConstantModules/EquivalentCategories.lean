import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.LocalizationDeformation

/-!
# Localisations of equivalent categories

An equivalence of categories carries the localisations of the one to the localisations of the other.
The classes of morphisms contain the isomorphisms and are closed under composition.

## Main results

* `RefinedNotions.ConstantModules.isLocalizationAt_nerveMap_equivalence_iff`
-/

universe v u

open CategoryTheory SSet InfinityCat CobordismGeneral.Localisation

namespace RefinedNotions.ConstantModules

variable {X Y : Type u} [Category.{v} X] [Category.{v} Y] (J : X ⥤ Y) [J.IsEquivalence]
  {T : MorphismProperty Y} (hiso : ∀ ⦃a b : Y⦄ (f : a ⟶ b) [IsIso f], T f)
  (hcomp : ∀ ⦃a b c : Y⦄ (f : a ⟶ b) (g : b ⟶ c), T f → T g → T (f ≫ g))
  {M : SSet.{max v u}} [Quasicategory M] {m : nerve Y ⟶ M}

include hiso hcomp

/-- A map on the nerve of a category is a localisation exactly when it is one after an
equivalence. -/
theorem isLocalizationAt_nerveMap_equivalence_iff :
    IsLocalizationAt (nerveEdges (T.inverseImage J)) (nerveMap J ≫ m) ↔
      IsLocalizationAt (nerveEdges T) m := by
  let e := J.asEquivalence
  have hu : ∀ x, IsIso (e.unit.app x) := fun x => (e.unitIso.app x).isIso_hom
  have hinv : ∀ ⦃a b : Y⦄ (f : a ⟶ b), T f → T (J.map (e.inverse.map f)) := fun a b f hf => by
    rw [show J.map (e.inverse.map f) = e.counit.app a ≫ f ≫ e.counitInv.app b from
      e.fun_inv_map a b f]
    exact hcomp _ _ (@hiso _ _ _ (e.counitIso.app a).isIso_hom)
      (hcomp _ _ hf (@hiso _ _ _ (e.counitIso.app b).isIso_inv))
  have hunit : ∀ x, T (J.map (e.unit.app x)) := fun x => hiso (J.map (e.unit.app x))
  have hcounit : ∀ x, T (e.counitInv.app x) := fun x => @hiso _ _ _ (e.counitIso.app x).isIso_inv
  refine ⟨fun h => ?_, fun h => isLocalizationAt_nerveMap_comp_of_deformation h J e.inverse
    (fun _ _ _ hf => hf) hinv e.unit hunit e.counitInv hcounit⟩
  refine isLocalizationAt_of_natEquiv inferInstance inferInstance
    (isLocalizationAt_nerveMap_comp_of_deformation (T := T) h e.inverse J hinv
      (fun _ _ _ hf => hf) e.counitInv hcounit e.unit hunit)
    (?_ : NatEquiv (nerveMap (e.inverse ⋙ e.functor) ≫ m) (nerveMap (𝟭 Y) ≫ m))
  exact natEquiv_nerveMap_comp_of_app (T := MorphismProperty.isomorphisms Y)
    (fun z hz => by
      obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective z
      have : IsIso f := hz
      exact LocalizationExistence.isInvertibleEdge_app m (isInvertibleEdge_nerve_mk₁ f))
    e.counit fun x => (e.counitIso.app x).isIso_hom

end RefinedNotions.ConstantModules
