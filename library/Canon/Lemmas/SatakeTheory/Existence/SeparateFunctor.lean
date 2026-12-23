import Canon.Lemmas.SatakeTheory.Existence.SeparateTuples
import Canon.Lemmas.SatakeTheory.Existence.StepAlgebra
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Algebras over one label on separate labels

The tuples of an algebra over one label have universal images on the tuples of separate labels.
They are the values of a functor, because a map from steps to a tuple of separate labels is a map
to its labels.

## Main definitions and results

* `SatakeTheory.StepAlgebra.separateFunctor`: the functor.
* `SatakeTheory.StepAlgebra.comp_separateFunctor_map`: it is known from maps of steps.
-/

universe w v u

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory.StepAlgebra

variable {𝒳 : Type u} [Category.{v} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}} (A : StepAlgebra P)
  {S : ObjectProperty.FullSubcategory IsSeparate.{w} → 𝒳}
  (s : ∀ X, A.tuple (labelCount X.obj) ⟶ S X)
  [∀ X, P.IsStronglyCocartesian (joinLabels X.obj) (s X)]

variable {X Y Z : ObjectProperty.FullSubcategory IsSeparate.{w}}

/-- A map of tuples of separate labels has one lift compatible with the maps of their labels. -/
theorem existsUnique_separate (f : X ⟶ Y) : ∃! φ : S X ⟶ S Y, P.IsHomLift f.hom φ ∧
    ∀ g, g ≫ joinLabels Y.obj = joinLabels X.obj ≫ f.hom → s X ≫ φ = A.map g ≫ s Y := by
  obtain ⟨g, hg, hu⟩ := existsUnique_comp_joinLabels (joinLabels X.obj ≫ f.hom) Y.2
  have : P.IsHomLift (joinLabels X.obj ≫ f.hom) (A.map g ≫ s Y) :=
    isHomLift_of_eq inferInstance hg
  obtain ⟨φ, ⟨hφ, hc⟩, hφu⟩ := Functor.IsStronglyCocartesian.universal_property (p := P)
    (joinLabels X.obj) (s X) f.hom _ rfl (A.map g ≫ s Y)
  exact ⟨φ, ⟨hφ, fun g' hg' => hu g' hg' ▸ hc⟩, fun φ' ⟨h, h'⟩ => hφu φ' ⟨h, h' g hg⟩⟩

/-- **The universal images of an algebra on separate labels are a functor.** -/
def separateFunctor : ObjectProperty.FullSubcategory IsSeparate.{w} ⥤ 𝒳 where
  obj := S
  map f := (A.existsUnique_separate s f).choose
  map_id X := by
    refine ((A.existsUnique_separate s (𝟙 X)).choose_spec.2 _ ⟨IsHomLift.id
      (IsHomLift.codomain_eq P (joinLabels X.obj) (s X)), fun g hg => ?_⟩).symm
    obtain rfl : g = 𝟙 _ := (existsUnique_comp_joinLabels (joinLabels X.obj) X.2).unique
      (hg.trans (Category.comp_id _)) (Category.id_comp _)
    rw [map_id, Category.id_comp, Category.comp_id]
  map_comp {X Y Z} f g := by
    obtain ⟨⟨hf, hf'⟩, -⟩ := (A.existsUnique_separate s f).choose_spec
    obtain ⟨⟨hg, hg'⟩, -⟩ := (A.existsUnique_separate s g).choose_spec
    refine ((A.existsUnique_separate s (f ≫ g)).choose_spec.2 _ ⟨?_, fun h hh => ?_⟩).symm
    · exact inferInstanceAs (P.IsHomLift (f.hom ≫ g.hom) _)
    · obtain ⟨a, ha, -⟩ := existsUnique_comp_joinLabels (joinLabels X.obj ≫ f.hom) Y.2
      obtain ⟨b, hb, -⟩ := existsUnique_comp_joinLabels (joinLabels Y.obj ≫ g.hom) Z.2
      obtain rfl : h = a ≫ b := (existsUnique_comp_joinLabels (joinLabels X.obj ≫ f.hom ≫ g.hom)
        Z.2).unique hh (by rw [Category.assoc, hb, reassoc_of% ha])
      rw [reassoc_of% hf' a ha, hg' b hb, map_comp, Category.assoc]

theorem isHomLift_separateFunctor_map (f : X ⟶ Y) :
    P.IsHomLift f.hom ((A.separateFunctor s).map f) :=
  (A.existsUnique_separate s f).choose_spec.1.1

/-- The functor is known from maps of steps. -/
theorem comp_separateFunctor_map (f : X ⟶ Y)
    (g : steps (labelCount X.obj) ⟶ steps (labelCount Y.obj))
    (h : g ≫ joinLabels Y.obj = joinLabels X.obj ≫ f.hom) :
    s X ≫ (A.separateFunctor s).map f = A.map g ≫ s Y :=
  (A.existsUnique_separate s f).choose_spec.1.2 g h

end SatakeTheory.StepAlgebra
