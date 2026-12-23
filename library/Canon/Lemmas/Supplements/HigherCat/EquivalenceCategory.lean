import Canon.Lemmas.HigherCat.NerveEquivalence
import Mathlib.CategoryTheory.ObjectProperty.Basic

/-!
# Categories of equivalences of diagrams

The diagrams of simplicial sets with a given property form a category with the levelwise weak
equivalences as arrows.  Its nerve is the ∞-groupoid of these diagrams: the space of objects of
Rezk's classification diagram.

## Main definitions

* `Supplements.EquivalenceCategory P`: the category of equivalences.
* `Supplements.EquivalenceCategory.lift`: functors into it.
* `Supplements.EquivalenceCategory.liftHom`: natural levelwise weak equivalences.
* `Supplements.EquivalenceCategory.restrict p h`: restriction along a functor of shapes.
-/

universe u v

open CategoryTheory Simplicial Opposite HigherCat

namespace Supplements

variable {D : Type} [SmallCategory D]

/-- The diagrams of simplicial sets with the property `P`, as objects of the category whose arrows
are the levelwise weak equivalences. -/
@[ext]
structure EquivalenceCategory (P : ObjectProperty (D ⥤ SSet.{0})) where
  /-- The diagram. -/
  diagram : D ⥤ SSet.{0}
  /-- It has the property. -/
  property : P diagram

namespace EquivalenceCategory

variable {P : ObjectProperty (D ⥤ SSet.{0})}

instance : Category.{0} (EquivalenceCategory P) where
  Hom F G := {f : F.diagram ⟶ G.diagram // ∀ d, IsWeakEquivalence (f.app d)}
  id _ := ⟨𝟙 _, fun _ => isWeakEquivalence_id _⟩
  comp f g := ⟨f.1 ≫ g.1, fun d => (f.2 d).comp (g.2 d)⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

variable (P) in
/-- The diagrams of the category. -/
@[simps]
def forget : EquivalenceCategory P ⥤ D ⥤ SSet.{0} where
  obj F := F.diagram
  map f := f.1

variable {A : Type u} [Category.{v} A] {Φ Ψ : A ⥤ D ⥤ SSet.{0}}

/-- A functor to diagrams with the property, all of whose maps are levelwise weak equivalences. -/
@[simps]
def lift (Φ : A ⥤ D ⥤ SSet.{0}) (h : ∀ a, P (Φ.obj a))
    (h' : ∀ {a b : A} (f : a ⟶ b) d, IsWeakEquivalence ((Φ.map f).app d)) :
    A ⥤ EquivalenceCategory P where
  obj a := ⟨Φ.obj a, h a⟩
  map f := ⟨Φ.map f, h' f⟩
  map_id a := Subtype.ext (Φ.map_id a)
  map_comp f g := Subtype.ext (Φ.map_comp f g)

/-- A natural levelwise weak equivalence between such functors. -/
@[simps]
def liftHom {F G : A ⥤ EquivalenceCategory P} (α : F ⋙ forget P ⟶ G ⋙ forget P)
    (hα : ∀ a d, IsWeakEquivalence ((α.app a).app d)) : F ⟶ G where
  app a := ⟨α.app a, hα a⟩
  naturality _ _ f := Subtype.ext (α.naturality f)

variable {C : Type} [SmallCategory C] {Q : ObjectProperty (C ⥤ SSet.{0})}

/-- Restriction of diagrams along a functor of shapes. -/
def restrict (p : C ⥤ D) (h : ∀ Y, P Y → Q (p ⋙ Y)) :
    EquivalenceCategory P ⥤ EquivalenceCategory Q :=
  lift (forget P ⋙ (Functor.whiskeringLeft C D SSet.{0}).obj p) (fun Y => h _ Y.property)
    fun f _ => f.2 _

end EquivalenceCategory

end Supplements
