import Canon.CategoryTheory.Collage
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Sums.Basic

/-!
# Elements of functors on collages and on sums

A functor from the elements of a functor `Z` on the collage of a profunctor is given by functors
from the elements of `Z` over both categories and, compatibly with them, a morphism for every
element of the profunctor and every value of `Z` at its source.

## Main definitions

* `CategoryTheory.Collage.elementsFunctor`: functors from elements over a collage.
* `CategoryTheory.Functor.sumElements`: functors from elements over a sum.
-/

universe v v' w u u' u''

open Opposite

namespace CategoryTheory

namespace Collage

variable {M : Type u} [Category.{v} M] {N : Type u'} [Category.{v} N] {P : Mᵒᵖ ⥤ N ⥤ Type v}
  {D : Type u''} [Category.{v'} D]

/-- A functor from the elements of a functor on a collage. -/
def elementsFunctor (Z : Collage P ⥤ Type w) (F : (inclLeft ⋙ Z).Elements ⥤ D)
    (G : (inclRight ⋙ Z).Elements ⥤ D)
    (cross : ∀ (A : (inclLeft ⋙ Z).Elements) (B : (inclRight ⋙ Z).Elements)
      (x : (left A.1 : Collage P) ⟶ right B.1), Z.map x A.2 = B.2 → (F.obj A ⟶ G.obj B))
    (hF : ∀ {A A' : (inclLeft ⋙ Z).Elements} (f : A ⟶ A') (B : (inclRight ⋙ Z).Elements)
      (x : (left A'.1 : Collage P) ⟶ right B.1) (h : Z.map x A'.2 = B.2) h',
      cross A B (inclLeft.map f.1 ≫ x) h' = F.map f ≫ cross A' B x h)
    (hG : ∀ (A : (inclLeft ⋙ Z).Elements) {B B' : (inclRight ⋙ Z).Elements} (g : B ⟶ B')
      (x : (left A.1 : Collage P) ⟶ right B.1) (h : Z.map x A.2 = B.2) h',
      cross A B' (x ≫ inclRight.map g.1) h' = cross A B x h ≫ G.map g) : Z.Elements ⥤ D where
  obj
    | ⟨.left a, z⟩ => F.obj ⟨a, z⟩
    | ⟨.right b, z⟩ => G.obj ⟨b, z⟩
  map {x y} f :=
    match x, y, f with
    | ⟨.left _, _⟩, ⟨.left _, _⟩, f => F.map ⟨f.1, f.2⟩
    | ⟨.left a, z⟩, ⟨.right b, z'⟩, f => cross ⟨a, z⟩ ⟨b, z'⟩ f.1 f.2
    | ⟨.right _, _⟩, ⟨.right _, _⟩, f => G.map ⟨f.1, f.2⟩
    | ⟨.right _, _⟩, ⟨.left _, _⟩, f => PEmpty.elim f.1
  map_id x := by
    rcases x with ⟨a | b, z⟩
    · exact F.map_id ⟨a, z⟩
    · exact G.map_id ⟨b, z⟩
  map_comp {x y z} f g := by
    rcases x with ⟨a | b, x⟩ <;> rcases y with ⟨a' | b', y⟩ <;> rcases z with ⟨a'' | b'', z⟩
    · exact F.map_comp (X := ⟨a, x⟩) (Y := ⟨a', y⟩) (Z := ⟨a'', z⟩) ⟨f.1, f.2⟩ ⟨g.1, g.2⟩
    · exact hF (A := ⟨a, x⟩) (A' := ⟨a', y⟩) ⟨f.1, f.2⟩ ⟨b'', z⟩ g.1 g.2 _
    · exact PEmpty.elim g.1
    · exact hG ⟨a, x⟩ (B := ⟨b', y⟩) (B' := ⟨b'', z⟩) ⟨g.1, g.2⟩ f.1 f.2 _
    · exact PEmpty.elim f.1
    · exact PEmpty.elim f.1
    · exact PEmpty.elim g.1
    · exact G.map_comp (X := ⟨b, x⟩) (Y := ⟨b', y⟩) (Z := ⟨b'', z⟩) ⟨f.1, f.2⟩ ⟨g.1, g.2⟩

end Collage

namespace Functor

variable {M : Type u} [Category.{v} M] {N : Type u'} [Category.{v} N] {D : Type u''}
  [Category.{v'} D]

/-- A functor from the elements of a functor on a sum of categories. -/
def sumElements (Z : M ⊕ N ⥤ Type w) (F : (Sum.inl_ M N ⋙ Z).Elements ⥤ D)
    (G : (Sum.inr_ M N ⋙ Z).Elements ⥤ D) : Z.Elements ⥤ D where
  obj
    | ⟨.inl a, z⟩ => F.obj ⟨a, z⟩
    | ⟨.inr b, z⟩ => G.obj ⟨b, z⟩
  map {x y} f :=
    match x, y, f with
    | ⟨.inl _, _⟩, ⟨.inl _, _⟩, f => F.map ⟨f.1.down, f.2⟩
    | ⟨.inr _, _⟩, ⟨.inr _, _⟩, f => G.map ⟨f.1.down, f.2⟩
    | ⟨.inl _, _⟩, ⟨.inr _, _⟩, f => PEmpty.elim f.1
    | ⟨.inr _, _⟩, ⟨.inl _, _⟩, f => PEmpty.elim f.1
  map_id x := by
    rcases x with ⟨a | b, z⟩
    · exact F.map_id ⟨a, z⟩
    · exact G.map_id ⟨b, z⟩
  map_comp {x y z} f g := by
    rcases x with ⟨a | b, x⟩ <;> rcases y with ⟨a' | b', y⟩ <;> rcases z with ⟨a'' | b'', z⟩ <;>
      first
        | exact PEmpty.elim f.1
        | exact PEmpty.elim g.1
        | exact F.map_comp (X := ⟨a, x⟩) (Y := ⟨a', y⟩) (Z := ⟨a'', z⟩) ⟨f.1.down, f.2⟩
            ⟨g.1.down, g.2⟩
        | exact G.map_comp (X := ⟨b, x⟩) (Y := ⟨b', y⟩) (Z := ⟨b'', z⟩) ⟨f.1.down, f.2⟩
            ⟨g.1.down, g.2⟩

end Functor

end CategoryTheory
