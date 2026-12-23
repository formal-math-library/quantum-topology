/-
Pseudofunctors out of a set.
-/
import Mathlib.CategoryTheory.Bicategory.EqToHom
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete

/-!
# Pseudofunctors out of a set

* `StatementNotions.ofFun f`: a family of objects of a bicategory, as a pseudofunctor from the
  discrete bicategory on its index set.
-/

universe w v u t

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace StatementNotions

variable {B : Type u} [Bicategory.{w, v} B] {T : Type t}

/-- A family of objects of a bicategory, as a pseudofunctor from the discrete bicategory on its
index set. -/
@[simps! obj map]
def ofFun (f : T → B) : LocallyDiscrete (Discrete T) ⥤ᵖ B where
  obj x := f x.as.as
  map p := eqToHom (congrArg f (Discrete.eq_of_hom p.as))
  map₂ _ := 𝟙 _
  mapId _ := Iso.refl _
  mapComp p q := eqToHomTransIso (congrArg f (Discrete.eq_of_hom p.as))
    (congrArg f (Discrete.eq_of_hom q.as))
  map₂_whisker_left := by
    rintro ⟨⟨x⟩⟩ ⟨⟨y⟩⟩ ⟨⟨z⟩⟩ ⟨⟨⟨h : x = y⟩⟩⟩ ⟨⟨⟨h' : y = z⟩⟩⟩ ⟨⟨⟨_⟩⟩⟩ _
    subst h h'
    simp
  map₂_whisker_right := by
    rintro ⟨⟨x⟩⟩ ⟨⟨y⟩⟩ ⟨⟨z⟩⟩ ⟨⟨⟨h : x = y⟩⟩⟩ ⟨⟨⟨_⟩⟩⟩ _ ⟨⟨⟨h' : y = z⟩⟩⟩
    subst h h'
    simp
  map₂_associator := by
    rintro ⟨⟨x⟩⟩ ⟨⟨y⟩⟩ ⟨⟨z⟩⟩ ⟨⟨t⟩⟩ ⟨⟨⟨h : x = y⟩⟩⟩ ⟨⟨⟨h' : y = z⟩⟩⟩ ⟨⟨⟨h'' : z = t⟩⟩⟩
    subst h h' h''
    simp
  map₂_left_unitor := by
    rintro ⟨⟨x⟩⟩ ⟨⟨y⟩⟩ ⟨⟨⟨h : x = y⟩⟩⟩
    subst h
    simp
  map₂_right_unitor := by
    rintro ⟨⟨x⟩⟩ ⟨⟨y⟩⟩ ⟨⟨⟨h : x = y⟩⟩⟩
    subst h
    simp

end StatementNotions
