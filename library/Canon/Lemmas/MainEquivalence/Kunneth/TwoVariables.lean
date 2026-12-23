import Mathlib.CategoryTheory.Whiskering

/-!
# Functors of two variables and functors of their values

Let two functors of two variables agree after a functor of the values of the first one and a functor
before the second variable of the other one.  Then they agree after one more functor of the values,
and in one variable if the other one is fixed.

## Main definitions

* `CategoryTheory.Functor.whiskeringComp`: the agreement after one more functor.
* `CategoryTheory.Functor.whiskeringObj`, `CategoryTheory.Functor.whiskeringFlipObj`: one variable
  is fixed.
-/

noncomputable section

namespace CategoryTheory.Functor

variable {A C C' D D' D'' : Type*} [Category* A] [Category* C] [Category* C'] [Category* D]
  [Category* D'] [Category* D''] {p : A ⥤ C ⥤ D} {p' : A ⥤ C' ⥤ D'} {f : D ⥤ D'} {g : C ⥤ C'}

/-- The agreement after one more functor of the values. -/
def whiskeringComp {f' : D' ⥤ D''} {q : A ⥤ C' ⥤ D''}
    (i : p ⋙ (whiskeringRight _ _ _).obj f ≅ p' ⋙ (whiskeringLeft _ _ _).obj g)
    (j : p' ⋙ (whiskeringRight _ _ _).obj f' ≅ q) :
    p ⋙ (whiskeringRight _ _ _).obj (f ⋙ f') ≅ q ⋙ (whiskeringLeft _ _ _).obj g :=
  isoWhiskerRight i ((whiskeringRight _ _ _).obj f') ≪≫
    isoWhiskerRight j ((whiskeringLeft _ _ _).obj g)

/-- The first variable is fixed. -/
def whiskeringObj
    (i : p ⋙ (whiskeringRight _ _ _).obj f ≅ p' ⋙ (whiskeringLeft _ _ _).obj g) (a : A) :
    p.obj a ⋙ f ≅ g ⋙ p'.obj a := i.app a

/-- The second variable is fixed. -/
def whiskeringFlipObj
    (i : p ⋙ (whiskeringRight _ _ _).obj f ≅ p' ⋙ (whiskeringLeft _ _ _).obj g) (c : C) :
    p.flip.obj c ⋙ f ≅ p'.flip.obj (g.obj c) := ((flipFunctor _ _ _).mapIso i).app c

end CategoryTheory.Functor

end
