/-
Components of isomorphisms between composites of functors.
-/
import Mathlib.CategoryTheory.Shift.CommShift

/-!
# Components of isomorphisms between composites of functors

The component of an isomorphism of composites at an object, with its ends written as values of the
single functors.  For variable functors both forms of the ends agree at once, while for functors
between derived categories they agree only after both have been evaluated.

## Main definitions

* `KernelCalculus.CategoryTheory.Iso.appComp`, `KernelCalculus.CategoryTheory.Iso.appCompLeft`,
  `KernelCalculus.CategoryTheory.Iso.appSelf`
* `KernelCalculus.CategoryTheory.Iso.appEvaluation`, `KernelCalculus.CategoryTheory.Iso.appAppLeft`,
  `CategoryTheory.Iso.appAppRight`
* `KernelCalculus.CategoryTheory.Iso.appRight`, `KernelCalculus.CategoryTheory.Iso.appShift`
-/

namespace KernelCalculus.CategoryTheory.Iso

open _root_.CategoryTheory

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]

/-- A component of an isomorphism between two composites. -/
def appComp {F : A ⥤ B} {G : B ⥤ D} {F' : A ⥤ C} {G' : C ⥤ D} (e : F ⋙ G ≅ F' ⋙ G') (x : A) :
    G.obj (F.obj x) ≅ G'.obj (F'.obj x) :=
  e.app x

/-- A component of an isomorphism from a composite. -/
def appCompLeft {F : A ⥤ B} {G : B ⥤ C} {H : A ⥤ C} (e : F ⋙ G ≅ H) (x : A) :
    G.obj (F.obj x) ≅ H.obj x :=
  e.app x

/-- A component of an isomorphism to the identity. -/
def appSelf {F : A ⥤ A} (e : F ≅ 𝟭 A) (x : A) : F.obj x ≅ x :=
  e.app x

/-- A component of an isomorphism from a bifunctor evaluated in its second place. -/
def appEvaluation {F : A ⥤ B ⥤ C} {y : B} {H : A ⥤ C} (e : F ⋙ (evaluation B C).obj y ≅ H)
    (x : A) : (F.obj x).obj y ≅ H.obj x :=
  e.app x

/-- A component of an isomorphism that takes a functor out of the first place of a bifunctor. -/
def appAppLeft {S : A ⥤ A} {K : A ⥤ B ⥤ C} {T : C ⥤ C}
    (e : S ⋙ K ≅ K ⋙ (Functor.whiskeringRight B C C).obj T) (x : A) (y : B) :
    (K.obj (S.obj x)).obj y ≅ T.obj ((K.obj x).obj y) :=
  (e.app x).app y

/-- A component of an isomorphism that takes a functor out of the second place of a bifunctor. -/
def appAppRight {S : B ⥤ B} {K : A ⥤ B ⥤ C} {T : C ⥤ C}
    (e : K ⋙ (Functor.whiskeringLeft B B C).obj S ≅ K ⋙ (Functor.whiskeringRight B C C).obj T)
    (x : A) (y : B) : (K.obj x).obj (S.obj y) ≅ T.obj ((K.obj x).obj y) :=
  (e.app x).app y

/-- The same at an object of the first place alone. -/
def appRight {S : B ⥤ B} {K : A ⥤ B ⥤ C} {T : C ⥤ C}
    (e : K ⋙ (Functor.whiskeringLeft B B C).obj S ≅ K ⋙ (Functor.whiskeringRight B C C).obj T)
    (x : A) : S ⋙ K.obj x ≅ K.obj x ⋙ T :=
  e.app x

/-- A shifted component of an isomorphism to a composite whose second functor respects shifts. -/
def appShift {M : Type*} [AddMonoid M] [HasShift B M] [HasShift C M] {H : A ⥤ C} {F : A ⥤ B}
    {G : B ⥤ C} [G.CommShift M] (e : H ≅ F ⋙ G) (m : M) (x : A) :
    (H.obj x)⟦m⟧ ≅ G.obj ((F.obj x)⟦m⟧) :=
  (shiftFunctor C m).mapIso (e.app x) ≪≫ ((G.commShiftIso m).app (F.obj x)).symm

end KernelCalculus.CategoryTheory.Iso
