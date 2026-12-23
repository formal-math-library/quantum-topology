import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Opposite

/-!
# Functors between monoidal opposites

A monoidal functor `E ⥤ D` is also a monoidal functor `Eᴹᵒᵖ ⥤ Dᴹᵒᵖ`, an equivalence when the
original one is.
-/

open CategoryTheory MonoidalCategory MonoidalOpposite

namespace Canon

universe v' v'' u' u''

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] {E : Type u''} [Category.{v''} E]
  [MonoidalCategory E] (G : E ⥤ D)

/-- A functor read between the monoidal opposites. -/
def mopMap : Eᴹᵒᵖ ⥤ Dᴹᵒᵖ := unmopFunctor E ⋙ G ⋙ mopFunctor D

/-- The opposite of a monoidal functor is monoidal. -/
def mopMapCore [G.Monoidal] : (mopMap G).CoreMonoidal where
  εIso := (Functor.Monoidal.εIso G).mop
  μIso X Y := (Functor.Monoidal.μIso G Y.unmop X.unmop).mop
  μIso_hom_natural_left f X := Quiver.Hom.unmop_inj
    (Functor.LaxMonoidal.μ_natural_right G X.unmop f.unmop)
  μIso_hom_natural_right X f := Quiver.Hom.unmop_inj
    (Functor.LaxMonoidal.μ_natural_left G f.unmop X.unmop)
  associativity X Y Z := Quiver.Hom.unmop_inj (by
    change G.obj Z.unmop ◁ Functor.LaxMonoidal.μ G Y.unmop X.unmop ≫
        Functor.LaxMonoidal.μ G Z.unmop (Y.unmop ⊗ X.unmop) ≫ G.map (α_ _ _ _).inv =
      (α_ _ _ _).inv ≫ Functor.LaxMonoidal.μ G Z.unmop Y.unmop ▷ G.obj X.unmop ≫
        Functor.LaxMonoidal.μ G (Z.unmop ⊗ Y.unmop) X.unmop
    rw [← Category.assoc, ← Category.assoc, ← cancel_mono (G.map (α_ _ _ _).hom)]
    simp)
  left_unitality X := Quiver.Hom.unmop_inj (Functor.LaxMonoidal.right_unitality G X.unmop)
  right_unitality X := Quiver.Hom.unmop_inj (Functor.LaxMonoidal.left_unitality G X.unmop)

instance [G.Monoidal] : (mopMap G).Monoidal := (mopMapCore G).toMonoidal

instance [G.IsEquivalence] : (mopMap G).IsEquivalence :=
  haveI : (unmopFunctor E).IsEquivalence := (MonoidalOpposite.unmopEquiv E).isEquivalence_functor
  haveI : (mopFunctor D).IsEquivalence := (MonoidalOpposite.mopEquiv D).isEquivalence_functor
  inferInstanceAs (unmopFunctor E ⋙ G ⋙ mopFunctor D).IsEquivalence

end Canon
