import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Opposite

/-!
# Monoidal functors on opposite categories

The opposite of a monoidal functor is monoidal. A discrete monoidal category is its own opposite.

## Main definitions

* `CategoryTheory.Functor.monoidalOp`: opposites of monoidal functors.
* `CategoryTheory.Discrete.monoidalOpposite`: discrete categories.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory Opposite

namespace CategoryTheory

noncomputable section

/-- The opposite of a monoidal functor is monoidal. -/
abbrev Functor.monoidalOp {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂}
    [Category.{v₂} D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] : F.op.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (Functor.Monoidal.εIso F).symm.op
      μIso := fun A B => (Functor.Monoidal.μIso F A.unop B.unop).symm.op
      μIso_hom_natural_left := fun f B => congrArg Quiver.Hom.op
        (Functor.OplaxMonoidal.δ_natural_left F f.unop B.unop)
      μIso_hom_natural_right := fun A f => congrArg Quiver.Hom.op
        (Functor.OplaxMonoidal.δ_natural_right F A.unop f.unop)
      associativity := fun A B E => congrArg Quiver.Hom.op ((Category.assoc _ _ _).trans
        ((Functor.OplaxMonoidal.associativity_inv F A.unop B.unop E.unop).symm.trans
          (Category.assoc _ _ _).symm))
      left_unitality := fun A => congrArg Quiver.Hom.op
        ((Functor.OplaxMonoidal.left_unitality F A.unop).trans (Category.assoc _ _ _).symm)
      right_unitality := fun A => congrArg Quiver.Hom.op
        ((Functor.OplaxMonoidal.right_unitality F A.unop).trans (Category.assoc _ _ _).symm) }

/-- A discrete monoidal category is its own opposite, as a monoidal category. -/
abbrev Discrete.monoidalOpposite (M : Type*) [AddMonoid M] :
    (Discrete.opposite M).functor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => Subsingleton.elim _ _
      μIso_hom_natural_right := fun _ _ => Subsingleton.elim _ _
      associativity := fun _ _ _ => Subsingleton.elim _ _
      left_unitality := fun _ => Subsingleton.elim _ _
      right_unitality := fun _ => Subsingleton.elim _ _ }

end

end CategoryTheory
