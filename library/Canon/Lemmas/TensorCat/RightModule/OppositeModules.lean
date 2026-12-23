/-
Right modules as modules over the algebra in the opposite monoidal category.
-/
import Canon.TensorCat.RightModule
import Mathlib.CategoryTheory.Monoidal.Action.Opposites
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.CategoryTheory.Monoidal.Opposite.Mon

/-!
# Right modules and Mathlib's modules

Mathlib has left modules over an algebra, in a category on which a monoidal category acts.  A
monoidal category `C` with the opposite tensor product acts on `C` from the left by the products
from the right, so a right module over an algebra `A` of `C` is a left module over `mop A`.

## Main results

* `TensorCat.RightMod.exists_equivalence_mod`: the two categories are equivalent over `C`.
-/

universe v u

open CategoryTheory MonoidalCategory MonoidalOpposite MonObj

namespace TensorCat.RightMod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [MonObj A]

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

/-- The action of `A` on a right module, as an action of `mop A`. -/
private local instance (M : RightMod A) : ModObj (mop A) M.X where
  smul := M.act
  one_smul := M.act_one
  mul_smul := M.act_mul

/-- A right module, as a module in Mathlib's sense. -/
private def toMod : RightMod A ⥤ CategoryTheory.Mod C (mop A) where
  obj M := ⟨M.X⟩
  map f := { hom := f.1, isModHom := ⟨f.2⟩ }

private instance : (toMod (A := A)).IsEquivalence where
  faithful := ⟨fun h => hom_ext congr(($h).hom)⟩
  full := ⟨fun f => ⟨⟨f.hom, f.isModHom.smul_hom⟩, rfl⟩⟩
  essSurj := ⟨fun N => ⟨⟨N.X, N.mod.smul, N.mod.one_smul, N.mod.mul_smul⟩, ⟨Iso.refl _⟩⟩⟩

/-- **Right modules over `A` are Mathlib's modules** over the algebra `mop A` of the opposite
monoidal category: there is an equivalence of categories that keeps the underlying objects and their
actions. -/
theorem exists_equivalence_mod :
    ∃ (e : RightMod A ≌ CategoryTheory.Mod C (mop A))
      (i : e.functor ⋙ CategoryTheory.Mod.forget (mop A) ≅ forget A), ∀ M : RightMod A,
        γ[mop A, (e.functor.obj M).X] ≫ i.hom.app M =
          i.hom.app M ▷ A ≫ M.act :=
  ⟨toMod.asEquivalence, Iso.refl _, id_intertwine⟩

end TensorCat.RightMod
