import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Preadditive.Opposite

/-!
# The opposite of a linear category

The opposite category of a linear category is linear with the same scalars.
-/

universe w v u

open CategoryTheory Opposite

namespace Canon.ModuleActions

variable (k : Type w) [Semiring k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]

/-- The opposite category with the same scalars. -/
@[implicit_reducible]
def linearOpposite : Linear k Cᵒᵖ where
  homModule _ _ :=
    { smul := fun a f => (a • f.unop).op
      one_smul := fun f => Quiver.Hom.unop_inj (one_smul k f.unop)
      mul_smul := fun a b f => Quiver.Hom.unop_inj (mul_smul a b f.unop)
      smul_zero := fun a => Quiver.Hom.unop_inj (smul_zero a)
      smul_add := fun a f g => Quiver.Hom.unop_inj (smul_add a f.unop g.unop)
      add_smul := fun a b f => Quiver.Hom.unop_inj (add_smul a b f.unop)
      zero_smul := fun f => Quiver.Hom.unop_inj (zero_smul k f.unop) }
  smul_comp _ _ _ a f g := Quiver.Hom.unop_inj (Linear.comp_smul _ _ _ g.unop a f.unop)
  comp_smul _ _ _ f a g := Quiver.Hom.unop_inj (Linear.smul_comp _ _ _ a g.unop f.unop)

end Canon.ModuleActions
