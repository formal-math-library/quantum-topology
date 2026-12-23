import Canon.TensorCat.LocalModule.Braided
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The tensor product of local modules is bilinear

Let `A` be a commutative algebra of a braided monoidal category `C` that has coequalizers
preserved by the tensor product in each variable.  The tensor product `M ⊗_A N` of local modules
is a quotient of `M ⊗ N`, and `f ⊗_A g` is induced by `f ⊗ g`; so the tensor product of local
modules is additive, respectively `k`-linear, in each variable as soon as that of `C` is.

* `TensorCat.LocalMod.monoidalPreadditive`, `TensorCat.LocalMod.monoidalLinear`.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

namespace LocalMod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A]

section Val

variable [Preadditive C] [MonoidalPreadditive C]

/-- The underlying morphism of the zero morphism of local modules. -/
theorem zero_val (M N : LocalMod A) : (0 : M ⟶ N).1 = 0 :=
  rfl

/-- The underlying morphism of a sum of morphisms of local modules. -/
theorem add_val {M N : LocalMod A} (f g : M ⟶ N) : (f + g).1 = f.1 + g.1 :=
  rfl

/-- The underlying morphism of a scalar multiple of a morphism of local modules. -/
theorem smul_val (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C] {M N : LocalMod A}
    (r : k) (f : M ⟶ N) : (r • f).1 = r • f.1 :=
  rfl

end Val

variable [IsCommMonObj A]
variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
variable [Preadditive C] [MonoidalPreadditive C]

/-- The tensor product of local modules is additive in each variable. -/
instance monoidalPreadditive : MonoidalPreadditive (LocalMod A) where
  whiskerLeft_zero {M N₁ N₂} := hom_ext <| (cancel_epi (tensorπ M N₁)).1 <| by
    rw [tensorπ_whiskerLeft, zero_val, zero_val, MonoidalPreadditive.whiskerLeft_zero, zero_comp,
      comp_zero]
  zero_whiskerRight {N M₁ M₂} := hom_ext <| (cancel_epi (tensorπ M₁ N)).1 <| by
    rw [tensorπ_whiskerRight, zero_val, zero_val, MonoidalPreadditive.zero_whiskerRight,
      zero_comp, comp_zero]
  whiskerLeft_add {M N₁ N₂} f g := hom_ext <| (cancel_epi (tensorπ M N₁)).1 <| by
    rw [tensorπ_whiskerLeft, add_val, add_val, MonoidalPreadditive.whiskerLeft_add,
      Preadditive.add_comp, Preadditive.comp_add, tensorπ_whiskerLeft, tensorπ_whiskerLeft]
  add_whiskerRight {N M₁ M₂} f g := hom_ext <| (cancel_epi (tensorπ M₁ N)).1 <| by
    rw [tensorπ_whiskerRight, add_val, add_val, MonoidalPreadditive.add_whiskerRight,
      Preadditive.add_comp, Preadditive.comp_add, tensorπ_whiskerRight, tensorπ_whiskerRight]

variable (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C]

/-- The tensor product of local modules is `k`-linear in each variable. -/
instance monoidalLinear : MonoidalLinear k (LocalMod A) where
  whiskerLeft_smul M {N₁ N₂} r f := hom_ext <| (cancel_epi (tensorπ M N₁)).1 <| by
    rw [tensorπ_whiskerLeft, smul_val, smul_val, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, Linear.comp_smul, tensorπ_whiskerLeft]
  smul_whiskerRight r {M₁ M₂} f N := hom_ext <| (cancel_epi (tensorπ M₁ N)).1 <| by
    rw [tensorπ_whiskerRight, smul_val, smul_val, MonoidalLinear.smul_whiskerRight,
      Linear.smul_comp, Linear.comp_smul, tensorπ_whiskerRight]

end LocalMod

end TensorCat
