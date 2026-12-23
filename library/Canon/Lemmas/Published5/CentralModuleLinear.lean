/-
The category of modules over a commutative algebra of the Drinfeld centre is linear.
-/
import Canon.CategoryTheory.Monoidal.Fusion.ExactPair
import Canon.Lemmas.Bimod.Basic
import Canon.Lemmas.Published5.LocalCentre

/-!
# Modules over an algebra of the Drinfeld centre form a linear category

Let `A` be a commutative algebra of the Drinfeld centre of a monoidal category whose tensor product
is additive, or linear, in each variable.  The right modules over the underlying algebra form a
preadditive, or linear, category, whose tensor product has the same property.  So has the functor
from local modules to its Drinfeld centre.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits TensorCat

namespace Published5.CentralMod

variable {D : Type u} [Category.{v} D] [Preadditive D] [MonoidalCategory D] [MonoidalPreadditive D]
variable {A : DrinfeldCenter D} [MonObj A] (k : Type w) [Field k] [Linear k D] [MonoidalLinear k D]

section Modules

attribute [local instance] Bimod.bimodPreadditive Bimod.bimodLinear

/-- Sums of morphisms of modules are sums of the underlying morphisms. -/
noncomputable instance preadditive : Preadditive (CentralMod A) :=
  inferInstanceAs (Preadditive (leftThroughRight A).FullSubcategory)

/-- Multiples of morphisms of modules are multiples of the underlying morphisms. -/
noncomputable instance linear : Linear k (CentralMod A) :=
  inferInstanceAs (Linear k (leftThroughRight A).FullSubcategory)

end Modules

/-- The morphism underlying a zero morphism. -/
theorem zero_val (M N : CentralMod A) : val (0 : M ⟶ N) = 0 :=
  rfl

/-- The morphism underlying a sum of morphisms. -/
theorem add_val {M N : CentralMod A} (f g : M ⟶ N) : val (f + g) = val f + val g :=
  rfl

/-- The morphism underlying a multiple of a morphism. -/
theorem smul_val {M N : CentralMod A} (c : k) (f : M ⟶ N) : val (c • f) = c • val f :=
  rfl

variable [IsCommMonObj A] [HasCoequalizers D]
variable [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The tensor product of modules is additive in each variable. -/
instance monoidalPreadditive : MonoidalPreadditive (CentralMod A) where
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

/-- The tensor product of modules is linear in each variable. -/
instance monoidalLinear : MonoidalLinear k (CentralMod A) where
  whiskerLeft_smul M {N₁ N₂} c f := hom_ext <| (cancel_epi (tensorπ M N₁)).1 <| by
    rw [tensorπ_whiskerLeft, smul_val, smul_val, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, Linear.comp_smul, tensorπ_whiskerLeft]
  smul_whiskerRight c {M₁ M₂} f N := hom_ext <| (cancel_epi (tensorπ M₁ N)).1 <| by
    rw [tensorπ_whiskerRight, smul_val, smul_val, MonoidalLinear.smul_whiskerRight,
      Linear.smul_comp, Linear.comp_smul, tensorπ_whiskerRight]

/-- The functor from local modules to the centre is additive. -/
instance localCentre_additive : (localCentre A).Additive where
  map_add := rfl

/-- The functor from local modules to the centre is linear. -/
instance localCentre_linear : (localCentre A).Linear k where
  map_smul _ _ := rfl

end Published5.CentralMod
