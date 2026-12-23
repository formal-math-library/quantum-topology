import Mathlib.Algebra.Module.TransferInstance
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Opposite
import Mathlib.CategoryTheory.Preadditive.Transfer

/-!
# Linear structures on the category with reversed tensor product

Reversing the tensor product changes nothing but the monoidal structure, so it keeps preadditive,
linear and abelian structures, and their compatibility with the tensor product. These are not
instances.
-/

open CategoryTheory Limits MonoidalOpposite

namespace Canon

universe w v u

variable {C : Type u} [Category.{v} C]

/-- The addition of morphisms of the category with reversed tensor product. -/
@[implicit_reducible]
def mopPreadditive [Preadditive C] : Preadditive Cᴹᵒᵖ :=
  Preadditive.ofFullyFaithful
    (F := unmopFunctor C) ⟨fun f => f.mop, fun _ => rfl, fun _ => rfl⟩

/-- The category with reversed tensor product is linear over the same scalars. -/
@[implicit_reducible]
def mopLinear {k : Type w} [Semiring k] [Preadditive C] [Linear k C] :
    letI : Preadditive Cᴹᵒᵖ := mopPreadditive
    Linear k Cᴹᵒᵖ :=
  letI : Preadditive Cᴹᵒᵖ := mopPreadditive
  { homModule := fun X Y =>
      AddEquiv.module k (β := unmop X ⟶ unmop Y)
        { toFun := fun f => f.unmop, invFun := fun f => f.mop, left_inv := fun _ => rfl
          right_inv := fun _ => rfl, map_add' := fun _ _ => rfl }
    smul_comp := fun _ _ _ r f g => hom_ext (Linear.smul_comp _ _ _ r f.unmop g.unmop)
    comp_smul := fun _ _ _ f r g => hom_ext (Linear.comp_smul _ _ _ f.unmop r g.unmop) }

/-- The category with reversed tensor product of an abelian category is abelian. -/
@[implicit_reducible]
noncomputable def mopAbelian [Abelian C] : Abelian Cᴹᵒᵖ :=
  let : Preadditive Cᴹᵒᵖ := mopPreadditive
  let : (unmopFunctor C).PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  have : (unmopFunctor C).IsEquivalence :=
    { faithful := ⟨fun h => hom_ext h⟩
      full := ⟨fun f => ⟨f.mop, rfl⟩⟩
      essSurj := ⟨fun X => ⟨mop X, ⟨Iso.refl X⟩⟩⟩ }
  have : HasFiniteProducts Cᴹᵒᵖ :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence (unmopFunctor C)⟩
  abelianOfEquivalence (unmopFunctor C)

attribute [local instance] mopPreadditive mopLinear

/-- The monoidal opposite of a monoidally preadditive category is monoidally preadditive. -/
theorem monoidalPreadditive_mop {D : Type u} [Category.{v} D] [MonoidalCategory D] [Preadditive D]
    [MonoidalPreadditive D] : MonoidalPreadditive Dᴹᵒᵖ where
  whiskerLeft_zero := hom_ext MonoidalPreadditive.zero_whiskerRight
  zero_whiskerRight := hom_ext MonoidalPreadditive.whiskerLeft_zero
  whiskerLeft_add _ _ := hom_ext (MonoidalPreadditive.add_whiskerRight _ _)
  add_whiskerRight _ _ := hom_ext (MonoidalPreadditive.whiskerLeft_add _ _)

/-- The monoidal opposite of a monoidally linear category is monoidally linear. -/
theorem monoidalLinear_mop {k : Type w} [Field k] {D : Type u} [Category.{v} D] [MonoidalCategory D]
    [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D] :
    haveI := monoidalPreadditive_mop (D := D)
    MonoidalLinear k Dᴹᵒᵖ :=
  haveI := monoidalPreadditive_mop (D := D)
  { whiskerLeft_smul := fun _ _ _ r _ ↦ hom_ext (MonoidalLinear.smul_whiskerRight r _ _)
    smul_whiskerRight := fun r _ _ _ _ ↦ hom_ext (MonoidalLinear.whiskerLeft_smul _ r _) }

end Canon
