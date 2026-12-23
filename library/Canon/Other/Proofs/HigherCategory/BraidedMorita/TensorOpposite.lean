import Canon.Other.Proofs.HigherCategory.BraidedMorita.TensorCategory
import Mathlib.CategoryTheory.Monoidal.Opposite
import Mathlib.CategoryTheory.Preadditive.Transfer
import Mathlib.CategoryTheory.Presentable.Adjunction

/-!
# The multiplication opposite of a tensor category

The monoidal opposite `Cᴹᵒᵖ` of a linear category is linear, with the linear structure of `C`,
and is monoidal linear if `C` is. A tensor category with the order of multiplication reversed is
therefore again a tensor category.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite

namespace Canon

universe w v u

section

variable (k : Type w) [CommRing k] (C : Type u) [Category.{v} C]

/-- The forgetful functor from a monoidal opposite is fully faithful. -/
def unmopFullyFaithful : (unmopFunctor C).FullyFaithful where
  preimage f := f.mop
  map_preimage _ := rfl
  preimage_map _ := rfl

variable [Preadditive C]

/-- The preadditive structure of `C` on its monoidal opposite, as a local instance. -/
@[instance_reducible] def monoidalOppositePreadditive : Preadditive Cᴹᵒᵖ :=
  Preadditive.ofFullyFaithful (unmopFullyFaithful C)

attribute [local instance] monoidalOppositePreadditive

/-- The linear structure of `C` on its monoidal opposite, as a local instance. -/
@[instance_reducible] def monoidalOppositeLinear [Linear k C] : Linear k Cᴹᵒᵖ where
  homModule X Y :=
    { smul := fun r f ↦ (r • f.unmop).mop
      one_smul := fun f ↦ Quiver.Hom.unmop_inj (one_smul k f.unmop)
      mul_smul := fun r s f ↦ Quiver.Hom.unmop_inj (mul_smul r s f.unmop)
      smul_zero := fun r ↦ Quiver.Hom.unmop_inj (smul_zero (A := X.unmop ⟶ Y.unmop) r)
      smul_add := fun r f g ↦ Quiver.Hom.unmop_inj (smul_add r f.unmop g.unmop)
      add_smul := fun r s f ↦ Quiver.Hom.unmop_inj (add_smul r s f.unmop)
      zero_smul := fun f ↦ Quiver.Hom.unmop_inj (zero_smul k f.unmop) }
  smul_comp _ _ _ r f g := Quiver.Hom.unmop_inj (Linear.smul_comp _ _ _ r f.unmop g.unmop)
  comp_smul _ _ _ f r g := Quiver.Hom.unmop_inj (Linear.comp_smul _ _ _ f.unmop r g.unmop)

attribute [local instance] monoidalOppositeLinear

variable [MonoidalCategory C] [MonoidalPreadditive C]

theorem monoidalOppositeMonoidalPreadditive : MonoidalPreadditive Cᴹᵒᵖ where
  whiskerLeft_zero {X _ _} :=
    Quiver.Hom.unmop_inj (MonoidalPreadditive.zero_whiskerRight (X := X.unmop))
  zero_whiskerRight {X _ _} :=
    Quiver.Hom.unmop_inj (MonoidalPreadditive.whiskerLeft_zero (X := X.unmop))
  whiskerLeft_add f g :=
    Quiver.Hom.unmop_inj (MonoidalPreadditive.add_whiskerRight f.unmop g.unmop)
  add_whiskerRight f g :=
    Quiver.Hom.unmop_inj (MonoidalPreadditive.whiskerLeft_add f.unmop g.unmop)

attribute [local instance] monoidalOppositeMonoidalPreadditive

theorem monoidalOppositeMonoidalLinear [Linear k C] [MonoidalLinear k C] :
    MonoidalLinear k Cᴹᵒᵖ where
  whiskerLeft_smul X {_ _} r f :=
    Quiver.Hom.unmop_inj (MonoidalLinear.smul_whiskerRight r f.unmop X.unmop)
  smul_whiskerRight r {_ _} f X :=
    Quiver.Hom.unmop_inj (MonoidalLinear.whiskerLeft_smul X.unmop r f.unmop)

end

attribute [local instance] monoidalOppositePreadditive monoidalOppositeLinear
  monoidalOppositeMonoidalPreadditive monoidalOppositeMonoidalLinear

namespace TensorCat

variable {k : Type w} [CommRing k]

/-- The multiplication opposite of a tensor category: the same linear category, with
`mop x ⊗ mop y = mop (y ⊗ x)` and the inverse associativity constraint.

-/
def mop (C : TensorCat.{w, v, u} k) : TensorCat.{w, v, u} k where
  carrier := C.carrierᴹᵒᵖ
  isLocallyPresentable :=
    have := C.isLocallyPresentable
    (mopEquiv C.carrier).isLocallyPresentable
  preservesColimits_tensorLeft X :=
    have := C.preservesColimits_tensorRight X.unmop
    have : PreservesColimitsOfSize.{v, v} (mopFunctor C.carrier) :=
      inferInstanceAs (PreservesColimitsOfSize.{v, v} (mopEquiv C.carrier).functor)
    have : PreservesColimitsOfSize.{v, v} (unmopFunctor C.carrier) :=
      inferInstanceAs (PreservesColimitsOfSize.{v, v} (mopEquiv C.carrier).inverse)
    preservesColimits_of_natIso (NatIso.ofComponents (fun _ ↦ Iso.refl _)
      (fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm) :
      unmopFunctor C.carrier ⋙ tensorRight X.unmop ⋙ mopFunctor C.carrier ≅ tensorLeft X)
  preservesColimits_tensorRight X :=
    have := C.preservesColimits_tensorLeft X.unmop
    have : PreservesColimitsOfSize.{v, v} (mopFunctor C.carrier) :=
      inferInstanceAs (PreservesColimitsOfSize.{v, v} (mopEquiv C.carrier).functor)
    have : PreservesColimitsOfSize.{v, v} (unmopFunctor C.carrier) :=
      inferInstanceAs (PreservesColimitsOfSize.{v, v} (mopEquiv C.carrier).inverse)
    preservesColimits_of_natIso (NatIso.ofComponents (fun _ ↦ Iso.refl _)
      (fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm) :
      unmopFunctor C.carrier ⋙ tensorLeft X.unmop ⋙ mopFunctor C.carrier ≅ tensorRight X)

end TensorCat

end Canon
