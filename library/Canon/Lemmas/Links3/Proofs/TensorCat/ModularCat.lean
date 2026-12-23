import Canon.Bridge.Proofs.TensorCat.RibbonFusion
import Canon.CategoryTheory.Linear.TwistEigenvalue
import Canon.Lemmas.TensorCat.Equivalence.Modular
import Canon.Lemmas.TensorCat.UnitFactor.SimpleUnit
import Canon.Other.Proofs.Category.Modular.Bundled
import Canon.TensorCat.ModularCat
import Canon.TensorCat.RibbonEquivalence

/-!
# Twist eigenvalues, and modular categories as data, in two definitions

A ribbon category is given either by the class `Canon.RibbonCategory`, which holds the twist, or by
an automorphism `θ` of the identity functor with `TensorCat.IsRibbon θ`.  The modular categories
over a field form a type in each of the two ways: `Canon.ModularCat` and `TensorCat.ModularCat`.
The second allows a unit object that is not simple.

## Main results

* `twistScalar_eq`, `simpleTwistEigenvalue_eq`: the scalar of the twist on a simple object is the
  same.
* `ribbonTensorEquivalent_iff`: the equivalence of linear ribbon categories is the same.
* `toModularCat`, `exists_toModularCat_eq_iff`: the modular categories `Canon.ModularCat` are the
  modular categories `TensorCat.ModularCat` whose unit object is simple.
* `equivalent_iff`: they are equivalent in one sense exactly when they are in the other.
-/

universe w v v₁ v₂ u u₁ u₂

open CategoryTheory MonoidalCategory

namespace Published3.Links.ModularCat

section Twist

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- The scalar `Canon.twistScalar` of an object with scalar endomorphisms in a ribbon category is
the twist eigenvalue of that object for the twist of the category. -/
theorem twistScalar_eq [Canon.RibbonCategory C] (X : C) [h : Canon.HasScalarEnd_o k X] :
    Canon.twistScalar k X = simpleTwistEigenvalue k
      ⟨TensorCat.otherTwist C, TensorCat.isRibbon_otherTwist C⟩ X h.bijective_smul_id :=
  rfl

/-- The twist eigenvalue of a simple object for a ribbon structure `θ` is its scalar
`Canon.twistScalar` in the ribbon category with twist `θ`. -/
theorem simpleTwistEigenvalue_eq (θ : {θ : 𝟭 C ≅ 𝟭 C // TensorCat.IsRibbon θ}) (X : C)
    (hX : Function.Bijective fun c : k => c • 𝟙 X) :
    simpleTwistEigenvalue k θ X hX =
      letI := TensorCat.toOtherRibbonCategory θ.1 θ.2
      haveI : Canon.HasScalarEnd_o k X := ⟨hX⟩
      Canon.twistScalar k X :=
  rfl

end Twist

section Equivalence

/-- Two linear ribbon categories are equivalent in the sense of `Canon.RibbonTensorEquivalent`
exactly when they are ribbon equivalent, with their twists, in the sense of
`TensorCat.IsRibbonEquivalent`. -/
theorem ribbonTensorEquivalent_iff (k : Type w) [Field k]
    (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] [Canon.RibbonCategory C]
    (D : Type u₂) [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory D] [RightRigidCategory D] [Canon.RibbonCategory D] :
    Canon.RibbonTensorEquivalent k C D ↔
      TensorCat.IsRibbonEquivalent k (TensorCat.otherTwist C) (TensorCat.otherTwist D) := by
  constructor
  · rintro ⟨F, hF, hR, hA, hL, hE⟩
    exact ⟨TensorCat.isRibbon_otherTwist C, TensorCat.isRibbon_otherTwist D, F,
      { braided := hR.map_braiding }, TensorCat.IsTensorFunctor.of_isEquivalence F, hE,
      hR.map_twist⟩
  · rintro ⟨-, -, F, hF, hT, hE, hθ⟩
    exact ⟨F, hF.toMonoidal, ⟨hF.braided, hθ⟩, hT.1, hT.2.1, hE⟩

end Equivalence

section Modular

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]

/-- A modular category in the sense of `Canon.ModularCat` as one in the sense of
`TensorCat.ModularCat`, with the same objects, morphisms, tensor product, braiding, duals and
twist. -/
noncomputable def toModularCat (S : Canon.ModularCat.{w, v, u} k) :
    TensorCat.ModularCat.{w, v, u} k where
  carrier := S.carrier
  twist := TensorCat.otherTwist S.carrier
  isMultimodular := (TensorCat.isModular_of_otherModular k).isMultimodular k

/-- The modular categories `Canon.ModularCat` are those modular categories `TensorCat.ModularCat`
whose unit object is simple. -/
theorem exists_toModularCat_eq_iff (T : TensorCat.ModularCat.{w, v, u} k) :
    (∃ S : Canon.ModularCat.{w, v, u} k, toModularCat S = T) ↔ Simple (𝟙_ T.carrier) := by
  constructor
  · rintro ⟨S, rfl⟩
    have : TensorCat.IsFusion k S.carrier := TensorCat.IsFusion.of_otherFusionCategory k S.carrier
    exact TensorCat.IsFusion.simple_unit k S.carrier
  · intro h
    obtain ⟨C, θ, hθ⟩ := T
    have hm : TensorCat.IsModular k θ := (TensorCat.isMultimodular_iff_isModular k θ).1 hθ
    have hF : TensorCat.IsFusion k C := hm.1.1
    obtain ⟨a, rfl⟩ := hF.abelian
    let _ : RigidCategory C := BraidedCategory.rigidCategoryOfRightRigidCategory
    have := hF.monoidalPreadditiveB
    have := hF.monoidalLinear
    let _ := TensorCat.toOtherRibbonCategory θ hm.1.2
    have := TensorCat.IsFusion.toOtherFusionCategory k C
    exact ⟨{ carrier := C, isModular := hm.toOtherModular }, rfl⟩

/-- Two modular categories `Canon.ModularCat` are equivalent in the sense of
`Canon.ModularCat.Equivalent` exactly when they are ribbon equivalent in the sense of
`TensorCat.IsRibbonEquivalent`. -/
theorem equivalent_iff (S S' : Canon.ModularCat.{w, v, u} k) :
    S.Equivalent S' ↔
      TensorCat.IsRibbonEquivalent k (toModularCat S).twist (toModularCat S').twist :=
  ribbonTensorEquivalent_iff k S.carrier S'.carrier

end Modular

end Published3.Links.ModularCat
