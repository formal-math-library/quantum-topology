import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.FrobeniusForm
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.RepresentationTheory.Rep.Iso

/-!
# Representations of the Weil group with extended coefficients

The extension of scalars for representations of the infinite cyclic group, with the generator
multiplied by a unit, is an exact functor.

## Main definitions

* `StatementNotions.WebsterWilliamson.repExtension`
-/

universe v

open CategoryTheory Limits ModuleCat

noncomputable section

namespace StatementNotions.WebsterWilliamson

variable (A : Type) {O : Type} [CommRing A] [CommRing O] [Algebra A O] (u : Oˣ)

/-- The extension of scalars for representations of the Weil group, with the generator multiplied by
a unit. -/
def repExtension : Rep.{v} A (Multiplicative ℤ) ⥤ Rep.{v} O (Multiplicative ℤ) where
  obj V := .of (X := (coextendScalars.{0, 0, v} (algebraMap A O)).obj (.of A V))
    { toFun n := (u ^ n.toAdd : Oˣ).1 •
        ((coextendScalars.{0, 0, v} (algebraMap A O)).map (ModuleCat.ofHom (V.ρ n))).hom
      map_one' := by
        rw [toAdd_one, zpow_zero, Units.val_one, one_smul, V.ρ.map_one]
        rfl
      map_mul' m n := by
        rw [toAdd_mul, V.ρ.map_mul, zpow_add, Units.val_mul, mul_smul]
        exact LinearMap.ext fun x ↦ congrArg ((u ^ m.toAdd : Oˣ).1 • ·)
          (map_smul ((coextendScalars.{0, 0, v} (algebraMap A O)).map
            (ModuleCat.ofHom (V.ρ m))).hom (u ^ n.toAdd : Oˣ).1
              ((coextendScalars.{0, 0, v} (algebraMap A O)).map (ModuleCat.ofHom (V.ρ n)) x)).symm }
  map f := Rep.ofHom ⟨((coextendScalars.{0, 0, v} (algebraMap A O)).map
    (ModuleCat.ofHom f.hom.toLinearMap)).hom, fun n ↦ LinearMap.ext fun x ↦
      (map_smul ((coextendScalars.{0, 0, v} (algebraMap A O)).map
        (ModuleCat.ofHom f.hom.toLinearMap)).hom (u ^ n.toAdd : Oˣ).1 _).trans (congrArg _
          (CoextendScalars.ext (LinearMap.ext fun _ ↦ Rep.hom_comm_apply f n _)))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (repExtension.{v} A u).Additive where
  map_add := rfl

/-- The module of an extension of scalars. -/
def repExtensionForgetIso :
    repExtension.{v} A u ⋙ forget₂ (Rep.{v} O (Multiplicative ℤ)) (ModuleCat.{v} O) ≅
      forget₂ (Rep.{v} A (Multiplicative ℤ)) (ModuleCat.{v} A) ⋙
        coextendScalars.{0, 0, v} (algebraMap A O) :=
  Iso.refl _

instance : PreservesFiniteLimits (repExtension.{v} A u) := by
  have := (restrictCoextendScalarsAdj.{v, 0, 0} (algebraMap A O)).rightAdjoint_preservesLimits
  have : PreservesFiniteLimits (forget₂ (Rep.{v} A (Multiplicative ℤ)) (ModuleCat.{v} A) ⋙
    coextendScalars.{0, 0, v} (algebraMap A O)) := comp_preservesFiniteLimits _ _
  have := preservesFiniteLimits_of_natIso (repExtensionForgetIso A u).symm
  exact preservesFiniteLimits_of_reflects_of_preserves _
    (forget₂ (Rep.{v} O (Multiplicative ℤ)) (ModuleCat.{v} O))

instance [Module.Finite A O] [Module.Projective A O] [HasFrobeniusForm A O] :
    PreservesFiniteColimits (repExtension.{v} A u) := by
  have := (coextendRestrictScalarsAdj.{v} A O).leftAdjoint_preservesColimits
  have : PreservesFiniteColimits (forget₂ (Rep.{v} A (Multiplicative ℤ)) (ModuleCat.{v} A) ⋙
    coextendScalars.{0, 0, v} (algebraMap A O)) := comp_preservesFiniteColimits _ _
  have := preservesFiniteColimits_of_natIso (repExtensionForgetIso A u).symm
  exact preservesFiniteColimits_of_reflects_of_preserves _
    (forget₂ (Rep.{v} O (Multiplicative ℤ)) (ModuleCat.{v} O))

theorem enoughInjectives_rep : EnoughInjectives (Rep.{v} A (Multiplicative ℤ)) :=
  .of_equivalence (Rep.equivalenceModuleMonoidAlgebra (k := A) (G := Multiplicative ℤ)).functor

end StatementNotions.WebsterWilliamson
