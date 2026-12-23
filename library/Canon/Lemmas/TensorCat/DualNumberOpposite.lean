/-
The opposite of the modules over the dual numbers, acting on itself.
-/
import Canon.Lemmas.TensorCat.DualNumberModules
import Canon.Lemmas.TensorCat.Finite.Opposite
import Mathlib.CategoryTheory.Monoidal.Opposite

/-!
# The opposite of the modules over the dual numbers

The regular action of the opposite of the category of finitely generated modules over the dual
numbers is left exact but not right exact in the acting object, the mirror of the tensor product
of these modules.

* `TensorCat.isLocallyFinite_op`: the opposite of a locally finite category is locally finite.
* `TensorCat.preservesFiniteLimits_actionRight_op_dualNumber`: the action is left exact.
* `TensorCat.not_epi_epsIncl_op_whiskerRight`: it is not right exact.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction Opposite

namespace TensorCat

attribute [local instance] opLinear

universe w v u

/-- The opposite of a locally finite category is locally finite. -/
theorem isLocallyFinite_op (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [IsLocallyFinite k C] : IsLocallyFinite k Cᵒᵖ := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  exact
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom := fun X Y =>
        have := IsLocallyFinite.finite_hom (k := k) (unop Y) (unop X)
        Module.Finite.equiv (Equiv.linearEquiv k (opEquiv X Y)).symm
      hasFiniteLength := fun X => (IsLocallyFinite.hasFiniteLength (k := k) (unop X)).op }

variable (k : Type u) [Field k]

/-- The opposite of the modules over the dual numbers acts on itself left exactly in the acting
object. -/
theorem preservesFiniteLimits_actionRight_op_dualNumber
    (m : (FGModuleCat.{u} (DualNumber k))ᵒᵖ) :
    PreservesFiniteLimits (actionRight (FGModuleCat.{u} (DualNumber k))ᵒᵖ m
      (D := (FGModuleCat.{u} (DualNumber k))ᵒᵖ)) := by
  have := isNoetherianRing_dualNumber k
  have := preservesFiniteColimits_tensorRight_fgModuleCat m.unop
  have : PreservesFiniteLimits (tensorRight m.unop).op := preservesFiniteLimits_op _
  exact preservesFiniteLimits_of_natIso
    (NatIso.ofComponents (fun c => Iso.refl _) :
      (tensorRight m.unop).op ≅ actionRight (FGModuleCat.{u} (DualNumber k))ᵒᵖ m)

/-- The opposite of the inclusion `(ε) ⟶ k[ε]` acting on `(ε)` is no epimorphism. -/
theorem not_epi_epsIncl_op_whiskerRight : ¬ Epi ((epsIncl k).op ▷ op (epsObj k)) := fun h =>
  not_mono_epsIncl_whiskerRight k (@unop_mono_of_epi _ _ _ _ _ h)

end TensorCat
