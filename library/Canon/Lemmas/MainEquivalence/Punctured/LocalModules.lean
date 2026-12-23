import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.OperatorExtension
import Mathlib.RingTheory.LocalProperties.Submodule

/-!
# Modules over the operators on the members of an open cover

Inverse images of modules over the differential operators are extensions of scalars over functions.
So they detect zero modules on the members of a cover, and functions that are invertible on a module
are so on its inverse images.

## Main results

* `SatakeTheory.MainEquivalence.isZero_inverseImage_iff`: functions.
* `SatakeTheory.MainEquivalence.isZero_of_inverseImage`: covers.
* `SatakeTheory.MainEquivalence.bijective_smul_inverseImage`: invertible functions.
-/

universe u

noncomputable section

open CategoryTheory Limits DerivedGeometry DerivedGeometry.SmoothCrystals
open SatakeTheory.CoarseFunctor.Spencer
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

attribute [local instance] functionsModule

variable {k A B : Type u} [CommRing k] [CommRing A] [Algebra k A]
  [∀ n, Module.Finite A (PrincipalParts k A n)] [∀ n, Module.Projective A (PrincipalParts k A n)]
  [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
  {M : ModuleCat.{u} (differentialOperators k A)}

/-- An inverse image is zero if the extension of scalars over functions is. -/
theorem isZero_inverseImage_iff :
    IsZero ((inverseImage k A B).obj M) ↔ Subsingleton (B ⊗[A] M) :=
  ModuleCat.isZero_iff_subsingleton.trans (inverseImageFunctions M).toEquiv.subsingleton_congr

/-- **Covers**: a module that vanishes on the members of a cover is zero. -/
theorem isZero_of_inverseImage {ι : Type*} {f : ι → A} (hf : Ideal.span (Set.range f) = ⊤)
    (h : ∀ i, IsZero ((inverseImage k A (Localization.Away (f i))).obj M)) : IsZero M := by
  refine ModuleCat.isZero_iff_subsingleton.2 (subsingleton_of_forall_eq 0 fun x => ?_)
  have (r : A) : IsLocalizedModule (Submonoid.powers r)
      (TensorProduct.mk A (Localization.Away r) M 1) :=
    (isLocalizedModule_iff_isBaseChange (Submonoid.powers r) (Localization.Away r) _).2
      (TensorProduct.isBaseChange A M _)
  refine Module.eq_zero_of_isLocalized_span (Set.range f) hf _
    (fun r => TensorProduct.mk A (Localization.Away (r : A)) M 1) x ?_
  rintro ⟨_, i, rfl⟩
  have := isZero_inverseImage_iff.1 (h i)
  exact Subsingleton.elim _ _

/-- A function that is invertible on a module is so on inverse images. -/
theorem bijective_smul_inverseImage {a : A} (h : Function.Bijective fun x : M => a • x) :
    Function.Bijective fun x : (inverseImage k A B).obj M => algebraMap A B a • x := by
  let e : M ≃ₗ[A] M := LinearEquiv.ofBijective (LinearMap.lsmul A M a) h
  refine ((inverseImageFunctions M).bijective.of_comp_iff' _).1 ?_
  refine (congrArg Function.Bijective (funext fun x => ?_)).mp
    ((e.lTensor B).bijective.comp (inverseImageFunctions M).bijective)
  change e.lTensor B (inverseImageFunctions M x) = inverseImageFunctions M (algebraMap A B a • x)
  rw [map_smul, algebraMap_smul]
  induction inverseImageFunctions M x using TensorProduct.induction_on with
  | zero => rw [map_zero, smul_zero]
  | tmul b m => exact TensorProduct.tmul_smul a b m
  | add x y hx hy => rw [map_add, hx, hy, smul_add]

end SatakeTheory.MainEquivalence

end
