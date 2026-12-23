import Canon.Lemmas.StatementNotions.WebsterWilliamson.ClosedAdjunction
import Canon.StatementNotions.WebsterWilliamson.Adic.Extension
import Mathlib.CategoryTheory.Adjunction.Triple

/-!
# The inverse image of complexes on an open substack

The inverse image of a complex for the inclusion of an open substack consists of the restrictions of
its members. It is left adjoint to the derived direct image and right adjoint to the extension by
zero. The inverse images of both extensions of a complex are the complex, so the two extensions are
full and faithful.

## Main definitions

* `Supplements.WebsterWilliamson.inverseImageIso F E U`: the inverse image of complexes is the
  restriction of their members.
* `Supplements.WebsterWilliamson.directImageAdjunction F E U`,
  `Supplements.WebsterWilliamson.extensionByZeroAdjunction F E U`: the two adjunctions.

## Main results

* `Supplements.WebsterWilliamson.isIso_counit_directImageAdjunction`,
  `Supplements.WebsterWilliamson.isIso_unit_extensionByZeroAdjunction`: the inverse images of both
  extensions of a complex are the complex.
-/

open CategoryTheory WebsterWilliamson Adic

noncomputable section

namespace Supplements.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) (U : QuotientStack.OpenPart S)

/-- The inverse image of a complex consists of the restrictions of its members. -/
def inverseImageIso : Adic.inverseImage F E U ≅ (restriction F E U).mapDerivedPlus :=
  rightDerivedExactIso _

/-- The inverse image is left adjoint to the derived direct image. -/
def directImageAdjunction : Adic.inverseImage F E U ⊣ directImage F E U :=
  (Adjunction.ofIsLeftAdjoint (restriction F E U)).derivedPlus.ofNatIsoLeft
    (inverseImageIso F E U).symm

/-- The extension by zero is left adjoint to the inverse image. -/
def extensionByZeroAdjunction : extensionByZero F E U ⊣ Adic.inverseImage F E U :=
  (Adjunction.ofIsRightAdjoint (restriction F E U)).derivedPlus

/-- The inverse image of the extension by zero of a complex is the complex. -/
theorem isIso_unit_extensionByZeroAdjunction : IsIso (extensionByZeroAdjunction F E U).unit := by
  let L := restriction F E U
  have : IsIso (Adjunction.ofIsRightAdjoint L).unit :=
    (Adjunction.Triple.mk (.ofIsRightAdjoint L)
      (.ofIsLeftAdjoint L)).isIso_unit_iff_isIso_counit.2 inferInstance
  exact (extensionByZeroAdjunction F E U).isIso_unit_of_iso
    (Functor.isoWhiskerLeft _ (inverseImageIso F E U) ≪≫
      (L.leftAdjoint.mapDerivedPlusComp L).symm ≪≫
        NatIso.mapDerivedPlus (asIso (Adjunction.ofIsRightAdjoint L).unit).symm ≪≫
          Functor.mapDerivedPlusId _)

/-- The inverse image of the derived direct image of a complex is the complex. -/
theorem isIso_counit_directImageAdjunction : IsIso (directImageAdjunction F E U).counit :=
  (Adjunction.Triple.mk (extensionByZeroAdjunction F E U)
    (directImageAdjunction F E U)).isIso_unit_iff_isIso_counit.1
      (isIso_unit_extensionByZeroAdjunction F E U)

/-- The derived direct image is full and faithful. -/
def fullyFaithfulDirectImage : (directImage F E U).FullyFaithful :=
  have := isIso_counit_directImageAdjunction F E U
  (directImageAdjunction F E U).fullyFaithfulROfIsIsoCounit

/-- The extension by zero is full and faithful. -/
def fullyFaithfulExtensionByZero : (extensionByZero F E U).FullyFaithful :=
  have := isIso_unit_extensionByZeroAdjunction F E U
  (extensionByZeroAdjunction F E U).fullyFaithfulLOfIsIsoUnit

end Supplements.WebsterWilliamson
