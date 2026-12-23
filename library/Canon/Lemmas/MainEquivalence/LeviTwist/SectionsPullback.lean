import Canon.Lemmas.MainEquivalence.LeviTwist.Induction
import Canon.Lemmas.MainEquivalence.LeviTwist.SectionsLine

/-!
# Lines of sections along a change of the structure group

For a homomorphism of affine groups the induced bundles form a map of stacks of bundles.  The line
of sections of a line bundle on the stack of bundles pulls back to that of the inverse image of the
line bundle.

## Main definitions

* `MainEquivalence.LeviTwist.sectionsPullbackIso`.

## Main results

* `MainEquivalence.LeviTwist.inducedPullback_class`: the class of an inverse image.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsTheory.BunPicard

namespace MainEquivalence.LeviTwist

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver
  HopfAlgebra.BorelTorus.isMonHom_algHomEquivSpec

variable {k : Type u} [Field k] {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] [Algebra.FiniteType k H] (π : H →ₐc[k] H')
  {C : Over (Spec (CommRingCat.of k))} {M : StackModule
    (Bun.toBase (C := C) (G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))}
  (hM : M.IsLineBundle)

/-- The inverse image of a line bundle along the change of the structure group. -/
theorem inducedPullback_class : inducedPullback π C hM.class =
    (hM.pullbackAlong (π' := Bun.toBase) (inducedFamily π C) rfl).class :=
  (hM.class_pullbackAlong (π' := Bun.toBase) (inducedFamily π C) rfl).symm

/-- The line of sections of an inverse image is the inverse image of the line of sections. -/
def sectionsPullbackIso :
    StackLine.Iso ((sectionsLine hM).pullback (bunStackMap C (algHomEquivSpec (π : H →ₐ[k] H'))))
      (sectionsLine (hM.pullbackAlong (π' := Bun.toBase) (inducedFamily π C) rfl)) where
  app a :=
    { toFun := fun x => x
      invFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => transportModule_smul_self ((sectionsLine hM).module
        ((bunStackMap C (algHomEquivSpec (π : H →ₐ[k] H'))).obj a)) r x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  naturality _ _ := rfl

end MainEquivalence.LeviTwist
