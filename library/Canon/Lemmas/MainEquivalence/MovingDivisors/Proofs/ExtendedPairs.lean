import Canon.Lemmas.MainEquivalence.MovingDivisors.BaseExtension
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.LabelledPairs

/-!
# Pairs of bundles over an extension of the parameters

Two bundles over an `R`-algebra that agree on the inverse image over `R` of a family over `S` agree
on the family.

## Main definitions

* `SatakeTheory.MainEquivalence.extendPairs`: pairs of bundles with roots that agree on the inverse
  image of a family, as pairs that agree on the family.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement MainEquivalence LanglandsSpectral
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack
open SatakeTheory.HeckeKernel LanglandsTheory.Hecke LanglandsTheory.BunPicard

namespace SatakeTheory.MainEquivalence

section Base

variable {k : Type u} [CommRing k]

/-- Transformations of morphisms of prestacks in groupoids are isomorphisms. -/
instance isIso_transformation {V T : ClassicalPrestack k}
    {F G : V.toBasedCategory ⥤ᵇ T.toBasedCategory} (α : F ⟶ G) : IsIso α :=
  have (a : V.obj) : IsIso (α.toNatTrans.app a) :=
    have := α.isHomLift' a
    isIso_of_isHomLift_id T (α.app a) (R := V.p.obj a)
  have : IsIso α.toNatTrans := NatIso.isIso_of_isIso_app _
  BasedNatIso.isIso_of_toNatTrans_isIso _

/-- Points over an `R`-algebra as points over an `S`-algebra. -/
abbrev forgetBase (T : ClassicalPrestack k) {S R : CommAlgCat.{u} k} (f : S ⟶ R) :
    (T.prod (affineBase R)).toBasedCategory ⥤ᵇ (T.prod (affineBase S)).toBasedCategory :=
  fiberProductMap _ (affineBase S).toFinal (ofFunctorMap (coyoneda.map f.op))

end Base

section Restriction

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
  {S R : CommAlgCat.{u} k} {f : S ⟶ R} {U U' : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {p' : U' ⟶ (algSpec (.of k)).obj (op R)} {q : U' ⟶ U}
  (hq : IsPullback q p' p ((algSpec (.of k)).map f.op)) (v : U ⟶ X)
  (G : Over (Spec (CommRingCat.of k))) [GrpObj G]

/-- The restrictions of bundles to a family and to its inverse image agree. -/
def extendRestrictions : (restrictBundles p' G (q ≫ v)).comp (extendBase hq G) ⟶
    (forgetBase (bunStack X G) f).comp (restrictBundles p G v) where
  app P := PartialBundle.extendRestriction hq v P.fst (Category.assoc _ _ _).symm
  naturality _ _ m := PartialBundle.extendRestriction_naturality hq v _ m.fst _ _ _
  isHomLift' P := IsHomLift.map (PartialBundle.toAlgebra p G)
    (PartialBundle.extendRestriction hq v P.fst (Category.assoc _ _ _).symm)

end Restriction

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] (L : StackLine (bunStack X (hopfGroup k H)))
  {S R : CommAlgCat.{u} k} {f : S ⟶ R} {U U' : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {p' : U' ⟶ (algSpec (.of k)).obj (op R)} {q : U' ⟶ U}
  (hq : IsPullback q p' p ((algSpec (.of k)).map f.op)) (v : U ⟶ X)

variable (f) in
/-- Bundles with a root over `R`-algebras as such bundles over `S`-algebras. -/
abbrev rootsForgetBase : (squareRootGerbe (lineOver L R)).toBasedCategory ⥤ᵇ
    (squareRootGerbe (lineOver L S)).toBasedCategory :=
  squareRootGerbeMap (forgetBase _ f) (StackLine.Iso.refl _)

/-- The restrictions of bundles with a root. -/
def extendRoots : (restrictRoots L p' (q ≫ v)).comp (extendBase hq _) ⟶
    (rootsForgetBase L f).comp (restrictRoots L p v) :=
  BasedCategory.whiskerLeft (squareRootGerbeProj _) (extendRestrictions hq v _)

/-- **Pairs of bundles that agree on the inverse image of a family** are pairs that agree on the
family. -/
def extendPairs :
    (rootedPairsOff L p' (q ≫ v)).toBasedCategory ⥤ᵇ (rootedPairsOff L p v).toBasedCategory :=
  pairLift ((fiberProductFst _ _).comp (rootsForgetBase L f))
    ((fiberProductSnd _ _).comp (rootsForgetBase L f))
    (BasedCategory.whiskerLeft (fiberProductFst _ _) (inv (extendRoots L hq v)) ≫
      BasedCategory.whiskerRight (pairTransformation _ _) (extendBase hq _) ≫
        BasedCategory.whiskerLeft (fiberProductSnd _ _) (extendRoots L hq v))

end SatakeTheory.MainEquivalence

end
