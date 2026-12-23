import Canon.Lemmas.MainEquivalence.Kernels.PairsAlong
import Canon.Lemmas.MainEquivalence.MovingDivisors.BaseChangedPairs
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ExtendedBundles
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ExtendedPairs
import Canon.Lemmas.MainEquivalence.Quotients.PairsOverAffine

/-!
# Pairs of bundles over an extension of the parameters are a base change

Let `S ⟶ R` be a map of algebras and `U'` the inverse image over `R` of a family `U` over `S`.  The
pairs of bundles over `R`-algebras that agree on `U'` are the pairs over `S`-algebras that agree on
`U`, with a point of `R` over that of `S`.

## Main results

* `SatakeTheory.MainEquivalence.isPointEquivalence_extendPairs`
* `SatakeTheory.MainEquivalence.exists_pairs_of_extension`: the inverse.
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

section Affine

variable {k : Type u} [CommRing k] {S : CommAlgCat.{u} k} {V X Y : ClassicalPrestack k}

/-- Two transformations of maps to an affine scheme are equal. -/
theorem transformation_eq_of_affineBase
    {F G : V.toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory} (α β : F ⟶ G) : α = β :=
  BasedNatTrans.ext _ _ (NatTrans.ext (funext fun a =>
    hom_ext_affineBase (α.isHomLift' a) (β.isHomLift' a)))

variable {A : V.toBasedCategory ⥤ᵇ X.toBasedCategory}
  {B B' : V.toBasedCategory ⥤ᵇ Y.toBasedCategory}
  {p p' : X.toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
  {q : Y.toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}

/-- 2-fibre products over an affine scheme do not depend on the transformation. -/
theorem isPointEquivalence_pairLift_of_eq {θ : A.comp p ⟶ B.comp q}
    (h : IsPointEquivalence (pairLift A B θ)) (hp : p = p') (hB : B = B')
    (θ' : A.comp p' ⟶ B'.comp q) : IsPointEquivalence (pairLift A B' θ') := by
  subst hp hB
  rwa [transformation_eq_of_affineBase θ' θ]

end Affine

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {H : Type u} [CommRing H]
  [HopfAlgebra k H] (L : StackLine (bunStack X (hopfGroup k H))) {S R : CommAlgCat.{u} k}
  (f : S ⟶ R)

/-- A root over an `R`-algebra, with the point of `S`. -/
theorem rootsForgetBase_comp_overPairs : (rootsForgetBase L f).comp (overPairs L S) =
    (overPairs L R).comp (prodSecondMap _ (ofFunctorMap (coyoneda.map f.op))) :=
  (DerivedFoundations.existsUnique_prodLift _ _).unique ⟨rfl, rfl⟩ ⟨rfl, rfl⟩

/-- **Bundles with a root over `R`-algebras** are a base change. -/
theorem isPointEquivalence_rootsForgetBase : IsPointEquivalence (pairLift
    (p := (squareRootGerbeProj (lineOver L S)).comp (fiberProductSnd _ _))
    (q := ofFunctorMap (coyoneda.map f.op)) (rootsForgetBase L f)
      ((squareRootGerbeProj (lineOver L R)).comp (fiberProductSnd _ _)) (𝟙 _)) := by
  have h : IsPointEquivalence (pairLift (p := fiberProductSnd (squareRootGerbe L).toFinal _)
      (q := ofFunctorMap (coyoneda.map f.op))
      ((overPairs L R).comp (prodSecondMap _ (ofFunctorMap (coyoneda.map f.op))))
      ((squareRootGerbeProj (lineOver L R)).comp (fiberProductSnd _ _)) (𝟙 _)) :=
    (isPointEquivalence_overPairs L R).comp (isPointEquivalence_prodMapSnd _)
  exact isPointEquivalence_pairLift_of_eq (((isPointEquivalence_overPairs L S).fiberProductMapFst
    (fiberProductSnd _ _) (ofFunctorMap (coyoneda.map f.op))).of_comp_hom h
      (CoarseFunctor.invTransformation (CoarseFunctor.pairLiftMapFst
        (eqToHom (rootsForgetBase_comp_overPairs L f).symm) _))) rfl rfl _

variable {f} {U U' : Over (Spec (CommRingCat.of k))} {p : U ⟶ (algSpec (.of k)).obj (op S)}
  {p' : U' ⟶ (algSpec (.of k)).obj (op R)} {q : U' ⟶ U}
  (hq : IsPullback q p' p ((algSpec (.of k)).map f.op)) (v : U ⟶ X)

variable (p) in
/-- The point of the base under the restriction of a bundle with a root. -/
theorem restrictRoots_comp_partialBase : (restrictRoots L p v).comp partialBase =
    (squareRootGerbeProj (lineOver L S)).comp (fiberProductSnd _ _) :=
  eq_of_hom_affineBase (BasedCategory.whiskerLeft _ restrictBundlesBase)

/-- Bundles with a root over `R`-algebras, over bundles on the inverse image of a family. -/
theorem isPointEquivalence_pairLift_restrictRoots : IsPointEquivalence (pairLift
    (p := restrictRoots L p v) (q := extendBase hq (hopfGroup k H)) (rootsForgetBase L f)
      (restrictRoots L p' (q ≫ v)) (inv (extendRoots L hq v))) :=
  (isPointEquivalence_extendBase hq (hopfGroup k H)).of_paste
    (isPointEquivalence_pairLift_of_eq (isPointEquivalence_rootsForgetBase L f)
      (restrictRoots_comp_partialBase L p v).symm (restrictRoots_comp_partialBase L p' (q ≫ v)).symm
        (BasedCategory.whiskerRight (inv (extendRoots L hq v)) partialBase))
    fun _ => Category.comp_id _

/-- **Pairs of bundles over an extension of the parameters** are pairs with a point of the
extension. -/
theorem isPointEquivalence_extendPairs : IsPointEquivalence (pairLift
    (p := ofFunctorMap (coyoneda.map f.op)) (q := pairsToBase L) (pairsToBase L)
      (extendPairs L hq v) (𝟙 _)) := by
  have h := isPointEquivalence_pairLift_pairs (IsIso.hom_inv_id (extendRoots L hq v))
    (IsIso.inv_hom_id _) (isPointEquivalence_pairLift_restrictRoots L hq v)
      (isPointEquivalence_extendBase hq (hopfGroup k H))
  have h' : IsPointEquivalence (pairLift (p := pairsToBase L)
      (q := ofFunctorMap (coyoneda.map f.op)) (extendPairs L hq v) (pairsToBase L) (𝟙 _)) :=
    isPointEquivalence_pairLift_of_eq h
      (congrArg (fiberProductFst _ _).comp (restrictRoots_comp_partialBase L p v))
      (congrArg (fiberProductFst _ _).comp (restrictRoots_comp_partialBase L p' (q ≫ v))) _
  exact isPointEquivalence_pairLift_of_eq (isPointEquivalence_pairLift_swap h') rfl rfl _

/-- **A pair and a point of the extension** over one point of the base, as a pair over the
extension. -/
theorem exists_pairs_of_extension : ∃ E : (fiberProduct (ofFunctorMap (coyoneda.map f.op))
    (pairsToBase L (p := p) (v := v))).toBasedCategory ⥤ᵇ
      (rootedPairsOff L p' (q ≫ v)).toBasedCategory,
    IsPointEquivalence E ∧ E.comp (pairsToBase L) = fiberProductFst _ _ ∧
      Nonempty (E.comp (extendPairs L hq v) ⟶ fiberProductSnd _ _) := by
  obtain ⟨E, hE, ⟨α⟩, hE'⟩ :=
    exists_inverse_of_pairLift (isPointEquivalence_extendPairs L hq v)
  exact ⟨E, hE, eq_of_hom_affineBase α, hE'⟩

end SatakeTheory.MainEquivalence

end
