import Canon.Lemmas.ClassicalLanglands.BunUnipotent.BorelPoints
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunNormalised
import Canon.Lemmas.ClassicalLanglands.SquareRoot.InducedBun
import Canon.Lemmas.StatementNotions.InducedBundle.AffineGroup
import Canon.StatementNotions.InducedBundle

/-!
# Determinants along a change of the structure group

For a homomorphism of affine groups the induced bundles form a map of stacks of bundles, along
which the determinant class of a representation pulls back to that of its restriction.

## Main definitions

* `MainEquivalence.LeviTwist.inducedFamily`: the map of stacks.
* `MainEquivalence.LeviTwist.inducedPullback`: the pullback of classes of line bundles.

## Main results

* `MainEquivalence.LeviTwist.inducedPullback_repClass`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsTheory.BunPicard AlgebraicGeometry.DetCohomology

namespace MainEquivalence.LeviTwist

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver
  HopfAlgebra.BorelTorus.isMonHom_algHomEquivSpec

variable {k : Type u} [Field k] {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] (π : H →ₐc[k] H')

/-- A representation and its restriction agree through the homomorphism. -/
theorem lTensor_coact_restrict (V : FDComod.{u, u} k H) (v : V) :
    (AlgHom.id k H').toLinearMap.lTensor _ ((V.restrict π.toCoalgHom).coact v) =
      (LinearEquiv.refl k V).toLinearMap.rTensor _
        ((π : H →ₐ[k] H').toLinearMap.lTensor V (V.coact v)) := by
  rw [AlgHom.toLinearMap_id, LinearMap.lTensor_id, LinearEquiv.refl_toLinearMap,
    LinearMap.rTensor_id]
  rfl

variable [Algebra.FiniteType k H] (C : Over (Spec (CommRingCat.of k)))

/-- The map of stacks of bundles along a homomorphism of affine groups. -/
def inducedFamily :
    Bun C ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))) ⥤
      Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) :=
  StatementNotions.inducedBundle C (algHomEquivSpec (π : H →ₐ[k] H'))

variable {C} (V : FDComod.{u, u} k H) (L : C.left.Modules)
  (a : Bun C ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))))

/-- The map to the induced torsor, over the identity. -/
theorem toInducedAlong_proj_id :
    toInducedAlong (algHomEquivSpec (π : H →ₐ[k] H')) a.torsor ≫
        (inducedAlong (algHomEquivSpec (π : H →ₐ[k] H')) a.torsor).proj =
      a.torsor.proj ≫ 𝟙 _ :=
  (toInducedAlong_proj _ a.torsor).trans (Category.comp_id _).symm

/-- The map to the induced torsor is equivariant, in terms of actions of schemes. -/
theorem changeFactor_comp_toInducedAlong :
    changeFactor (a.torsor.proj.left ≫ (C ⊗ a.base).hom) (AlgHom.id k H') ≫ a.torsor.schemeAct ≫
        (toInducedAlong (algHomEquivSpec (π : H →ₐ[k] H')) a.torsor).left =
      inducedProductMap (C ⊗ a.base).hom (C ⊗ a.base).hom
        (inducedAlong (algHomEquivSpec (π : H →ₐ[k] H')) a.torsor).proj.left a.torsor.proj.left
        (𝟙 (C ⊗ a.base).left) (Category.id_comp _)
        (toInducedAlong (algHomEquivSpec (π : H →ₐ[k] H')) a.torsor).left
        (congrArg CommaMorphism.left (toInducedAlong_proj_id π a)) (π : H →ₐ[k] H') ≫
        (inducedAlong (algHomEquivSpec (π : H →ₐ[k] H')) a.torsor).schemeAct :=
  a.torsor.changeFactor_comp_schemeAct _ (𝟙 _) _ (toInducedAlong_proj_id π a) (AlgHom.id k _)
    (π : H →ₐ[k] H')
    (by
      rw [algHomEquivSpec_id, Category.comp_id, lift_fst_snd, Category.id_comp]
      exact act_toInducedAlong _ a.torsor)

/-- The twisted bundle of an induced family is that of the restricted representation. -/
def inducedBundleIso :
    Bun.twistedBundle V L ((inducedFamily π C).obj a) ≅
      Bun.twistedBundle (V.restrict π.toCoalgHom) L a :=
  Bun.inducedTwistedIso (a := a) _ _ _ (toInducedAlong_proj_id π a)
    (changeFactor_comp_toInducedAlong π a) (V := V) (V' := V.restrict π.toCoalgHom)
    (LinearEquiv.refl k V) (lTensor_coact_restrict π V) Function.injective_id L

variable {a} {b : Bun C ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k)))}

/-- It is natural in the family. -/
theorem inducedBundleIso_natural (f : a ⟶ b) :
    Scheme.Modules.IsPullbackSquare (totalMap C.hom f.base) (inducedBundleIso π V L b).hom
      (inducedBundleIso π V L a).hom (Bun.twistedBundleComparison V L ((inducedFamily π C).map f))
      (Bun.twistedBundleComparison (V.restrict π.toCoalgHom) L f) :=
  Bun.inducedTwistedIso_natural (C := C) (AlgHom.id k H') (π : H →ₐ[k] H')
    (a := a) (b := b) _ (toInducedAlong_proj_id π a) (changeFactor_comp_toInducedAlong π a) _
    (toInducedAlong_proj_id π b) (changeFactor_comp_toInducedAlong π b) (V := V)
    (V' := V.restrict π.toCoalgHom) (LinearEquiv.refl k V) (lTensor_coact_restrict π V)
    Function.injective_id L f (inducedMapOver _ f.map)
    (toInducedAlong_inducedMapOver f.map).symm

variable (C) in
/-- Pullback of classes of line bundles along the map of stacks. -/
def inducedPullback :
    (StackModule.IsoClass (Bun.toBase (C := C)
      (G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))))ˣ →*
    (StackModule.IsoClass (Bun.toBase (C := C)
      (G := (Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k)))))ˣ :=
  Units.map (StackModule.IsoClass.pullback (inducedFamily π C))

variable [IsAlgClosed k] [IsSmoothProjectiveCurve C.hom] {L}

/-- The determinant class of a representation pulls back to that of its restriction. -/
theorem inducedPullback_repClass (hL : L.IsVectorBundle) :
    inducedPullback π C (Bun.repClass C hL V) = Bun.repClass C hL (V.restrict π.toCoalgHom) := by
  refine ((Bun.repFamily V hL).detClass_pullback (detBaseChangeData C.hom)
    (inducedFamily π C)).symm.trans ?_
  refine StackFamily.detClass_eq_of_square _ ((Bun.repFamily V hL).pullback (inducedFamily π C))
    (Bun.repFamily (V.restrict π.toCoalgHom) hL) (inducedBundleIso π V L) fun {a b} f => ?_
  exact inducedBundleIso_natural π V L f

end MainEquivalence.LeviTwist
