import Canon.LanglandsStatement.SatakeFunctor.DiscSections
import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.ProductStack
import Canon.Lemmas.LanglandsTheory.Tori.DeRhamProducts
import Canon.Lemmas.SatakeTheory.Tori.GroupPairs
import Canon.Lemmas.SatakeTheory.Tori.InducedComposite
import Canon.Lemmas.SatakeTheory.Tori.LineEquivalence

/-!
# Bundles of a split torus are tuples of line bundles

A homomorphism to the multiplicative group sends a bundle to a line bundle. When the points of a
group are pairs of a number and a point of another group, crystals on its stack of bundles are
those on the product of the Picard stack and the other stack of bundles.

## Main definitions

* `SatakeTheory.Tori.bunHopfMap`: the map of stacks of bundles of a homomorphism;
* `SatakeTheory.Tori.bunCharacter`: the line bundle of a bundle along a character.

## Main results

* `SatakeTheory.Tori.isEquivalence_lift_bunCharacter`: crystals on the stack of bundles.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  ClassicalLanglands DerivedGeometry DerivedGeometry.ClassicalPrestack HopfAlgebra LanglandsTheory
  LanglandsTheory.BunPicard LanglandsStatement

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] {H H₁ H₂ : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H₁]
  [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂]

/-- An affine group scheme over a field is flat. -/
theorem flat_hopfGroup (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] :
    Flat (hopfGroup k H).hom := by
  change Flat (Spec.map _)
  rw [HasRingHomProperty.Spec_iff (P := @Flat)]
  exact RingHom.flat_algebraMap_iff.2 inferInstance

/-- An affine group scheme of finite type over a field is locally of finite presentation. -/
theorem locallyOfFinitePresentation_hopfGroup (k H : Type u) [Field k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] :
    LocallyOfFinitePresentation (hopfGroup k H).hom := by
  change LocallyOfFinitePresentation (Spec.map _)
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)]
  exact RingHom.finitePresentation_algebraMap.2 (Algebra.FinitePresentation.of_finiteType.1
    inferInstance)

attribute [local instance] flat_hopfGroup locallyOfFinitePresentation_hopfGroup

variable (X : Over (Spec (CommRingCat.of k)))

/-- The map of stacks of bundles of a homomorphism of groups given on functions. -/
def bunHopfMap [Algebra.FiniteType k H₁] (π : H₁ →ₐc[k] H) :
    (bunStack X (hopfGroup k H)).toBasedCategory ⥤ᵇ (bunStack X (hopfGroup k H₁)).toBasedCategory :=
  haveI : IsAffineHom (hopfGroup k H₁).hom := inferInstanceAs (IsAffineHom (Spec.map _))
  haveI := BorelTorus.isMonHom_algHomEquivSpec π
  bunStackMap X (algHomEquivSpec (π : H₁ →ₐ[k] H))

/-- The line bundle of a bundle along a character. -/
def bunCharacter (χ : AddMonoidAlgebra k ℤ →ₐc[k] H) :
    (bunStack X (hopfGroup k H)).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory :=
  (bunHopfMap X χ).comp (bunLineMap X)

variable {π₁ : AddMonoidAlgebra k ℤ →ₐc[k] H} {π₂ : H₂ →ₐc[k] H} [Algebra.FiniteType k H₂]
  (hπ : ∀ R : CommAlgCat.{u} k, Function.Bijective fun p : Points k H R =>
    (pointsPrecomp π₁ R p, pointsPrecomp π₂ R p))

include hπ

/-- A bundle is a line bundle and a bundle of the second group. -/
theorem fullyFaithful_prodLift_bunCharacter :
    (prodLift (bunCharacter X π₁) (bunHopfMap X π₂)).toFunctor.Full ∧
      (prodLift (bunCharacter X π₁) (bunHopfMap X π₂)).toFunctor.Faithful ∧
      ReachesPoints (prodLift (bunCharacter X π₁) (bunHopfMap X π₂)) := by
  have := isIso_lift_algHomEquivSpec hπ
  have : IsAffineHom (hopfGroup k (AddMonoidAlgebra k ℤ)).hom :=
    inferInstanceAs (IsAffineHom (Spec.map _))
  have : IsAffineHom (hopfGroup k H₂).hom := inferInstanceAs (IsAffineHom (Spec.map _))
  have := BorelTorus.isMonHom_algHomEquivSpec π₁
  have := BorelTorus.isMonHom_algHomEquivSpec π₂
  let q₁ := algHomEquivSpec (π₁ : AddMonoidAlgebra k ℤ →ₐ[k] H)
  let q₂ := algHomEquivSpec (π₂ : H₂ →ₐ[k] H)
  have : (prodLift (bunHopfMap X π₁) (bunHopfMap X π₂)).toFunctor.Full := bunStackPair_full X q₁ q₂
  have : (prodLift (bunHopfMap X π₁) (bunHopfMap X π₂)).toFunctor.Faithful :=
    bunStackPair_faithful X q₁ q₂
  have h₃ : ReachesPoints (prodLift (bunHopfMap X π₁) (bunHopfMap X π₂)) :=
    reachesPoints_bunStackPair X q₁ q₂
  have := bunLineMap_full X
  have := bunLineMap_faithful X
  let I := BasedFunctor.id (bunStack X (hopfGroup k H₂)).toBasedCategory
  have : I.toFunctor.Full := inferInstanceAs (𝟭 _).Full
  have : I.toFunctor.Faithful := inferInstanceAs (𝟭 _).Faithful
  have hI : ReachesPoints (X := bunStack X (hopfGroup k H₂)) I := fun y =>
    ⟨y, 𝟙 y, isHomLift_id_of_map_eq (bunStack X (hopfGroup k H₂)) (𝟙 y) rfl rfl
      ((bunStack X (hopfGroup k H₂)).p.map_id y)⟩
  exact ⟨prodLift_comp_full (bunHopfMap X π₁) (bunHopfMap X π₂) (bunLineMap X) I,
    prodLift_comp_faithful (bunHopfMap X π₁) (bunHopfMap X π₂) (bunLineMap X) I,
    h₃.prodLift_comp (reachesPoints_bunLineMap X) hI⟩

/-- **Crystals on the stack of bundles are crystals on pairs** of a line bundle and a bundle of
the second group. -/
theorem isEquivalence_lift_bunCharacter [CharZero k] :
    InfinityCat.IsEquivalence (Prestack.underlyingPullback (Prestack.prod.lift
      (deRhamMap (bunCharacter X π₁)) (deRhamMap (bunHopfMap X π₂)))) := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  obtain ⟨h₁, h₂, h₃⟩ := fullyFaithful_prodLift_bunCharacter X hπ
  rw [← deRhamMap_prodLift, Prestack.underlyingPullback_comp]
  exact (isEquivalence_underlyingPullback_deRhamProdComparison _ _).comp
    (isEquivalence_pullback_deRhamMap (prodLift (bunCharacter X π₁) (bunHopfMap X π₂))
      fun R _ => isEquivalence_fibre_of_fullyFaithful _ h₃ R)

end SatakeTheory.Tori

end
