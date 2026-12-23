import Canon.MainEquivalence.GerbePullback
import Canon.Lemmas.MainEquivalence.Isogeny.FamilyPullback
import Canon.Lemmas.MainEquivalence.Isogeny.FullFibres
import Canon.Lemmas.MainEquivalence.Isogeny.RootImages

/-!
# Crystals on bundles in the automorphic family of an isogeny

Half-twisted crystals on bundles are objects of the automorphic family over the module without
labels.  Along an isogeny the pullback of crystals is the pullback of the family there.

## Main results

* `MainEquivalence.areNaturallyEquivalent_fromBunSheaves`: the statement for a functor of chains.
* `MainEquivalence.areNaturallyEquivalent_isogenyFamilyPullback`: the statement for an isogeny.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  ClassicalLanglands HopfAlgebra LanglandsStatement InfinityCat Simplicial DerivedGeometry
  SatakeTheory.Tori SatakeTheory.MainEquivalence
open LanglandsSpectral (sectionsPullback sectionsPullback_proj)

attribute [local instance] DivisionRing.toRatAlgebra

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CharZero k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}

/-- Pullback of crystals is pullback of sections on the dg points. -/
theorem dmodPullback_eq {Y Z : ClassicalPrestack k} (G : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory) :
    ClassicalPrestack.dmodPullback G = fibreMap (sectionsPullback (moduleFamilyProj k)
      (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap G)) (Prestack.dgPointsMap_algebra _))
      (sectionsPullback_proj _ _ _) (NFin.pt 1) := by
  have h : Prestack.pullback (ClassicalPrestack.deRhamMap G) = sectionsPullback (moduleFamilyProj k)
      (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap G)) (Prestack.dgPointsMap_algebra _) :=
    (cancel_mono (coCartesianSections (moduleFamilyProj k) _).ι).1 ((Prestack.pullback_ι _).trans
      (LanglandsSpectral.sectionsPullback_ι _ _ _).symm)
  exact (cancel_mono (fibre _ _).ι).1 (congrArg ((fibre _ _).ι ≫ ·) h)

variable {χ₁ : RatioFamily.{u, u + 1} L₁} {hχ₁ : IsDetRatio χ₁} {χ₂ : RatioFamily.{u, u + 1} L₂}
  {hχ₂ : IsDetRatio χ₂} {Φ : HeckeChain χ₁ hχ₁ ⥤ HeckeChain χ₂ hχ₂}
  (hφ : DetTransfer.{u, u + 1} φ)
  (hΦ : Φ ⋙ HeckeChain.toBase χ₂ hχ₂ = HeckeChain.toBase χ₁ hχ₁) (hn : KeepsNegations Φ)
  (hr : (CategoryTheory.Sum.inl_ _ _ ⋙ Collage.inclRight) ⋙ Φ =
    rootedColourFunctor X hφ ⋙ CategoryTheory.Sum.inl_ _ _ ⋙ Collage.inclRight)
  {G : (squareRootGerbe L₁).toBasedCategory ⥤ᵇ (squareRootGerbe L₂).toBasedCategory}
  (hG : ∀ P, G.map (negHom P) = negHom (G.obj P))
  (ν : HeckeChain.bunRoots χ₁ hχ₁ ⋙ G.toFunctor ⟶
    bunLevelFunctor hΦ ⋙ HeckeChain.bunRoots χ₂ hχ₂)
  (hν : ∀ c, HEq ((squareRootGerbe L₂).p.map (ν.app c))
    (𝟙 ((squareRootGerbe L₂).p.obj ((HeckeChain.bunRoots χ₁ hχ₁ ⋙ G.toFunctor).obj c))))

variable (hχ₁) in
omit [Algebra.FiniteType k H₂] in
theorem halfTwistedPullback_fromBunSheaves :
    (halfTwistedPullback G hG ≫ globalAutomorphicFamily.fromBunSheaves χ₁ hχ₁) ≫
        fibreMap (globalAutomorphicFamily χ₁ hχ₁).ι rfl _ =
      (halfTwisted L₂).ι ≫ ClassicalPrestack.dmodPullback G ≫
        correspondenceFamily.sectionsToFibre eq_bunPosition.{u} (globalOperations χ₁ hχ₁)
          (pullback.snd _ _) (moduleFamilyProj k)
          (Prestack.dgPoints.algebra (squareRootGerbe L₁).deRham) (bunIdentityPoint χ₁ hχ₁)
          (bunIdentityPoint_algebra χ₁ hχ₁) :=
  rfl

theorem fromBunSheaves_fibreMap :
    (globalAutomorphicFamily.fromBunSheaves χ₂ hχ₂ ≫ fibreMap (globalFamilyPullback hφ hΦ hn hr)
        (globalFamilyPullback_proj hφ hΦ hn hr) _) ≫
          fibreMap (globalAutomorphicFamily χ₁ hχ₁).ι rfl _ =
      (halfTwisted L₂).ι ≫ correspondenceFamily.sectionsToFibre eq_bunPosition.{u}
          (globalOperations χ₂ hχ₂) (pullback.snd _ _) (moduleFamilyProj k)
          (Prestack.dgPoints.algebra (squareRootGerbe L₂).deRham) (bunIdentityPoint χ₂ hχ₂)
          (bunIdentityPoint_algebra χ₂ hχ₂) ≫
        fibreMap (globalHeckePullback hΦ) (globalHeckePullback_proj hΦ) _ :=
  rfl

include ν hν in
/-- **Half-twisted crystals on bundles, along a functor of chains.** -/
theorem areNaturallyEquivalent_fromBunSheaves :
    AreNaturallyEquivalent
      (halfTwistedPullback G hG ≫ globalAutomorphicFamily.fromBunSheaves χ₁ hχ₁)
      (globalAutomorphicFamily.fromBunSheaves χ₂ hχ₂ ≫
        fibreMap (globalFamilyPullback hφ hΦ hn hr) (globalFamilyPullback_proj hφ hΦ hn hr) _) := by
  have h := (areNaturallyEquivalent_bunSections hΦ ν hν).comp_left (halfTwisted L₂).ι
  rw [← dmodPullback_eq] at h
  exact areNaturallyEquivalent_of_comp_fibreMap (Eq.mp (congrArg₂ AreNaturallyEquivalent
    (halfTwistedPullback_fromBunSheaves hχ₁ hG).symm
    (fromBunSheaves_fibreMap hφ hΦ hn hr).symm) h)

variable (i : StackLine.Iso L₁ (L₂.pullback (bunHopfMap X φ))) {χ : RatioFamily.{u, u + 1} L₂}
  (hχ : IsDetRatio χ)

/-- **Half-twisted crystals on bundles, along an isogeny.** -/
theorem areNaturallyEquivalent_isogenyFamilyPullback :
    AreNaturallyEquivalent
      (halfTwistedPullback (squareRootGerbeMap (bunHopfMap X φ) i)
          (squareRootGerbeMap_negHom (bunHopfMap X φ) i) ≫
        globalAutomorphicFamily.fromBunSheaves (ratioAlong hφ i χ) (isDetRatio_ratioAlong hφ i hχ))
      (globalAutomorphicFamily.fromBunSheaves χ hχ ≫
        fibreMap (isogenyFamilyPullback hφ i hχ) (isogenyFamilyPullback_proj hφ i hχ) _) :=
  areNaturallyEquivalent_fromBunSheaves hφ (heckeChainFunctor_toBase hφ i hχ)
    (keepsNegations_heckeChainFunctor hφ i hχ) rfl (squareRootGerbeMap_negHom (bunHopfMap X φ) i)
    (bunRootsAlong i hφ hχ) fun c => map_fromBunRootsImage i hφ hχ c.obj c.property _

end MainEquivalence
