import Canon.Lemmas.MainEquivalence.Isogeny.KeptColours

/-!
# The automorphic family along an isogeny

An isogeny of groups gives a map from the automorphic family of the second to that of the first, for
a line on bundles and its pullback.

## Main definitions

* `MainEquivalence.isogenyFamilyPullback`: pullback of half-twisted sheaves along an isogeny.

## Main results

* `MainEquivalence.isogenyFamilyPullback_proj`: it lies over the operators.
* `MainEquivalence.isogenyFamilyPullback_keepColours`: on colours it is `isogenyPullback`.
* `MainEquivalence.isogenyFamilyPullback_keepScalars`: on scalars it is the identity.
-/

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  ClassicalLanglands HopfAlgebra LanglandsStatement InfinityCat Simplicial DerivedGeometry
  SatakeTheory.Tori

namespace MainEquivalence

/-- Maps of subcomplexes from commuting maps. -/
theorem lift_comp_lift {A₁ A₂ B₁ B₂ : SSet.{w}} {U₁ : A₁.Subcomplex} {U₂ : A₂.Subcomplex}
    {V₁ : B₁.Subcomplex} {V₂ : B₂.Subcomplex} {f : A₂ ⟶ A₁} {g₁ : A₁ ⟶ B₁} {g₂ : A₂ ⟶ B₂}
    {h : B₂ ⟶ B₁} (e : g₂ ≫ h = f ≫ g₁) (hf : SSet.Subcomplex.range (U₂.ι ≫ f) ≤ U₁)
    (hg₁ : SSet.Subcomplex.range (U₁.ι ≫ g₁) ≤ V₁) (hg₂ : SSet.Subcomplex.range (U₂.ι ≫ g₂) ≤ V₂)
    (hh : SSet.Subcomplex.range (V₂.ι ≫ h) ≤ V₁) :
    SSet.Subcomplex.lift (U₂.ι ≫ f) hf ≫ SSet.Subcomplex.lift (U₁.ι ≫ g₁) hg₁ =
      SSet.Subcomplex.lift (U₂.ι ≫ g₂) hg₂ ≫ SSet.Subcomplex.lift (V₂.ι ≫ h) hh :=
  (cancel_mono V₁.ι).1 (congrArg (U₂.ι ≫ ·) e.symm)

variable {k H₁ H₂ : Type u} [Field k] [CharZero k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}

section General

variable {χ₁ : RatioFamily.{u, u + 1} L₁} {hχ₁ : IsDetRatio χ₁} {χ₂ : RatioFamily.{u, u + 1} L₂}
  {hχ₂ : IsDetRatio χ₂} {Φ : HeckeChain χ₁ hχ₁ ⥤ HeckeChain χ₂ hχ₂}
  (hφ : DetTransfer.{u, u + 1} φ)
  (hΦ : Φ ⋙ HeckeChain.toBase χ₂ hχ₂ = HeckeChain.toBase χ₁ hχ₁) (hn : KeepsNegations Φ)
  (hr : (CategoryTheory.Sum.inl_ _ _ ⋙ Collage.inclRight) ⋙ Φ =
    rootedColourFunctor X hφ ⋙ CategoryTheory.Sum.inl_ _ _ ⋙ Collage.inclRight)

include hn hr in
/-- Half-twisted sheaves pull back to half-twisted ones. -/
theorem range_globalHeckePullback_le : SSet.Subcomplex.range ((globalAutomorphicFamily χ₂ hχ₂).ι ≫
    globalHeckePullback hΦ) ≤ globalAutomorphicFamily χ₁ hχ₁ :=
  range_le_fullSubcomplex _ fun x =>
    have hx := (vertex_mem_fullSubcomplex_iff _).1 x.2
    ⟨isHalfTwistedOnCurve_globalHeckePullback hΦ hn hx.1, (congrArg IsHalfTwisted
      (simplex_app_app (keepColours_comp_localHeckePullback hφ hΦ hr) x.1)).mp
        (isHalfTwisted_localHeckePullback hφ hx.2)⟩

/-- **Pullback of half-twisted sheaves along a functor of chains.** -/
def globalFamilyPullback :
    (globalAutomorphicFamily χ₂ hχ₂ : SSet.{u + 1}) ⟶ globalAutomorphicFamily χ₁ hχ₁ :=
  SSet.Subcomplex.lift _ (range_globalHeckePullback_le hφ hΦ hn hr)

/-- It lies over the operators of Hecke actions. -/
theorem globalFamilyPullback_proj : globalFamilyPullback hφ hΦ hn hr ≫
    globalAutomorphicFamily.proj χ₁ hχ₁ = globalAutomorphicFamily.proj χ₂ hχ₂ :=
  (SSet.Subcomplex.lift_ι_assoc _ _ _).trans ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (globalHeckePullback_proj hΦ)))

/-- On colours it is the pullback along the isogeny. -/
theorem globalFamilyPullback_keepColours : globalFamilyPullback hφ hΦ hn hr ≫
    globalAutomorphicFamily.keepColours χ₁ hχ₁ =
      globalAutomorphicFamily.keepColours χ₂ hχ₂ ≫ isogenyPullback hφ X :=
  lift_comp_lift (keepColours_comp_localHeckePullback hφ hΦ hr) _ _ _ _

/-- On scalars it is the identity. -/
theorem globalFamilyPullback_keepScalars (hs : (CategoryTheory.Sum.inr_ _ _ ⋙
      Collage.inclRight) ⋙ Φ = CategoryTheory.Sum.inr_ _ _ ⋙ Collage.inclRight) :
    globalFamilyPullback hφ hΦ hn hr ≫ globalAutomorphicFamily.keepScalars χ₁ hχ₁ =
      globalAutomorphicFamily.keepScalars χ₂ hχ₂ :=
  congrArg ((globalAutomorphicFamily χ₂ hχ₂).ι ≫ ·) (globalHeckePullback_comp_keepScalars hΦ hs)

end General

variable (hφ : DetTransfer.{u, u + 1} φ)
  (i : StackLine.Iso L₁ (L₂.pullback (bunHopfMap X φ)))

omit [CharZero k] [Algebra.FiniteType k H₁] in
/-- Changes of the signs of the roots are kept. -/
theorem isNegation_rootedGlobalFunctor {A : RootedGlobalChain.{u, u + 1} L₁} {f : A ⟶ A}
    (h : RootedGlobalChain.IsNegation f) :
    RootedGlobalChain.IsNegation ((rootedGlobalFunctor X i).map f) := by
  refine ⟨(congrArg ((inducedGlobal φ A.chain).map (inducedGlobal φ A.chain)) h.1).trans
    (inducedGlobal φ A.chain).map_id, ?_⟩
  intro D c hD e x
  refine (h.2 hD e x).trans (congrArg Neg.neg ?_)
  exact (RootedGlobalChain.castPoint_root (A := A) e x).trans
    ((rootCast_rootedGlobalChain i (inducedGlobal φ A.chain) e x).symm.trans
      (RootedGlobalChain.castPoint_root (A := rootedGlobalChain i (inducedGlobal φ A.chain)) e
        x).symm)

variable {χ : RatioFamily.{u, u + 1} L₂} (hχ : IsDetRatio χ)

omit [CharZero k] in
/-- Chains along an isogeny keep changes of the signs of the roots. -/
theorem keepsNegations_heckeChainFunctor : KeepsNegations (heckeChainFunctor hφ i hχ) :=
  fun f hf => ⟨_, (rootedGlobalFunctor X i).map f, isNegation_rootedGlobalFunctor i hf, rfl⟩

/-- **Pullback of the automorphic family along an isogeny.** -/
def isogenyFamilyPullback : (globalAutomorphicFamily χ hχ : SSet.{u + 1}) ⟶
    globalAutomorphicFamily (ratioAlong hφ i χ) (isDetRatio_ratioAlong hφ i hχ) :=
  globalFamilyPullback hφ (heckeChainFunctor_toBase hφ i hχ)
    (keepsNegations_heckeChainFunctor hφ i hχ) rfl

/-- It lies over the operators of Hecke actions. -/
theorem isogenyFamilyPullback_proj : isogenyFamilyPullback hφ i hχ ≫
    globalAutomorphicFamily.proj (ratioAlong hφ i χ) (isDetRatio_ratioAlong hφ i hχ) =
      globalAutomorphicFamily.proj χ hχ :=
  globalFamilyPullback_proj _ _ _ _

/-- **On colours it is the pullback along the isogeny.** -/
theorem isogenyFamilyPullback_keepColours : isogenyFamilyPullback hφ i hχ ≫
    globalAutomorphicFamily.keepColours (ratioAlong hφ i χ) (isDetRatio_ratioAlong hφ i hχ) =
      globalAutomorphicFamily.keepColours χ hχ ≫ isogenyPullback hφ X :=
  globalFamilyPullback_keepColours _ _ _ _

/-- **On scalars it is the identity.** -/
theorem isogenyFamilyPullback_keepScalars : isogenyFamilyPullback hφ i hχ ≫
    globalAutomorphicFamily.keepScalars (ratioAlong hφ i χ) (isDetRatio_ratioAlong hφ i hχ) =
      globalAutomorphicFamily.keepScalars χ hχ :=
  globalFamilyPullback_keepScalars _ _ _ _ rfl

end MainEquivalence
