import Canon.Lemmas.MainEquivalence.Isogeny.GlobalPullback
import Canon.Lemmas.MainEquivalence.Isogeny.HeckeChains
import Canon.Lemmas.MainEquivalence.Isogeny.KeptPullback

/-!
# Pullback along an isogeny on colours and on scalars

Over the operations with a colour as output a functor of chains of Hecke actions along an isogeny is
the functor of chains on discs, and over those with a scalar as output it does nothing.  So pullback
of sheaves on the automorphic spaces commutes with restriction to the colours, and after restriction
to the scalars it is not seen.

## Main results

* `MainEquivalence.keepColours_comp_localHeckePullback`
* `MainEquivalence.globalHeckePullback_comp_keepScalars`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  ClassicalLanglands HopfAlgebra LanglandsStatement InfinityCat Simplicial DerivedGeometry
  SatakeTheory.Tori

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

theorem ofChains_congr {n : ℕ} {τ τ' : ComposableArrows ColourOperation.{u + 1} n}
    {c c' : ComposableArrows (RootedChainPoint.{u, u + 1} k H₁ X) n} (hτ : τ = τ') (hc : c = c')
    (h : c ⋙ RootedChainPoint.toChain k H₁ X ⋙ ChainPoint.toOperation =
      τ ⋙ ColourOperation.toFactorisation)
    (h' : c' ⋙ RootedChainPoint.toChain k H₁ X ⋙ ChainPoint.toOperation =
      τ' ⋙ ColourOperation.toFactorisation) :
    RootedColourChain.ofChains τ c h = RootedColourChain.ofChains τ' c' h' := by
  subst hτ hc
  rfl

variable (hφ : DetTransfer.{u, u + 1} φ) (X)

theorem automorphicMap_toOperation :
    automorphicMap hφ X ≫ automorphicPoints.toOperation k H₂ X =
      automorphicPoints.toOperation k H₁ X :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ fst _ _) (automorphicMap_hom hφ X))

/-- The points of the local spaces over operations with a colour as output. -/
def keptColourMap : pullback (nerveMap (ColourOperation.toFactorisation.{u + 1}))
      (automorphicPoints.toOperation k H₁ X) ⟶
    pullback (nerveMap (ColourOperation.toFactorisation.{u + 1}))
      (automorphicPoints.toOperation k H₂ X) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ automorphicMap hφ X) (by
    rw [Category.assoc, automorphicMap_toOperation]
    exact pullback.condition)

theorem keptColourMap_fst : keptColourMap X hφ ≫ pullback.fst _ _ = pullback.fst _ _ :=
  pullback.lift_fst _ _ _

theorem keptColourMap_snd : keptColourMap X hφ ≫ pullback.snd _ _ =
    pullback.snd _ _ ≫ automorphicMap hφ X :=
  pullback.lift_snd _ _ _

theorem keptColourMap_chains : keptColourMap X hφ ≫ keptColourChains k H₂ X =
    keptColourChains k H₁ X ≫ nerveMap (rootedColourFunctor X hφ) := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  have h₁ := congrArg (fun t => t.app d x) (pullback.lift_fst _ _ _ :
    keptColourMap X hφ ≫ pullback.fst _ _ = pullback.fst _ _)
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app ((pullback.lift_snd_assoc _ _ _ _).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))) :
      keptColourMap X hφ ≫ pullback.snd _ _ ≫ automorphicPoints.toChains k H₂ X =
        pullback.snd _ _ ≫ automorphicPoints.toChains k H₁ X ≫ nerveMap (rootedFunctor hφ X)) d) x
  exact ofChains_congr h₁ h₂ (keptColourChains_compat k H₂ X d ((keptColourMap X hφ).app d x))
    (keptColourChains_compat k H₁ X d x)

variable {X} {L₁ : StackLine (bunStack X (hopfGroup k H₁))}
  {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  {χ₁ : RatioFamily.{u, u + 1} L₁} {hχ₁ : IsDetRatio χ₁} {χ₂ : RatioFamily.{u, u + 1} L₂}
  {hχ₂ : IsDetRatio χ₂} {Φ : HeckeChain χ₁ hχ₁ ⥤ HeckeChain χ₂ hχ₂}
  (hΦ : Φ ⋙ HeckeChain.toBase χ₂ hχ₂ = HeckeChain.toBase χ₁ hχ₁)
  (hr : (CategoryTheory.Sum.inl_ _ _ ⋙ Collage.inclRight) ⋙ Φ =
    rootedColourFunctor X hφ ⋙ CategoryTheory.Sum.inl_ _ _ ⋙ Collage.inclRight)

theorem keptColour_toChains : globalAutomorphicPoints.keptColour χ₁ hχ₁ ≫
    globalAutomorphicPoints.toChains χ₁ hχ₁ = keptColourChains k H₁ X ≫
      nerveMap (CategoryTheory.Sum.inl_ _ _ ⋙ Collage.inclRight) :=
  pullback.lift_snd _ _ _

theorem keptColour_hom : globalAutomorphicPoints.keptColour χ₁ hχ₁ ≫
    (globalAutomorphicPoints χ₁ hχ₁).hom = lift (pullback.fst _ _ ≫
        nerveMap (KeptOperation.toWhole HeckeActionOperad.algebraEmbedding.{u + 1}))
      (pullback.snd _ _ ≫ automorphicPoints.toAlgebras k H₁ X) :=
  pullback.lift_fst _ _ _

include hr in
theorem keptColour_comp_globalAutomorphicMap :
    globalAutomorphicPoints.keptColour χ₁ hχ₁ ≫ globalAutomorphicMap hΦ =
      keptColourMap X hφ ≫ globalAutomorphicPoints.keptColour χ₂ hχ₂ := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (globalAutomorphicMap_hom hΦ)).trans
      (keptColour_hom.trans (Eq.trans ?_ ((congrArg (_ ≫ ·) keptColour_hom).symm.trans
        (Category.assoc _ _ _).symm))))
    refine Eq.trans ?_ (comp_lift _ _ _).symm
    exact congrArg₂ lift ((congrArg (· ≫ _) (keptColourMap_fst X hφ)).symm.trans
      (Category.assoc _ _ _)) ((congrArg (_ ≫ ·) (automorphicMap_toAlgebras hφ X)).symm.trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (keptColourMap_snd X hφ)).symm.trans
          (Category.assoc _ _ _))))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (pullback.lift_snd _ _ _ : globalAutomorphicMap hΦ ≫
        globalAutomorphicPoints.toChains χ₂ hχ₂ = globalAutomorphicPoints.toChains χ₁ hχ₁ ≫
          nerveMap Φ)).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) keptColour_toChains)).trans
      (Eq.trans ?_ ((congrArg (_ ≫ ·) keptColour_toChains).symm.trans
        (Category.assoc _ _ _).symm))
    exact (congrArg (fun F => keptColourChains k H₁ X ≫ nerveMap F) hr).trans
      ((congrArg (· ≫ nerveMap (CategoryTheory.Sum.inl_ _ (ScalarPoint k) ⋙
        Collage.inclRight (P := partMaps χ₂ hχ₂)))
        (keptColourMap_chains X hφ)).symm.trans (Category.assoc _ _ _))

theorem automorphicMap_dgOperations :
    dgPointsOverMap (automorphicMap hφ X) (automorphicMap_toAlgebras hφ X) ≫ pullback.fst _ _ ≫
      automorphicPoints.toOperation k H₂ X =
        pullback.fst _ _ ≫ automorphicPoints.toOperation k H₁ X := by
  rw [dgPointsOverMap, pullback.lift_fst_assoc, Category.assoc, automorphicMap_toOperation]

/-- The points of the local spaces under a point over an operation with a colour as output. -/
def keptColourPoint (H : Type u) [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom] :
    pullback (nerveMap (KeptOperation.toKept HeckeActionOperad.algebraEmbedding.{u + 1}))
        (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
          automorphicPoints.toOperation k H X) ⟶
      pullback (nerveMap (ColourOperation.toFactorisation.{u + 1}))
        (automorphicPoints.toOperation k H X) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst _ _)
    (pullback.condition.trans (Category.assoc _ _ _).symm)

theorem keptPointsMap_keptColourPoint :
    keptPointsMap HeckeActionOperad.algebraEmbedding.{u + 1} (automorphicMap_dgOperations hφ) ≫
      keptColourPoint H₂ X = keptColourPoint H₁ X ≫ keptColourMap X hφ := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, keptColourMap_fst, keptColourPoint, keptColourPoint,
      pullback.lift_fst, pullback.lift_fst, keptPointsMap, pullback.lift_fst]
  · rw [Category.assoc, Category.assoc, keptColourMap_snd, keptColourPoint, keptColourPoint,
      pullback.lift_snd, pullback.lift_snd_assoc, keptPointsMap, pullback.lift_snd_assoc,
      Category.assoc, Category.assoc, dgPointsOverMap, pullback.lift_fst]

theorem keptColourDgPoints_fst : keptColourDgPoints χ₁ hχ₁ ≫ pullback.fst _ _ =
    keptColourPoint H₁ X ≫ globalAutomorphicPoints.keptColour χ₁ hχ₁ :=
  pullback.lift_fst _ _ _

theorem keptColourDgPoints_snd : keptColourDgPoints χ₁ hχ₁ ≫ pullback.snd _ _ =
    pullback.snd _ _ ≫ pullback.snd _ _ :=
  pullback.lift_snd _ _ _

include hr in
theorem keptPointsMap_keptColourDgPoints :
    keptPointsMap HeckeActionOperad.algebraEmbedding.{u + 1} (automorphicMap_dgOperations hφ) ≫
      keptColourDgPoints χ₂ hχ₂ = keptColourDgPoints χ₁ hχ₁ ≫
        dgPointsOverMap (globalAutomorphicMap hΦ) (globalAutomorphicMap_toAlgebras hΦ) := by
  refine pullback.hom_ext ?_ ?_
  · calc
      _ = keptPointsMap HeckeActionOperad.algebraEmbedding.{u + 1}
            (automorphicMap_dgOperations hφ) ≫ keptColourPoint H₂ X ≫
              globalAutomorphicPoints.keptColour χ₂ hχ₂ :=
        (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) keptColourDgPoints_fst)
      _ = keptColourPoint H₁ X ≫ keptColourMap X hφ ≫
            globalAutomorphicPoints.keptColour χ₂ hχ₂ :=
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (keptPointsMap_keptColourPoint hφ)).trans (Category.assoc _ _ _))
      _ = keptColourPoint H₁ X ≫ globalAutomorphicPoints.keptColour χ₁ hχ₁ ≫
            globalAutomorphicMap hΦ :=
        congrArg (_ ≫ ·) (keptColour_comp_globalAutomorphicMap hφ hΦ hr).symm
      _ = keptColourDgPoints χ₁ hχ₁ ≫ pullback.fst _ _ ≫ globalAutomorphicMap hΦ :=
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) keptColourDgPoints_fst).symm.trans
          (Category.assoc _ _ _))
      _ = _ := (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).symm.trans (Category.assoc _ _ _).symm
  · calc
      _ = keptPointsMap HeckeActionOperad.algebraEmbedding.{u + 1}
            (automorphicMap_dgOperations hφ) ≫ pullback.snd _ _ ≫ pullback.snd _ _ :=
        (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) keptColourDgPoints_snd)
      _ = pullback.snd _ _ ≫ pullback.snd _ _ := by
        rw [keptPointsMap, pullback.lift_snd_assoc, Category.assoc, dgPointsOverMap,
          pullback.lift_snd]
      _ = keptColourDgPoints χ₁ hχ₁ ≫ pullback.snd _ _ := keptColourDgPoints_snd.symm
      _ = _ := (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).symm.trans (Category.assoc _ _ _).symm

include hr in
/-- **Restriction to colours commutes with pullback.** -/
theorem keepColours_comp_localHeckePullback [CharZero k] :
    globalHeckeSheaves.keepColours χ₂ hχ₂ ≫ localHeckePullback hφ X =
      globalHeckePullback hΦ ≫ globalHeckeSheaves.keepColours χ₁ hχ₁ :=
  keep_comp_pullback HeckeActionOperad.algebraEmbedding (moduleFamilyProj k)
    (keptColourDgPoints_operations χ₁ hχ₁) (keptColourDgPoints_operations χ₂ hχ₂)
    (pullback.lift_snd _ _ _) (pullback.lift_snd _ _ _) (globalAutomorphicMap_operations hΦ)
    (pullback.lift_snd _ _ _) (automorphicMap_dgOperations hφ) (pullback.lift_snd _ _ _)
    (keptPointsMap_keptColourDgPoints hφ hΦ hr)

variable (hs : (CategoryTheory.Sum.inr_ _ _ ⋙ Collage.inclRight) ⋙ Φ =
    CategoryTheory.Sum.inr_ _ _ ⋙ Collage.inclRight)

include hs in
theorem keptScalar_comp_globalAutomorphicMap :
    globalAutomorphicPoints.keptScalar χ₁ hχ₁ ≫ globalAutomorphicMap hΦ =
      globalAutomorphicPoints.keptScalar χ₂ hχ₂ := by
  refine pullback.hom_ext ?_ ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (globalAutomorphicMap_hom hΦ)).trans
      ((pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (pullback.lift_snd _ _ _ : globalAutomorphicMap hΦ ≫
        globalAutomorphicPoints.toChains χ₂ hχ₂ = globalAutomorphicPoints.toChains χ₁ hχ₁ ≫
          nerveMap Φ)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap Φ)
      (pullback.lift_snd _ _ _)).trans (Eq.trans ?_ (pullback.lift_snd _ _ _).symm))
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (congrArg nerveMap hs))))

include hs in
theorem keptScalarDgPoints_comp :
    keptScalarDgPoints χ₁ hχ₁ ≫
        dgPointsOverMap (globalAutomorphicMap hΦ) (globalAutomorphicMap_toAlgebras hΦ) =
      keptScalarDgPoints χ₂ hχ₂ := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ globalAutomorphicMap hΦ)
        (pullback.lift_fst _ _ _)).trans (Eq.trans ?_ (pullback.lift_fst _ _ _).symm))))
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (keptScalar_comp_globalAutomorphicMap hΦ hs))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm))

include hs in
/-- **Pullback does not change scalars.** -/
theorem globalHeckePullback_comp_keepScalars [CharZero k] :
    globalHeckePullback hΦ ≫ correspondenceFamily.keep HeckeActionOperad.scalarEmbedding
        (moduleFamilyProj k) (keptScalarDgPoints χ₁ hχ₁) (keptScalarDgPoints_operations χ₁ hχ₁)
        (pullback.lift_snd _ _ _) =
      correspondenceFamily.keep HeckeActionOperad.scalarEmbedding (moduleFamilyProj k)
        (keptScalarDgPoints χ₂ hχ₂) (keptScalarDgPoints_operations χ₂ hχ₂)
        (pullback.lift_snd _ _ _) :=
  pullback_comp_keep HeckeActionOperad.scalarEmbedding (moduleFamilyProj k)
    (keptScalarDgPoints_operations χ₁ hχ₁) (pullback.lift_snd _ _ _)
    (globalAutomorphicMap_operations hΦ) (pullback.lift_snd _ _ _)
    (keptScalarDgPoints_operations χ₂ hχ₂) (pullback.lift_snd _ _ _)
    (keptScalarDgPoints_comp hΦ hs)

end MainEquivalence
