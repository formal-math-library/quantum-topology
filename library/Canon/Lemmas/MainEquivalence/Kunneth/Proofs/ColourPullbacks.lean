import Canon.Lemmas.MainEquivalence.Isogeny.KeptColours
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.ConstantFamilies
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.KeptCoordinates
import Canon.Lemmas.MainEquivalence.Kunneth.GlobalCoordinateMaps

/-!
# Colours of sheaves pulled back to chains with a point of affine space

Let the chains of Hecke actions of one group with a point of affine space map to the chains of
another group, over the operations and the algebras.  If the chains on discs go to chains on discs,
the restriction to colours of a sheaf pulled back along this map is the pullback of the restriction
to colours.

## Main results

* `MainEquivalence.keepColours_comp_coordinateMap`
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsTheory InfinityCat Simplicial
  DerivedGeometry SatakeTheory
open SatakeTheory.LocalHecke

noncomputable section

namespace MainEquivalence

section Chains

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- The chains on discs of points are the only ones with their operations and roots. -/
theorem comp_keptColourChains {T : SSet.{u + 1}}
    {f : T ⟶ pullback (nerveMap (ColourOperation.toFactorisation.{u + 1}))
      (automorphicPoints.toOperation k H X)} {c : T ⟶ nerve (RootedColourChain.{u, u + 1} k H X)}
    (h₁ : f ≫ pullback.fst _ _ = c ≫ smallNerveMap (RootedColourChain.toOperation k H X))
    (h₂ : f ≫ pullback.snd _ _ ≫ automorphicPoints.toChains k H X =
      c ≫ nerveMap (RootedColourChain.toPoint k H X)) : f ≫ keptColourChains k H X = c := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  have key : ∀ {n : ℕ} {τ : ComposableArrows ColourOperation.{u + 1} n}
      {a : ComposableArrows (RootedChainPoint.{u, u + 1} k H X) n}
      (G : ComposableArrows (RootedColourChain.{u, u + 1} k H X) n)
      (_ : τ = G ⋙ RootedColourChain.toOperation k H X)
      (_ : a = G ⋙ RootedColourChain.toPoint k H X) (h), RootedColourChain.ofChains τ a h = G := by
    rintro n _ _ G rfl rfl h
    rfl
  exact key (c.app d x) (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ d) x)
    (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ d) x)
    (keptColourChains_compat k H X d (f.app d x))

end Chains

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  {χ₁ : RatioFamily.{u, u + 1} L₁} {hχ₁ : IsDetRatio χ₁} {χ₂ : RatioFamily.{u, u + 1} L₂}
  {hχ₂ : IsDetRatio χ₂} {n : ℕ}
  {b₁ : (chainCoordinates k H₁ X n).Elements ⥤ RootedChainPoint.{u, u + 1} k H₂ X}
  (hb₁ : b₁ ⋙ RootedChainPoint.toBase k H₂ X = elementBase (chainCoordinates k H₁ X n))
  {c : (RootedColourChain.toPoint k H₁ X ⋙ chainCoordinates k H₁ X n).Elements ⥤
    RootedColourChain.{u, u + 1} k H₂ X}
  (hc₁ : c ⋙ RootedColourChain.toPoint k H₂ X =
    elementsPrecomp (RootedColourChain.toPoint k H₁ X) (chainCoordinates k H₁ X n) ⋙ b₁)
  (hc : c ⋙ RootedColourChain.toOperation k H₂ X =
    CategoryOfElements.π _ ⋙ RootedColourChain.toOperation k H₁ X)

include hc₁ hc in
/-- The chains on discs of chains with coordinates. -/
theorem coordinateMap_keptColourChains :
    keptPointsMap HeckeActionOperad.algebraEmbedding.{u + 1} (coordinateMap_toOperation hb₁) ≫
      keptColourChains k H₂ X = colourCoordinates k H₁ X n ≫ nerveMap c := by
  refine comp_keptColourChains ?_ ?_
  · have h : colourCoordinates k H₁ X n ≫ smallNerveMap (c ⋙ RootedColourChain.toOperation k H₂ X) =
        (colourCoordinates k H₁ X n ≫ nerveMap (CategoryOfElements.π _)) ≫
          smallNerveMap (RootedColourChain.toOperation k H₁ X) :=
      congrArg (colourCoordinates k H₁ X n ≫ smallNerveMap ·) hc
    rw [colourCoordinates_π] at h
    exact (pullback.lift_fst _ _ _).trans (Eq.trans (pullback.lift_fst _ _ _).symm h.symm)
  · refine (pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (pullback.snd _ _ ≫ ·) (coordinateMap_toChains hb₁)).trans ?_
    refine Eq.trans ?_ (congrArg (colourCoordinates k H₁ X n ≫ nerveMap ·) hc₁).symm
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap b₁)
      (colourCoordinates_toPoint k H₁ X n)).symm.trans (Category.assoc _ _ _))

variable {b : (globalCoordinates χ₁ hχ₁ n).Elements ⥤ HeckeChain χ₂ hχ₂}
  (hb : b ⋙ HeckeChain.toBase χ₂ hχ₂ = CategoryOfElements.π _ ⋙ HeckeChain.toBase χ₁ hχ₁)
  (hcb : includeCoordinates χ₁ hχ₁ n ⋙ b = c ⋙ CategoryTheory.Sum.inl_ _ _ ⋙ Collage.inclRight)

include hc₁ hc hcb in
/-- The chains on discs with coordinates among all chains with coordinates. -/
theorem keptCoordinates_comp_globalCoordinateMap :
    keptCoordinates χ₁ hχ₁ n ≫ globalCoordinateMap hb =
      keptPointsMap HeckeActionOperad.algebraEmbedding.{u + 1} (coordinateMap_toOperation hb₁) ≫
        globalAutomorphicPoints.keptColour χ₂ hχ₂ := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (globalCoordinateMap_hom hb)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (keptCoordinates_hom χ₁ hχ₁ n)).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) keptColour_hom).trans (Eq.trans ?_
          ((congrArg (_ ≫ ·) keptColour_hom).symm.trans (Category.assoc _ _ _).symm)))))))
    refine (comp_lift _ _ _).trans (Eq.trans ?_ (comp_lift _ _ _).symm)
    refine congrArg₂ lift ?_ ?_
    · exact (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst_assoc _ _ _ _).symm
    · refine (pullback.lift_snd_assoc _ _ _ _).trans (Eq.trans ?_
        (pullback.lift_snd_assoc _ _ _ _).symm)
      exact (Category.assoc _ _ _).trans (Eq.trans (congrArg (pullback.snd _ _ ≫ ·)
        (coordinateMap_toAlgebras hb₁).symm) (Category.assoc _ _ _).symm)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (globalCoordinateMap_toChains hb)).trans
      (Eq.trans ?_ ((congrArg (_ ≫ ·) keptColour_toChains).symm.trans (Category.assoc _ _ _).symm)))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap b)
      (pullback.lift_snd _ _ _)).trans ((Category.assoc _ _ _).trans ?_))
    refine (congrArg (colourCoordinates k H₁ X n ≫ nerveMap ·) hcb).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap (CategoryTheory.Sum.inl_ _
      (ScalarPoint k) ⋙ Collage.inclRight (P := partMaps χ₂ hχ₂)))
        (coordinateMap_keptColourChains hb₁ hc₁ hc)).symm.trans (Category.assoc _ _ _))

/-- The operations of dg points of chains with coordinates. -/
theorem coordinateMap_dgOperations :
    dgPointsOverMap (coordinateMap hb₁) (coordinateMap_toAlgebras hb₁) ≫ pullback.fst _ _ ≫
      automorphicPoints.toOperation k H₂ X = pullback.fst _ _ ≫ elementOperation _ := by
  rw [dgPointsOverMap, pullback.lift_fst_assoc, Category.assoc, coordinateMap_toOperation]

include hc₁ hc hcb in
/-- The same on dg points. -/
theorem keptPointsMap_keptDatumDgPoints :
    keptPointsMap HeckeActionOperad.algebraEmbedding.{u + 1} (coordinateMap_dgOperations hb₁) ≫
      keptColourDgPoints χ₂ hχ₂ =
        keptDatumDgPoints (keptCoordinates χ₁ hχ₁ n) (keptCoordinates_hom χ₁ hχ₁ n) ≫
          dgPointsOverMap (globalCoordinateMap hb) (globalCoordinateMap_toAlgebras hb) := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) keptColourDgPoints_fst).trans
      (Eq.trans ?_ ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).symm.trans
        (Category.assoc _ _ _).symm)))
    refine Eq.trans ?_ ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).symm.trans
      (Category.assoc _ _ _))
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) (keptCoordinates_comp_globalCoordinateMap hb₁ hc₁ hc hb
      hcb)).symm.trans (Category.assoc _ _ _).symm)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.hom_ext ?_ ?_)).trans
      (Category.assoc _ _ _))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        ((pullback.lift_fst _ _ _).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans (pullback.lift_fst _ _ _))).symm))
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)))))
      exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans
          (Category.assoc _ _ _))))).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) keptColourDgPoints_snd).trans
      (Eq.trans ?_ ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).symm.trans
        (Category.assoc _ _ _).symm)))
    refine Eq.trans ?_ (pullback.lift_snd _ _ _).symm
    exact (pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)))

include hc₁ hc hcb in
/-- **Pullback to chains with coordinates commutes with the restriction to colours.** -/
theorem keepColours_comp_coordinateMap [CharZero k] :
    globalHeckeSheaves.keepColours χ₂ hχ₂ ≫ sheafFamily.pullback (coordinateMap hb₁)
        (coordinateMap_toOperation hb₁) (coordinateMap_toAlgebras hb₁) =
      correspondenceFamily.pullback (moduleFamilyProj k)
          (dgPointsOverMap (globalCoordinateMap hb) (globalCoordinateMap_toAlgebras hb))
          (globalCoordinateMap_operations hb) (pullback.lift_snd _ _ _) ≫
        globalDatumSheaves.keepColours (keptCoordinates χ₁ hχ₁ n)
          (keptCoordinates_hom χ₁ hχ₁ n) :=
  keep_comp_pullback HeckeActionOperad.algebraEmbedding (moduleFamilyProj k)
    (keptDatumDgPoints_operations _ _) (keptColourDgPoints_operations χ₂ hχ₂)
    (pullback.lift_snd _ _ _) (pullback.lift_snd _ _ _) (globalCoordinateMap_operations hb)
    (pullback.lift_snd _ _ _) (coordinateMap_dgOperations hb₁) (pullback.lift_snd _ _ _)
    (keptPointsMap_keptDatumDgPoints hb₁ hc₁ hc hb hcb)

end MainEquivalence

end
