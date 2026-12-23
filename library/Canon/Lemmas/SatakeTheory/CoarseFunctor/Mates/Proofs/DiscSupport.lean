import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.ColourSupport
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.InjectiveTriplesUnit
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.HeckeDiscs
import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.DisjointTransport

/-!
# The support of the unit colour on discs

The value of a Satake functor at the trivial representations has no values off the unit of the
Grassmannian.  On the chains over the Hecke map its D-module on discs therefore vanishes where the
modification is not trivial.

## Main results

* `SatakeTheory.CoarseFunctor.homologyVanishes_discSheaf_of_offUnit`: the statement for a colour whose
  restriction to the Grassmannian vanishes off the unit;
* `SatakeTheory.CoarseFunctor.homologyVanishes_discSheaf`: the case of a Satake functor.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits ClassicalLanglands SSet
  InfinityCat LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke DerivedGeometry
  SatakeTheory.Tori
open DerivedGeometry.ClassicalPrestack (deRhamMap classicalPointAt)
open DerivedGeometry.Prestack (valueTuple underlyingPullback dgPointsMap valueTuple_pullback)

namespace SatakeTheory.CoarseFunctor

section Chains

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

/-- The chain of a point of the space of discs is the one it lives over. -/
theorem colourSpaceChain_discPoint
    (y : (Prestack.dgPoints (discFibre hL).deRham : SSet.{u + 1}) _⦋0⦌) :
    colourSpaceChain ((colourSpacePart k H X).app _
      ((SatakeTheory.LocalHecke.localSpaceIso hL _).hom.app _ y)) = (classicalPointAt y).1 := by
  have h := fibreSpaceIso_hom_chains (exists_isHomLift_of_leftFibrations hL)
    (existsUnique_factor_of_leftFibrations hL) (isPullback_localChains k H X)
    (leftFibrations_localPoints hL) (LocalHecke.colourIdentity
      (FactorisationOperad.single.{u + 1} (heckeColour 0)) (0 : Fin 1))
  have h' : (SatakeTheory.LocalHecke.localSpaceIso hL _).hom ≫ colourSpacePart k H X ≫
      colourSpacePoints k H X 0 ≫ pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toChains k H X = _ :=
    (congrArg (_ ≫ ·) (pullback.lift_snd_assoc _ _ _ _)).trans h
  exact congrArg (fun c : ComposableArrows (RootedChainPoint.{u, u + 1} k H X) 0 => c.obj 0)
    (ConcreteCategory.congr_hom (NatTrans.congr_app h' (op ⦋0⦌)) y)

end Chains

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} 0) v₀)

/-- **The D-module of a colour on discs vanishes where the modification is not trivial** when its
restriction to the Grassmannian vanishes off the unit. -/
theorem homologyVanishes_discSheaf_of_offUnit (hH : HopfAlgebra.IsReductive k H)
    (hU : ∀ y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
        SSet.{u + 1}) _⦋0⦌, classicalPointAt y ∈
          Kashiwara.avoiding _ (UnitLocus.unitLocus k H X 0) → ∀ (j : ℤ) a,
        ((valueTuple _ (grassmannianRestriction ⟨_, v₀, hv₀⟩ rfl) y).obj a
          ).toDGModule.HomologyVanishes j)
    (y) (hy : classicalPointAt y ∈ Kashiwara.avoiding _ (trivialLocus χ hχ 0 hG)) (i : ℤ) (a) :
    ((valueTuple _ ((underlyingPullback (deRhamMap (heckeDisc hG hL))).app _
      (discSheaf hL hv₀)) y).obj a).toDGModule.HomologyVanishes i := by
  revert a
  rw [valueTuple_pullback, ← Prestack.tupleOf_sectionMap, sectionMap_discSheaf]
  obtain ⟨A, hA, hAop⟩ := exists_eq_left_of_acted χ hχ 0 hG (classicalPointAt y)
  obtain ⟨m₀, hm₀, -⟩ := natOver_heckeDisc hG hL
  let c := classicalPointAt y
  let B : RootedColourChain.{u, u + 1} k H X :=
    ⟨LanglandsTheory.colourIdentity 0, ((heckeDisc hG hL).obj c).1, ((heckeDisc hG hL).obj c).2⟩
  obtain ⟨x, hx⟩ := exists_crossChain χ hχ (B := B) (m₀ c) hA rfl
  refine homologyVanishes_of_grassmannianRestriction hH hv₀ _ i fun z m e hm => ?_
  unfold ValueVanishes
  rw [tupleOf_sectionValue]
  refine hU z (fun b g hb hmem => ?_) i
  have hP : B.point = colourSpaceChain ((colourSpacePart k H X).app _
      ((SatakeTheory.LocalHecke.localSpaceIso hL _).hom.app _
        ((dgPointsMap (deRhamMap (heckeDisc hG hL))).app _ y))) :=
    ((colourSpaceChain_discPoint hL _).trans (congrArg Subtype.val
      (classicalPointAt_dgPointsMap (heckeDisc hG hL) y))).symm
  have key : ∀ {P P' Q : RootedChainPoint.{u, u + 1} k H X} (_ : P = P') (m : P' ⟶ Q)
      (h : P'.chain.operation = Q.chain.operation) (_ : m.chain.operation = eqToHom h),
      ∃ (f : P ⟶ Q) (h' : P.chain.operation = Q.chain.operation),
        f.chain.operation = eqToHom h' := by
    rintro P _ Q rfl m h hm
    exact ⟨m, h, hm⟩
  obtain ⟨f, hf, hfop⟩ := key hP m e hm
  have hnt : Nontrivial b.obj.point.chain.algebra := hb
  have hm₁ : HEq ((HeckeChain.toBase χ hχ).map (m₀ c)).1 (toColourOperation.{u} 0) := by
    obtain ⟨h₁, h₂, _, h₃⟩ := hm₀ c
    have hk : ∀ {p q p' q' : Operation HeckeActionOperad.toFinPtd.{u + 1}} (h : p' = p)
        (h' : q = q') (o : p ⟶ q), HEq (eqToHom h ≫ o ≫ eqToHom h') o := by
      rintro p q _ _ rfl rfl o
      simp
    exact (heq_of_eq (congrArg Prod.fst h₃)).trans (hk h₁ h₂.symm (toColourOperation.{u} 0))
  refine not_isTrivialModification 0 hy hA hAop x rfl (hx.symm.trans hm₁)
    (f ≫ (RootedGrassmannianPoint.toRooted k H X 0).map g)
    (hf.trans ((classicalPointAt z).obj.operation_eq.trans b.obj.operation_eq.symm)) ?_ hnt hmem
  show f.chain.operation ≫ g.hom.hom.chain.operation = _
  rw [hfop, g.hom.operation_eq]
  exact eqToHom_trans _ _

/-- **The value of a Satake functor at the trivial representations has no D-module on discs where
the modification is not trivial.** -/
theorem homologyVanishes_discSheaf {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] {P : HopfAlgebra.BorelTorus k H Λ} {BG : Prestack k}
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hH : HopfAlgebra.IsReductive k H) (hS : UnitAssociative.HasUnitValues P S)
    (hv : (S.app _ ((unitRepresentations X BG).app (op ⦋0⦌)
      (colourChain.{u} 0))).1 = ⟨_, v₀, hv₀⟩)
    (y) (hy : classicalPointAt y ∈ Kashiwara.avoiding _ (trivialLocus χ hχ 0 hG)) (i : ℤ) (a) :
    ((valueTuple _ ((underlyingPullback (deRhamMap (heckeDisc hG hL))).app _
      (discSheaf hL hv₀)) y).obj a).toDGModule.HomologyVanishes i :=
  homologyVanishes_discSheaf_of_offUnit hG hL hv₀ hH (fun y hy j =>
    UnitAssociative.forall_homologyVanishes_offUnit_colour hS hH
      (UnitAssociative.hasInjectiveTriples_of_hasUnitValues hS hH) hv₀ hv y hy j) y hy i a

end SatakeTheory.CoarseFunctor
