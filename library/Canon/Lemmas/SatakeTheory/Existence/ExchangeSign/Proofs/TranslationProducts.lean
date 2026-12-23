import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.TranslationCore
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Proofs.SectionClasses
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Proofs.SectionMoves

/-!
# Products of classes at translation chains

Let a section over two steps have bounded leaves, a half-twisted start and a universal value at the
output.  At a point with a chain under the translation chain of cocharacters `l` with sum `ν`, over
a point under the translation point of `ν`, its move to the output is slot injective in the
degrees of total `-⟨2ρ, ν⟩`: products of classes of these degrees do not vanish.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Lemma 5.3.6; Mirković and Vilonen (2007), Lemma 4.4.

## Main result

* `SatakeTheory.isSlotInjective_move_of_translation_of_bound`: the injectivity.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory SSet DerivedGeometry DerivedGeometry.Koszul InfinityCat
  ClassicalLanglands LanglandsStatement CommDGAlgCat LanglandsSpectral
  LanglandsStatement.FactorisationOperation LanglandsTheory LanglandsTheory.UnitAssociative
open DerivedGeometry.ClassicalPrestack (classicalPointAt)
open LanglandsTheory.Translations (stepsOperation translationPoint translationChain translationHom
  isHecke_outputPart)
open LanglandsTheory.Hecke (outputPart toOutputPart RootedFibre forgetObj)

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (T : HopfAlgebra.BorelTorus k H Λ)
  {s : partPoints (spaceOperations k H X) pairSteps.{u + 1} ⟶ moduleFamily k}
  (hs : IsCorrespondenceSection (spaceOperations k H X) (spaceAlgebras k H X) (moduleFamilyProj k)
    pairSteps.{u + 1} s)

set_option maxHeartbeats 800000 in
/-- **The move of a section at a translation chain is slot injective in degree `-⟨2ρ, ν⟩`.** -/
theorem isSlotInjective_move_of_translation_of_bound (hH : HopfAlgebra.IsReductive k H)
    (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase.{u} k H X)))
    (hbound : HasLeafBound T hs)
    (hu : IsUniversalValue hs
      (pushHom (π := FactorisationOperad.toFinPtd.{u + 1}) (σ := pairSteps.{u + 1}) (0 : Fin 1))
      (𝟙 _))
    (hhalf : IsHalfTwisted ((localHeckeSheaves k H X).δ 1 ⟨pairSteps.{u + 1}, s, hs⟩))
    {R : CommAlgCat.{u} k} [IsDomain R] [Algebra.FiniteType k R] (hdim : ringKrullDim R ≤ 1)
    {x : testScheme R ⟶ X}
    {ϖ : discRing ((Translations.offNode (isHecke_outputPart 1)).disc fun _ => x).tuple}
    {v : (PuncturedDiscData.functionsFunctor.obj
      ((Translations.offNode (isHecke_outputPart 1)).disc fun _ => x) : Type u)ˣ}
    (hgen : ∀ i,
      pointDiscIdeal ((Translations.offNode (isHecke_outputPart 1)).disc fun _ => x).tuple i =
        Ideal.span {ϖ})
    (hv : v.val = (toPuncturedAt
      ((Translations.offNode (isHecke_outputPart 1)).disc fun _ => x).tuple
      ((Translations.offNode (isHecke_outputPart 1)).disc fun _ => x).puncturedLabels).hom ϖ)
    {ν : Λ →+ ℤ} (hν : T.IsDominant ν) {l : Fin 2 → (Λ →+ ℤ)} (hl : ∑ a, l a = ν)
    (w : RootedFibre k H X (outputPart (stepsOperation.{u} 1)))
    (hw : forgetObj w = translationPoint T v ν)
    {B : {R : CommDGAlgCat.{u} k // IsSemifree R}} (hB : IsFieldAlgebra B)
    (c z : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
    (hc : (spaceOperations k H X).app _ c = ComposableArrows.mk₀
      ((SubOperation.toOperation pairSteps).obj (partAtLevel FactorisationOperad.toFinPtd _
        (i := 0) (l := 0) (j := (1 : Fin 2)) le_rfl (Fin.zero_le _) (0 : Fin 1))))
    (wc : SSet.Edge c z) (hwc : algebrasOf wc.edge = (DGAlgebra k).σ 0 (algebraVertex B))
    {C Z : RootedChainPoint.{u, u + 1} k H X} (n : C ⟶ Z)
    (hn : chainsOf wc.edge = ComposableArrows.mk₁ n)
    (hn' : Hecke.IsMapOver (RootedChainPoint.toBase k H X) (toOutputPart (stepsOperation 1)) n)
    (φz : w.1 ⟶ Z) (φc : (translationChain T v l).1 ⟶ C.chain)
    (hφc : translationHom T v l hl ≫
        eqToHom ((congrArg Subtype.val hw).symm) ≫ (RootedChainPoint.Hom.chain φz :) =
      φc ≫ (RootedChainPoint.Hom.chain n :)) :
    ∀ i e, ∑ a, e a = -(ν T.twoRho) →
      IsSlotInjective (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1)
        (0 : Fin 1) c hc).map s)) i e := by
  intro i e he
  refine isSlotInjective_move_of_values (exists_isHomLift_of_leftFibrations hL)
    (@existsUnique_factor_of_leftFibrations _ _ _ _ _ hL) (isPullback_localChains k H X)
    (leftFibrations_localPoints hL) hs hu ⟨(0 : Fin 2), rfl⟩ hB c z wc.edge hwc wc.src_eq
    wc.tgt_eq ?_ hc ?_ i e he
  · obtain ⟨hC, hZ, hA, hmap⟩ := hn'
    refine (congrArg (fun m => m.app (op ⦋1⦌)
      ((pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k)).app _ wc.edge))
      (show automorphicPoints.toChains k H X ≫
          smallNerveMap (RootedChainPoint.toBase k H X ⋙ CategoryTheory.Prod.fst _ _) = _ by
        simpa using congrArg (· ≫ CartesianMonoidalCategory.fst _ _)
          (isPullback_localChains k H X).w)).symm.trans ?_
    refine (congrArg (· ⋙ RootedChainPoint.toBase k H X ⋙ CategoryTheory.Prod.fst _ _) hn).trans ?_
    exact ComposableArrows.ext₁ hC hZ (congrArg Prod.fst hmap)
  intro m n' d xT θ hx hθ hθp hd zc yb ε hzc hyb hε hchain Tr hTr p p₁ o hp ho u huu
  subst hx
  obtain ⟨θe, hθe⟩ := exists_edgeArrow _ ε
  have hc' := hn.symm.trans (hchain θe hθe)
  have hZ : Z = (classicalPointAt yb).1 :=
    congrArg (fun F : ComposableArrows (RootedChainPoint.{u, u + 1} k H X) 1 => F.obj 1) hc'
  let gy : w ⟶ classicalPointAt yb := ⟨φz ≫ eqToHom hZ,
    isHomLift_id_of_forall_eq_id eq_id_outputPart _⟩
  obtain ⟨ψ, hψ⟩ := exists_translationArrow T _ hl hw gy θe n φz φc hφc hZ rfl hc'
  refine (injective_classes_of_translations T hs (exists_isHomLift_of_leftFibrations hL)
    (@existsUnique_factor_of_leftFibrations _ _ _ _ _ hL) (leftFibrations_localPoints hL) hH
    hbound hhalf hdim hgen hv hν (fun _ : Fin 1 => l) (fun _ => hl)
    (fun a b _ => Subsingleton.elim a b) w hw d hd θ hθ hθp hB hyb gy (z := fun _ => zc)
    (fun _ => hzc) (fun _ => ε) (fun _ => hε) (fun _ => θe) (fun _ => hθe) (fun _ => ψ)
    (fun _ => hψ) (fun _ => Tr) (fun _ => hTr) (p := fun _ => p) (p₁ := fun _ => p₁) (o := o)
    (fun _ => hp) (fun _ => ho)).1 (0 : Fin 1) (huu.trans ?_)
  exact ((congrArg _ (map_zero _)).trans (map_zero _)).symm

end SatakeTheory

end
