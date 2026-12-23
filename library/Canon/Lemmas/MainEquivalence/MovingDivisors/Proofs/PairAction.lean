import Canon.Lemmas.MainEquivalence.Hecke.Proofs.BasedAction
import Canon.Lemmas.MainEquivalence.MovingDivisors.PastedSquares
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PairsAsChains
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.GerbePairs
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.ActedChains

/-!
# Hecke colours on pairs of bundles over an affine scheme

Let labelled points of a curve be given over an affine scheme `S`.  Over `S` a Hecke colour acts by
a functor with a kernel on the pairs of bundles with roots that agree off these points: the inverse
image of the sheaf of the colour on the chains of its action.

## Main definitions

* `SatakeTheory.MainEquivalence.overTuples`: bundles over `S` with the labelled points.
* `SatakeTheory.MainEquivalence.chainStart`, `SatakeTheory.MainEquivalence.chainFinish`: the bundles of
  the chain of a pair.

## Main results

* `SatakeTheory.MainEquivalence.isPointEquivalence_chainFinish`: pairs over `S` are the chains whose
  last bundle is one over `S`.
* `SatakeTheory.MainEquivalence.nonempty_pairAction_iso`: the action over `S`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  ClassicalLanglands LanglandsStatement MainEquivalence LanglandsSpectral LanglandsTheory.Hecke
  SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.MainEquivalence

section Base

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {H : Type u} [CommRing H]
  [HopfAlgebra k H] (L : StackLine (bunStack X (hopfGroup k H))) (S : CommAlgCat.{u} k)

/-- A root of a bundle over an affine scheme as a root of the bundle with a point of the scheme. -/
def overPairs : (squareRootGerbe (lineOver L S)).toBasedCategory ⥤ᵇ
    ((squareRootGerbe L).prod (affineBase S)).toBasedCategory :=
  CoarseFunctor.gerbePair (p := (bunStack X (hopfGroup k H)).toFinal) (y := (affineBase S).toFinal)
    (w := (squareRootGerbe L).toFinal) (BasedFunctor.id _) (𝟙 _) (StackLine.Iso.refl _)

/-- These are the same. -/
theorem isPointEquivalence_overPairs : IsPointEquivalence (overPairs L S) := by
  have h₁ : (BasedFunctor.id (squareRootGerbe L).toBasedCategory).toFunctor.Full :=
    inferInstanceAs (𝟭 _).Full
  have h₂ : (BasedFunctor.id (squareRootGerbe L).toBasedCategory).toFunctor.Faithful :=
    inferInstanceAs (𝟭 _).Faithful
  have : (overPairs L S).toFunctor.Full := CoarseFunctor.full_gerbePair _ _ _
  have : (overPairs L S).toFunctor.Faithful := CoarseFunctor.faithful_gerbePair _ _ _
  refine .of_full_faithful fun b => ?_
  obtain ⟨P, ⟨φ⟩⟩ := CoarseFunctor.exists_hom_gerbePair (b := b) (BasedFunctor.id _) (𝟙 _)
    (StackLine.Iso.refl (lineOver L S)) ⟨b.fst, ⟨𝟙 b.fst⟩⟩
  exact CoarseFunctor.exists_hom_over_id (overPairs L S) φ

variable {S} {s : ℕ} (z : Fin s → ((algSpec (.of k)).obj (op S) ⟶ X))

/-- **Bundles over an affine scheme with labelled points** of the curve over this scheme. -/
abbrev overTuples : (squareRootGerbe (lineOver L S)).toBasedCategory ⥤ᵇ
    (rootedTuples L s).toBasedCategory :=
  (overPairs L S).comp (prodSecondMap _ (pointsOver fun i : ULift.{u} (Fin s) => z i.down))

variable {G U : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {v : U ⟶ X}

/-- The point of the scheme under a bundle on a part of the curve. -/
def partialBase : (partialBundles p G).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory where
  obj B := ⟨B.algebra, B.base⟩
  map m := ⟨m.map, m.base_map⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  w := rfl

/-- The point under the restriction of a bundle. -/
def restrictBundlesBase : (restrictBundles p G v).comp partialBase ⟶ fiberProductSnd _ _ where
  app P := ⟨P.iso.hom, (Category.assoc _ _ _).trans ((congrArg (P.snd.2 ≫ ·)
    P.iso.inv_hom_id).trans (Category.comp_id _))⟩
  naturality P Q m := CategoryOfElements.ext _ _ _ m.w
  isHomLift' P := by
    have := P.isHomLift
    exact IsHomLift.of_fac' _ _ _ rfl P.base_eq
      (IsHomLift.fac' (base k).p (𝟙 ((bunStack X G).p.obj P.fst)) P.iso.hom)

/-- The points under two bundles that agree on a part. -/
def pairsBase : (fiberProductFst (restrictRoots L p v) (restrictRoots L p v)).comp
      ((squareRootGerbeProj _).comp (fiberProductSnd _ _)) ⟶
    (fiberProductSnd _ _).comp ((squareRootGerbeProj _).comp (fiberProductSnd _ _)) :=
  BasedCategory.whiskerLeft _ (BasedCategory.whiskerLeft _
      (CoarseFunctor.invTransformation restrictBundlesBase)) ≫
    BasedCategory.whiskerRight (pairTransformation (restrictRoots L p v) (restrictRoots L p v))
      partialBase ≫
    BasedCategory.whiskerLeft _ (BasedCategory.whiskerLeft _ restrictBundlesBase)

end Base

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] {L : StackLine (bunStack X (hopfGroup k H))}
  {S : CommAlgCat.{u} k} {U : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {v : U ⟶ X}

section Pairs

variable {ι : Type u} [Fintype ι] {ρ : ModuleOperation.{u + 1}} {l : ι → Fin ρ.tgt.size}
  {z : Fin ρ.tgt.size → ((algSpec (.of k)).obj (op S) ⟶ X)}
  (d : graphsComplement (fun i => z (l i)) ⟶ U)
  (hd : d ≫ lift v p = graphsComplementι fun i => z (l i))

/-- The second bundle of a pair with its root. -/
def labelledPairsSecond : (labelledPairs L d hd).comp ((fiberProductFst _ _).comp
      ((fiberProductFst _ _).comp (fiberProductSnd _ _))) ⟶
    (fiberProductSnd (restrictRoots L p v) (restrictRoots L p v)).comp (rootOver L) :=
  pairLiftSnd (p := heckeModified X (hopfGroup k H) ι) (q := squareRootGerbeProj L)
    ((forgetRoots L p v).comp (partModifications (hopfGroup k H) d hd))
    ((fiberProductSnd _ _).comp (rootOver L)) (BasedCategory.whiskerLeft (forgetRoots L p v)
      (partModificationsModified (hopfGroup k H) d hd))

/-- The points under the second bundle of a pair. -/
def labelledPairsPoints : (labelledPairs L d hd).comp (fiberProductSnd _ _) ⟶
    (fiberProductSnd _ _).comp ((squareRootGerbeProj _).comp ((fiberProductSnd _ _).comp
      (pointsOver fun i : ULift.{u} (Fin _) => z i.down))) :=
  BasedCategory.whiskerRight (pairsBase L) (pointsOver fun i : ULift.{u} (Fin _) => z i.down)

/-- The second bundle of a pair, with its root and the points. -/
def labelledPairsFinish : (labelledPairs L d hd).comp (targetFinish l L) ⟶
    (fiberProductSnd _ _).comp (overTuples L z) :=
  prodLiftMap (labelledPairsSecond d hd) (labelledPairsPoints d hd)

omit [IsSmoothProjectiveCurve X.hom] in
variable (L z) in
/-- Bundles with labelled points over an affine scheme are a base change. -/
theorem isPointEquivalence_overTuples : IsPointEquivalence (pairLift
    (p := fiberProductSnd (squareRootGerbe L).toFinal
      (pointsStack X (ULift.{u} (Fin ρ.tgt.size))).toFinal)
    (q := pointsOver fun i : ULift.{u} (Fin ρ.tgt.size) => z i.down) (overTuples L z)
    ((squareRootGerbeProj (lineOver L S)).comp (fiberProductSnd _ _)) (𝟙 _)) :=
  (isPointEquivalence_overPairs L S).comp (isPointEquivalence_prodMapSnd _)

variable {j : graphsComplement (fun i => z (l i)) ≅ U}
  (hj : j.hom ≫ lift v p = graphsComplementι fun i => z (l i))

/-- **Pairs over an affine scheme** are the modifications of their second bundles. -/
theorem isPointEquivalence_labelledPairsFinish : IsPointEquivalence
    (pairLift (labelledPairs L j.hom hj) (fiberProductSnd _ _) (labelledPairsFinish j.hom hj)) :=
  (isPointEquivalence_overTuples L z).of_paste ((isPointEquivalence_labelledPairsOver L j
    hj).pairLift_of_hom (pairsBase L)) fun _ => (Category.comp_id _).trans (Category.id_comp _).symm

variable [IsAlgClosed k] (h : IsStep l) {c : (rootedPairsOff L p v).toBasedCategory ⥤ᵇ
  (rootedCurveFibre L ρ).toBasedCategory} (α : labelledPairs L d hd ⟶ c.comp (chainRoots L h))

/-- The first bundle of the chain of a pair. -/
def chainStart : c.comp (cutTuple L (GlobalCut.start ρ)) ⟶
    (fiberProductFst _ _).comp (overTuples L z) :=
  BasedCategory.whiskerRight (CoarseFunctor.invTransformation α) (targetStart l L)

/-- The last bundle of the chain of a pair. -/
def chainFinish : c.comp (cutTuple L (finish ρ)) ⟶ (fiberProductSnd _ _).comp (overTuples L z) :=
  BasedCategory.whiskerRight (CoarseFunctor.invTransformation α) (targetFinish l L) ≫
    labelledPairsFinish d hd

/-- **Pairs over an affine scheme** are the chains whose last bundle is one over this scheme. -/
theorem isPointEquivalence_chainFinish
    (α : labelledPairs L j.hom hj ⟶ c.comp (chainRoots L h)) :
    IsPointEquivalence (pairLift c (fiberProductSnd _ _) (chainFinish j.hom hj h α)) :=
  ((CoarseFunctor.isPointEquivalence_chainRoots L h).fiberProductMapFst (targetFinish l L)
    (overTuples L z)).of_comp_hom (isPointEquivalence_labelledPairsFinish hj)
      (CoarseFunctor.invTransformation (CoarseFunctor.pairLiftMapFst α
        (labelledPairsFinish j.hom hj)))

end Pairs

section Action

open DerivedGeometry InfinityCat SSet LanglandsTheory LanglandsStatement.HeckeActionOperad Simplicial
  SatakeTheory.Tori Limits

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] {χ : RatioFamily.{u, u + 1} L}
  {hχ : IsDetRatio χ} (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {n s : ℕ}
  {e : Fin (n + 1) → Fin s} {z : Fin s → ((algSpec (.of k)).obj (op S) ⟶ X)}

/-- **The action of a Hecke colour over an affine scheme** has the kernel of the colour. -/
theorem nonempty_pairAction_iso
    {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
    (hv₀ : IsCorrespondenceSection
      (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X)
      (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
      (colourChain.{u} n) v₀)
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
    (hU : ∀ (σ : ComposableArrows HeckeActionOperad.{u + 1} 1)
      (c : Fin (HeckeActionOperad.toFinPtd.obj (σ.obj 1)).card),
      Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
        (operationTransport (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG)
          (existsUnique_factor_of_leftFibrations hG)
          ((SubOperation.toOperation σ).map (pushHom c)))))
    {c₀ : (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm (heckeObject n).points) :
      SSet.{u + 1}) _⦋0⦌} (hc₀ : c₀.1.1 = ⟨_, v₀, hv₀⟩) {D : SSet.{u + 1}} [Quasicategory D]
    {M N : D ⟶ halfTwistedProd L (pointsStack X (ULift.{u} (Fin s)))}
    (h : IsAction χ hχ e (SSet.const c₀ : D ⟶ _) (M ≫ crystalsToFibre hG s)
      (N ≫ crystalsToFibre hG s))
    {d : graphsComplement (fun i => z (actionLabels.{u} e i)) ≅ U}
    (hd : d.hom ≫ lift v p = graphsComplementι fun i => z (actionLabels.{u} e i))
    {c : (rootedPairsOff L p v).toBasedCategory ⥤ᵇ (labelsActionFibre L e).toBasedCategory}
    (α : labelledPairs L d.hom hd ⟶ c.comp (chainRoots L (isStep_colourAction.{u} e)))
    {Φ : sheafColours (squareRootGerbe (lineOver L S)).deRham ⥤
      sheafColours (squareRootGerbe (lineOver L S)).deRham}
    (hΦ : HasKernel (deRhamMap (fiberProductFst (restrictRoots L p v) (restrictRoots L p v)))
      (deRhamMap (fiberProductSnd (restrictRoots L p v) (restrictRoots L p v)))
      ((colourPullback (deRhamMap c)).obj
        ((toSheafColours _).obj (hoObj (labelsChainSheaf hG e hv₀)))) Φ) :
    Nonempty (((hoFunctor.map N).toFunctor ⋙ tupleColours L s) ⋙
        colourPullback (deRhamMap (overTuples L z)) ≅
      (((hoFunctor.map M).toFunctor ⋙ tupleColours L s) ⋙
        colourPullback (deRhamMap (overTuples L z))) ⋙ Φ) :=
  nonempty_basedAction_iso hG hv₀ hL hA hU hc₀ h (chainStart d.hom hd _ α)
    (isPointEquivalence_chainFinish hd _ α) hΦ

end Action

end SatakeTheory.MainEquivalence

end
