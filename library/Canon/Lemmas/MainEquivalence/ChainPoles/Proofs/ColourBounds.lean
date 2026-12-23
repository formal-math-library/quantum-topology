import Canon.Lemmas.MainEquivalence.ChainPoles.Proofs.ChainPoleBounds
import Canon.Lemmas.MainEquivalence.Parabolic.DetectedPoles
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.ClassSupport

/-!
# The poles of chains at which a colour does not vanish

The sheaf of a colour on chains comes from their discs.  If it vanishes at the discs whose moves do
not have small poles, then it vanishes at the chains whose modifications do not.

## Main results

* `MainEquivalence.vanishesAt_labelsChainSheaf_iff`: vanishing at a chain and at its disc.
* `MainEquivalence.hasPolesLE_of_not_vanishesAt`: the poles of chains over fields.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral SSet
  LanglandsTheory LanglandsTheory.Hecke DerivedGeometry InfinityCat SatakeTheory.MainEquivalence
  SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel LanglandsStatement.HeckeActionOperad
open DerivedGeometry.Prestack (sheafClass)

namespace MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {n s : ℕ} {e : Fin (n + 1) → Fin s}
  {v₀ : partPoints (Limits.pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
  {hv₀ : IsCorrespondenceSection
    (Limits.pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (Limits.pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} n) v₀} {Y : (labelsActionFibre L e).obj}

/-- The sheaf of a colour vanishes at a chain if and only if it does so at its disc. -/
theorem vanishesAt_labelsChainSheaf_iff : VanishesAt (sheafClass (labelsChainSheaf hG e hv₀)) Y ↔
    VanishesAt (sheafClass (labelsDiscSheaf hL hv₀))
      ((labelsDiscChain hL hG n s).obj ((labelsChainColour hG e).obj Y)) := by
  rw [sheafClass_labelsChainSheaf, labelsSheaf_eq_pullback hL, ← Prestack.pullbackClass_sheafClass]
  exact (vanishesAt_pullbackClass_iff _).trans (vanishesAt_pullbackClass_iff _)

variable [IsAlgClosed k]

/-- **The poles of chains at which a colour does not vanish**: if the sheaf of the colour vanishes
at each disc over an algebraically closed field that has a move with a larger pole, then it vanishes
at each chain over a field whose modification has a larger pole. -/
theorem hasPolesLE_of_not_vanishesAt {ν : Fin (n + 1) → ℤ} {p : Fin s → ℤ}
    (hp : ∀ j, p j = ∑ i with e i = j, ν i) {m : ℕ} {c : Fin m → Fin m → H}
    (hc : FDComod.IsComatrix (k := k) c)
    (hS : ∀ {K : Type u} [Field K] [IsAlgClosed K] {a : (labelsDisc hL n).obj}
      (_ : (labelsDisc hL n).p.obj a ≃+* K), ¬ VanishesAt (sheafClass (labelsDiscSheaf hL hv₀)) a →
        ∀ p q, HasMovesLE hL ν (c p q) a)
    (hY : IsField ((labelsActionFibre L e).p.obj Y))
    (h : ¬ VanishesAt (sheafClass (labelsChainSheaf hG e hv₀)) Y)
    {v : (curveFibre X (hopfGroup k H) (lastPart (mapOperation (colourAction.{u + 1} n e)))).obj}
    {y : (sliceTotal (curveTransport X (hopfGroup k H)
      (toLastPart (mapOperation (colourAction.{u + 1} n e)))) v).obj}
    (hy : y.1 = (forgetCurveRoots L _).obj Y) :
    HasPolesLE (fun t ↦ p (stepLabel (reachedNode _) v t)) c
      (stepModification rfl (isLeastOverStart_reachedNode _).start_le y).off := by
  obtain ⟨_, b⟩ := y
  dsimp only at hy
  subst hy
  let := hY.toField
  let K := AlgebraicClosure ((labelsActionFibre L e).p.obj Y)
  let ι : (labelsActionFibre L e).p.obj Y ⟶ CommAlgCat.of k K :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k ((labelsActionFibre L e).p.obj Y) K)
  obtain ⟨Y', g, hg⟩ := (labelsActionFibre L e).exists_lift Y ι
  have e₀ := IsHomLift.codomain_eq (labelsActionFibre L e).p ι g
  let f : (labelsActionFibre L e).p.obj Y' ≃+* K :=
    (CommAlgCat.algEquivOfIso (eqToIso e₀)).toRingEquiv
  let f' : (labelsDisc hL n).p.obj ((labelsDiscChain hL hG n s).obj
      ((labelsChainColour hG e).obj Y')) ≃+* K :=
    (CommAlgCat.algEquivOfIso (eqToIso (((labelsDiscChain hL hG n s).w_obj _).trans
      (((labelsChainColour hG e).w_obj Y').trans e₀)))).toRingEquiv
  have : Nontrivial ((labelsActionFibre L e).p.obj Y') := f.symm.injective.nontrivial
  have hι : Function.Injective ((labelsActionFibre L e).p.map g).hom :=
    RingHom.injective (R := (labelsActionFibre L e).p.obj Y)
      ((labelsActionFibre L e).p.map g).hom.toRingHom
  have h' := (vanishesAt_labelsChainSheaf_iff hL hG).not.1 (mt (fun h' ↦ h'.of_hom g) h)
  let y : (sliceTotal (curveTransport X (hopfGroup k H)
    (toLastPart (mapOperation (colourAction.{u + 1} n e)))) v).obj := ⟨_, b⟩
  let y' : (sliceTotal (curveTransport X (hopfGroup k H)
    (toLastPart (mapOperation (colourAction.{u + 1} n e)))) v).obj :=
      ⟨(forgetCurveRoots L _).obj Y', b ≫ (curveTransport X (hopfGroup k H) _).map
        ((forgetCurveRoots L _).map g)⟩
  let φ : y ⟶ y' := ⟨(forgetCurveRoots L _).map g, rfl⟩
  have key : HasPolesLE (fun t ↦ p (stepLabel (reachedNode _) v t)) c
      (stepModification rfl (isLeastOverStart_reachedNode _).start_le y').off :=
    hasPolesLE_of_hasMovesLE hL hG f hp hc (hS f' h') rfl
  exact key.of_injective (m := stepModification rfl (isLeastOverStart_reachedNode _).start_le y)
    (m' := stepModification rfl (isLeastOverStart_reachedNode _).start_le y')
    (isPush_stepModification _ _ φ) hι

end MainEquivalence

end
