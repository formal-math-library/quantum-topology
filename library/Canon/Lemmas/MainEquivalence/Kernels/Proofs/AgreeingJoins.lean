import Canon.Lemmas.MainEquivalence.Kernels.Proofs.AgreeingArrows
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.IsomorphicArrows
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.JointSquare
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.JoinedArrows
import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.AgreeingSteps
import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.AttachedSteps
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.PointCrystals

/-!
# The crystal of a join where a colour acts trivially

Two colours act in turn and are joined to one.  Where one of them acts by trivial chains, the
universal arrow to the crystal of the join is an isomorphism, provided that the crystal of this
colour vanishes off the trivial chains.

## Main results

* `SatakeTheory.MainEquivalence.mem_agreeing_of_input`: bundles agree where a step is trivial.
* `SatakeTheory.MainEquivalence.isIso_map_joint`: universal arrows to joins are isomorphisms there.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands SSet LanglandsStatement
  LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke LanglandsStatement.FactorisationOperation
  LanglandsStatement.HeckeActionOperad SatakeTheory.HeckeKernel Simplicial
open SatakeTheory.LocalHecke
open DerivedGeometry.ClassicalPrestack (deRhamMap restrictPointsι restrictPointsLift)
open DerivedGeometry.Prestack (pullbackClass sheafClass QCoh IsUniversallyLeftAdjointable)
open SatakeTheory.OneLabel (ZeroOver)
open LanglandsTheory.Kashiwara (avoiding)

namespace SatakeTheory.MainEquivalence

/-- The pairs of cuts that both come after an input, or both before it. -/
abbrev cutsAlike {ρ : FactorisationOperation.{u + 1}} (a : Fin ρ.src.index.card) :
    Set (ChainNode ρ × ChainNode ρ) := {p | a ∈ p.1.inputs ↔ a ∈ p.2.inputs}

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

section Cuts

variable {ρ : FactorisationOperation.{u + 1}} {a b : Fin ρ.src.index.card}

omit [CharZero k] in
/-- The bundles of a chain of two steps agree before and after one of them when the chain by which
it acts is trivial. -/
theorem mem_agreeing_of_input
    (hab : FactorisationOperation.Precedes ρ a b ∨ FactorisationOperation.Precedes ρ b a)
    (hh : ∀ x, x = a ∨ x = b) (hb : (ρ.src.colour b).isHecke = true)
    (hr : InfinityCat.positionMap FactorisationOperad.toFinPtd ρ.hom b = some ρ.root)
    {w : (localFibre hL ρ).obj}
    (hw : (localTransport hL (toInputIdentity hr)).obj w ∈ agreeing hL Set.univ) :
    w ∈ agreeing hL (cutsAlike a) := fun _ e =>
  cutsExtend_of_transport hL hab (fun x _ => hh x) (D := inputRun ⟨hb, hr⟩) rfl
    (exists_isComap_toInputIdentity hr rfl) hw e

end Cuts

variable [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H) {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  [InnerFibration (automorphicFamily.proj k H X)]
  {Y : FactorisationOperad.{u + 1}} {t s : ℕ} {f : Y ⟶ (heckeObject.{u + 1} t).points}
  {e : Fin (t + 1) → Fin s}
  (h : ∀ a, InfinityCat.positionMap FactorisationOperad.toFinPtd f a = some (0 : Fin 1))
  {ψ : (rootedCurveFibre L (jointAction f e)).toBasedCategory ⥤ᵇ (joinDisc hL f).toBasedCategory}
  (hψ : IsJointDisc hG hL f e ψ) {x y : TwistedHo k H X} {θ : x ⟶ y}
  (hθ : (twistedIndex k H X).IsStronglyCocartesian f θ) (hx : (twistedIndex k H X).obj x = Y)
  (hy : (twistedIndex k H X).obj y = (heckeObject t).points) {a b : Fin Y.index.card}

include hH hψ hθ in
/-- **The universal arrow to the crystal of a join is an isomorphism where one of two colours acts
by trivial chains**, if the crystal of this colour vanishes off these. -/
theorem isIso_map_joint
    (hne : a ≠ b) (hh : ∀ x, x = a ∨ x = b) (ha : (Y.colour a).isHecke = true)
    (hb : (Y.colour b).isHecke = true)
    {D : (QCoh (localFibre hL (colourIdentity Y b)).deRham : SSet.{u + 1}) _⦋0⦌}
    (hD : sheafClass D = pullbackClass (chainsIso hL (colourIdentity Y b)).hom
      (crystalClass hL hx b)) (hz : ZeroOver (avoiding _ (agreeing hL Set.univ)) (hoObj D))
    {M : sheafColours (rootedCurveFibre L (jointAction f e)).deRham}
    {N : sheafColours (labelsActionFibre L e).deRham}
    {η : M ⟶ (colourPullback (deRhamMap (rootedCurveTransport L (toJoinAction f e)))).obj N}
    (hη : (colourPullback (deRhamMap (rootedCurveTransport L
      (toJoinAction f e)))).IsUniversalArrowTo η)
    (hM : toSkeleton M = ∏ a, pullbackClass
      (deRhamMap (ψ.comp (localTransport hL (toInputIdentity (h a)))))
        (pullbackClass (chainsIso hL (colourIdentity Y a)).hom (crystalClass hL hx a)))
    {W : ClassicalPrestack k}
    {T : W.toBasedCategory ⥤ᵇ (rootedCurveFibre L (jointAction f e)).toBasedCategory}
    (hT : ∀ w, (localTransport hL (toInputIdentity (h b))).obj (ψ.obj (T.obj w)) ∈
      agreeing hL Set.univ) : IsIso ((colourPullback (deRhamMap T)).map η) := by
  have : InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) :=
    (isCoCartesianFibration_localHeckeSheaves (X := X) hH).1
  have := hθ.toIsHomLift
  have hy := IsHomLift.codomain_eq (twistedIndex k H X) f θ
  obtain ⟨K, J, ζ, hζ, hK₀, hJ₀, hK, hJ⟩ :=
    _root_.MainEquivalence.exists_isUniversalArrowTo_of_isStronglyCocartesian hL hH h hθ hx hy
  have hab : FactorisationOperation.Precedes ⟨Y, (heckeObject t).points, f, (0 : Fin 1)⟩ a b ∨
      FactorisationOperation.Precedes ⟨Y, (heckeObject t).points, f, (0 : Fin 1)⟩ b a :=
    (f.before_total (0 : Fin 1) (0 : Fin (t + 1)) a b ⟨ha, h a, (0 : Fin _), trivial⟩
      ⟨hb, h b, (0 : Fin _), trivial⟩ hne).imp (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  obtain ⟨θ, hθ⟩ := exists_joinPair hH hG hL f e (not_isKeptPosition_join h hne) hψ
  have hu := isUniversallyLeftAdjointable_toOutputIdentity hL hH f (0 : Fin 1)
  have hz' : ZeroOver (avoiding _ (agreeing hL (cutsAlike a))) (hoObj K) :=
    OneLabel.mem_zeroCrystals_iff.1 (mem_zeroCrystals_of_sheafClass_eq_mul
      (localTransport hL (toInputIdentity (h b))) (fun g => mem_agreeing_of_hom hL g)
      (cutOut_agreeing hL Set.univ) (fun w hw => mem_agreeing_of_input hL hab hh hb (h b) hw) hz
      (hK.trans ((Finset.mul_prod_erase _ _ (Finset.mem_univ b)).symm.trans
        (congrArg (· * _) ((congrArg _ hD.symm).trans (Prestack.pullbackClass_sheafClass _ _))))))
  let ρ : FactorisationOperation.{u + 1} := ⟨Y, (heckeObject t).points, f, (0 : Fin 1)⟩
  have hl : Function.Surjective (FactorisationOperation.labelMap
      (toOutputIdentity (0 : Fin 1) f)) := fun j => ⟨j, labelMap_toOutputPart ρ j⟩
  have hi := isIso_map_agreeingι hH (R := cutsAlike a) hu (inputsBelow_toOutputPart ρ).ge hl rfl
    (fun c => ?_) hK₀ hz' hJ₀ hζ
  · refine isIso_map_of_pairLift hθ hu ((isUniversalArrowTo_colourPullback_iff _ ζ).2 hζ) hη ?_ ?_
    · refine hM.trans (Eq.symm ((congrArg (pullbackClass (deRhamMap ψ)) hK).trans
        ((map_prod _ _ _).trans (Finset.prod_congr rfl fun a _ => ?_))))
      exact (Tori.pullbackClass_deRhamMap_comp _ _ _).symm
    · exact isIso_map_of_restrictPoints hi (T := T.comp ψ) fun w =>
        mem_agreeing_of_input (ρ := ρ) hL hab hh hb (h b) (hT w)
  · let m : ChainNode (colourIdentity (heckeObject.{u + 1} t).points (0 : Fin 1)) :=
      { support := Set.univ
        punctured := ∅
        inputs := {_x | a ∈ c.inputs}
        isHecke := c.isHecke
        punctured_subset := Set.empty_subset _
        inputs_subset := fun x _ => (Subsingleton.elim (α := Fin 1) 0 x) ▸ ⟨rfl, rfl⟩
        mem_of_precedes := fun _ _ _ h => h }
    refine ⟨m, (aroundAll m ∅).lift (toOutputIdentity (0 : Fin 1) f), ChainNode.ext
      (Set.image_univ_of_surjective hl) (Set.image_empty _) rfl, ?_⟩
    exact (mem_lift_inputs_iff (f := toOutputIdentity (0 : Fin 1) f) (n := aroundAll m ∅)
      (a' := (0 : Fin 1)) ha (h a) rfl).symm

end SatakeTheory.MainEquivalence

end
