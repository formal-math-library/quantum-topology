import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.OpenPushforward
import Canon.Lemmas.MainEquivalence.Isogeny.LiftedArcs
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.ChainAdjoints
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.MemberVanishing
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.OuterPoints
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.PulledLocalEdges
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.StartCrystals
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.TwoStepPoints
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.SeenPurity

/-!
# Joins and convolutions on the local Hecke spaces along an isogeny

Pullback of crystals on the local Hecke spaces along an isogeny of reductive groups keeps the edges
with universal values over maps under which no step precedes another, and the convolution of two
steps if the crystals of the steps vanish at the chains that do not lift.

## Main results

* `MainEquivalence.isUniversalLocalEdge_localHeckePullback_of_orderless`: maps without order.
* `MainEquivalence.localTransport_mem_pointsOff_of_twoSteps`: the steps of two steps that do not
  lift.
* `MainEquivalence.isUniversalLocalEdge_localHeckePullback_of_convolveSteps`: convolutions.
-/

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra SSet Simplicial Opposite Limits InfinityCat
  MonoidalCategory CartesianMonoidalCategory DerivedGeometry LanglandsStatement LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke SatakeTheory SatakeTheory.LocalHecke SatakeTheory.HeckeKernel
  FactorisationOperation
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open LanglandsTheory.Kashiwara (zeroCrystals)
open LanglandsTheory.UnitAssociative (steps)
open SatakeTheory.MainEquivalence (isogenyHom)

noncomputable section

namespace MainEquivalence

/-- Crystals vanish at points over the zero ring. -/
theorem mem_zeroCrystals_of_subsingleton {k : Type u} [Field k] [CharZero k]
    {P : ClassicalPrestack k} {A : Set P.obj} (hA : ∀ a ∈ A, Subsingleton (P.p.obj a))
    (F : (Prestack.QCoh P.deRham : SSet.{u + 1}) _⦋0⦌) : F ∈ zeroCrystals P A :=
  Kashiwara.mem_zeroCrystals_of_forall_homologyVanishes F fun y hy n a => by
    have h₁ := (ConcreteCategory.congr_hom (NatTrans.congr_app (InfinityCat.fibre_ι_comp
      (moduleFamilyToAlgebra k) ((Prestack.dgPoints.algebra P.deRham).app _ y)) (op ⦋0⦌))
        ((Prestack.evaluation P.deRham y).app (op ⦋0⦌) F.1)).trans (const_app_zero _ _)
    have h₂ : (Prestack.valueTuple P.deRham F y).alg =
        algebraOf ((Prestack.dgPoints.algebra P.deRham).app _ y) := congrArg algebraOf h₁
    have h₃ : P.p.obj (ClassicalPrestack.classicalPointAt y) =
        reducedComponents (algebraOf ((Prestack.dgPoints.algebra P.deRham).app _ y)) :=
      (ClassicalPrestack.obj_classicalPointAt (algebraVertex_algebraOf _).symm).trans rfl
    have h₄ : Subsingleton (reducedComponents (Prestack.valueTuple P.deRham F y).alg) := by
      rw [h₂, ← h₃]
      exact hA _ hy
    exact homologyVanishes_of_subsingleton_reducedComponents (h := h₄) _ n

/-- Crystals with one class vanish at the same points. -/
theorem mem_zeroCrystals_of_sheafClass_eq {k : Type u} [Field k] [CharZero k]
    {P : ClassicalPrestack k} {A : Set P.obj} {F G : (Prestack.QCoh P.deRham : SSet.{u + 1}) _⦋0⦌}
    (e : Prestack.sheafClass F = Prestack.sheafClass G) (h : G ∈ zeroCrystals P A) :
    F ∈ zeroCrystals P A :=
  (Prestack.sheafClass_eq_iff.1 e).elim fun i =>
    mem_zeroCrystals_of_iso (N := hoObj G) (N' := hoObj F) i.symm h

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₂)]
  {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hφ : DetTransfer.{u, u + 1} φ)
  (hL₁ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₁ X)))
  (hL₂ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₂ X)))

include hL₁ hL₂

/-- **Edges without steps that precede one another** keep their universal values along an integral
map of groups. -/
theorem isUniversalLocalEdge_localHeckePullback_of_orderless
    (hi : IsIntegralHom (isogenyHom φ).left) (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂)
    {Y Z : FactorisationOperad.{u + 1}} {g : Y ⟶ Z} (hg : ∀ c a a', ¬ Precedes ⟨Y, Z, g, c⟩ a a')
    {e : (localHeckeSheaves k H₂ X) _⦋1⦌} (heg : e.1 = ComposableArrows.mk₁ g)
    (he : IsUniversalLocalEdge k H₂ X e) :
    IsUniversalLocalEdge k H₁ X ((localHeckePullback hφ X).app _ e) := by
  obtain ⟨σ, s, hs⟩ := e
  subst heg
  refine isUniversalLocalEdge_localHeckePullback_of_pointsOff hφ hL₁ hL₂ hi hH₁ hH₂
    (fun ρ => isUniversallyLeftAdjointable_toOuterLifts hφ hL₁ hL₂ hi hH₁ hH₂) he fun c M v _ _ =>
      mem_zeroCrystals_of_subsingleton (fun b hb => ?_) _
  by_contra hb'
  exact not_mem_pointsOff_toOuterLifts hH₂ (hg c) b (not_subsingleton_iff_nontrivial.1 hb') hb

omit hL₁ hL₂ in
/-- One input lies below a part up to identifications if this holds before. -/
theorem exists_inputsBelow_eqToHom {ρ σ ρ' σ' : FactorisationOperation.{u + 1}} (e : ρ' = ρ)
    (e' : σ = σ') {o : ρ ⟶ σ} (h : ∃ a, inputsBelow o = {a}) :
    ∃ a, inputsBelow (eqToHom e ≫ o ≫ eqToHom e') = {a} := by
  subst e e'
  simpa using h

omit [ConnectedSpace (PrimeSpectrum H₁)] in
/-- **One step of two steps that do not lift** does not lift, when the chain of their ends does. -/
theorem localTransport_mem_pointsOff_of_twoSteps (hs : SplitsArcs φ X)
    (hi : IsIntegralHom (isogenyHom φ).left) (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂)
    {b : (outerLifts hφ hL₁ hL₂ (toOutputPart twoSteps)).obj}
    (hb : b ∈ pointsOff (toOuterLifts hφ hL₁ hL₂ (toOutputPart twoSteps)))
    {σ : FactorisationOperation.{u + 1}} {o : twoSteps ⟶ σ} (ho : ∃ a, inputsBelow o = {a}) :
    (localTransport hL₂ o).obj b.fst ∈ pointsOff (localFibreMap hφ hL₁ hL₂ σ) := by
  refine fun F hF => ⟨fun m => isEmpty_hom_rootedFunctor_of_pointsOff hs hi hH₁ hH₂ hb (F := F.1) hF
    (transportHom (RootedChainPoint.toBase k H₂ X) (exists_isHomLift_of_leftFibrations hL₂) o
      b.fst ≫ m.1) ?_⟩
  let p := RootedChainPoint.toBase k H₂ X
  have e : ChainPoint.Hom.operation (RootedChainPoint.Hom.chain (transportHom p
      (exists_isHomLift_of_leftFibrations hL₂) o b.fst ≫ m.1)) =
        eqToHom b.fst.2 ≫ o ≫ eqToHom F.2.symm :=
    (congrArg Prod.fst (p.map_comp _ m.1)).trans ((congrArg₂ (· ≫ ·) (congrArg Prod.fst
      (map_transportHom p (exists_isHomLift_of_leftFibrations hL₂) o b.fst))
        (fiber_map_fst p m)).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
          ((Category.assoc _ _ _).trans (congrArg (o ≫ ·) (eqToHom_trans _ _))))))
  obtain ⟨a, ha⟩ := exists_inputsBelow_eqToHom b.fst.2 F.2.symm ho
  exact ⟨a, (congrArg inputsBelow e).trans ha⟩

variable [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H₂ X)
  (automorphicPoints.toAlgebras k H₂ X))]

/-- **Convolutions keep their universal values** along an integral map of groups that splits arcs,
if the crystals at their steps vanish at the chains that do not lift. -/
theorem isUniversalLocalEdge_localHeckePullback_of_convolveSteps (ha : SplitsArcs φ X)
    (hi : IsIntegralHom (isogenyHom φ).left) (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂)
    {e : (localHeckeSheaves k H₂ X) _⦋1⦌}
    (heg : e.1 = ComposableArrows.mk₁ (convolveSteps 1)) (he : IsUniversalLocalEdge k H₂ X e)
    {x : (fibre (sheafFamily.proj (automorphicPoints.toOperation k H₂ X)
      (automorphicPoints.toAlgebras k H₂ X)) (nerveEquiv.symm (steps.{u + 1} 2)) :
        SSet.{u + 1}) _⦋0⦌} (hx : (localHeckeSheaves k H₂ X).δ 1 e = x.1)
    (hxa : ∀ a : Fin 2, (colourCrystal hL₂ hH₂ (steps 2) a).app _ x ∈
      zeroCrystals _ (pointsOff (localFibreMap hφ hL₁ hL₂ (colourIdentity (steps 2) a)))) :
    IsUniversalLocalEdge k H₁ X ((localHeckePullback hφ X).app _ e) := by
  obtain ⟨σ, s, hs⟩ := e
  subst heg
  refine isUniversalLocalEdge_localHeckePullback_of_pointsOff hφ hL₁ hL₂ hi hH₁ hH₂
    (fun ρ => isUniversallyLeftAdjointable_toOuterLifts hφ hL₁ hL₂ hi hH₁ hH₂) he
      fun c M v hv hv' => ?_
  obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) c 0
  have hn : 0 < (startPart (π := FactorisationOperad.toFinPtd)
      (σ := ComposableArrows.mk₁ (convolveSteps.{u + 1} 1)) (0 : Fin 1)).leaves.card :=
    Finset.card_pos.2 ⟨(0 : Fin 2), SubOperation.mem_leaves.2 rfl⟩
  let a : Fin 2 := (startPart (π := FactorisationOperad.toFinPtd) (σ := ComposableArrows.mk₁
    (convolveSteps.{u + 1} 1)) (0 : Fin 1)).leaves.orderEmbOfFin rfl ⟨0, hn⟩
  refine mem_zeroCrystals_of_leafCrystal (exists_isHomLift_of_leftFibrations hL₂)
    (existsUnique_factor_of_leftFibrations hL₂) (isPullback_localChains k H₂ X)
    (leftFibrations_localPoints hL₂) hs (0 : Fin 1) ⟨0, hn⟩ _ hv hv'
    (B := pointsOff (localFibreMap hφ hL₁ hL₂ (colourIdentity (steps 2) a)))
    (fun m hm => mem_pointsOff_of_hom m hm) (fun b hb => ?_)
      (mem_zeroCrystals_of_sheafClass_eq
        (sheafClass_inputLeafCrystal hL₂ hH₂ hs (0 : Fin 1) hx ⟨0, hn⟩) (hxa a))
  refine localTransport_mem_pointsOff_of_twoSteps hφ hL₁ hL₂ ha hi hH₁ hH₂ hb ⟨a, ?_⟩
  refine Set.ext fun x => ⟨?_, ?_⟩
  · rintro ⟨-, a', -, h₁, h₂⟩
    exact Option.some.inj (h₁.trans h₂)
  · rintro rfl
    exact ⟨rfl, a, trivial, rfl, rfl⟩

end MainEquivalence

end
