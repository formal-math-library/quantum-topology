import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.KeptLifts
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.EmbeddedCrystals
import Canon.Lemmas.SatakeTheory.Existence.MergeSteps
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.CrystalVanishing
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.PointCrystals
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.JoinConnectivity

/-!
# Vanishing of the crystal at a step

An isogeny of groups maps the chains of the first group to those of the second.  A sheaf over a
tuple of colours has a value at each step with one label.  If the crystal of the value vanishes at
the chains that do not lift to the first group over any field, so does that of the sheaf at the
step.

## Main results

* `MainEquivalence.keepsColours_stepAt`: the map to a step with one label keeps its colour.
* `MainEquivalence.colourCrystal_mem_of_stepAt`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial HopfAlgebra DerivedGeometry InfinityCat
  ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
  SatakeTheory SatakeTheory.LocalHecke
open DerivedGeometry.ClassicalPrestack (deRhamMap isWeakEquivalence_fibre_deRhamMap
  fiberInclusion_comp_eq)
open LanglandsTheory.Kashiwara (zeroCrystals)
open LanglandsTheory.UnitAssociative (steps)
open SatakeTheory.OneLabel (ZeroOver mem_zeroCrystals_iff)
open SSet.Truncated (HomotopyCategory)

namespace MainEquivalence

/-- The map to a step with one label keeps its colour. -/
theorem keepsColours_stepAt {Y : FactorisationOperad.{u}} {a : Fin Y.index.card}
    (ha : IsSingleStep Y a) : KeepsColours (stepAt a ha) where
  eq_of_index h h' := (positionAt_eq_some_iff.1 h).symm.trans (positionAt_eq_some_iff.1 h')
  bijective_label {b c} h := by
    obtain rfl := positionAt_eq_some_iff.1 h
    have := ha.subsingleton
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun j => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩⟩
  cluster _ _ _ _ := Setoid.refl' _ _

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₂)]
  {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hφ : DetTransfer.{u, u + 1} φ)
  (hL₁ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₁ X)))
  (hL₂ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₂ X)))
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H₂ X)
    (automorphicPoints.toAlgebras k H₂ X))]

/-- **The crystal at a step vanishes at the chains that do not lift** when that of its value
does. -/
theorem colourCrystal_mem_of_stepAt (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂)
    {Y : FactorisationOperad.{u + 1}} {a : Fin Y.index.card} (ha : IsSingleStep Y a)
    {x : (fibre (sheafFamily.proj (automorphicPoints.toOperation k H₂ X)
      (automorphicPoints.toAlgebras k H₂ X)) (nerveEquiv.symm Y) : SSet.{u + 1}) _⦋0⦌}
    {v : (fibre (sheafFamily.proj (automorphicPoints.toOperation k H₂ X)
      (automorphicPoints.toAlgebras k H₂ X)) (nerveEquiv.symm (steps.{u + 1} 1)) :
        SSet.{u + 1}) _⦋0⦌}
    {ψ : HomotopyCategory.mk x.1 ⟶ HomotopyCategory.mk v.1}
    (hψ : (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H₂ X)
      (automorphicPoints.toAlgebras k H₂ X))).IsStronglyCocartesian (stepAt a ha) ψ)
    (hv : (colourCrystal hL₂ hH₂ (steps 1) (0 : Fin 1)).app _ v ∈ zeroCrystals _ (pointsOff
      (localFibreMap hφ hL₁ hL₂ (colourIdentity (steps 1) (0 : Fin 1))))) :
    (colourCrystal hL₂ hH₂ Y a).app _ x ∈
      zeroCrystals _ (pointsOff (localFibreMap hφ hL₁ hL₂ (colourIdentity Y a))) := by
  let f : Y ⟶ steps 1 := stepAt a ha
  have hb (i : Fin Y.index.card) :
      InfinityCat.positionMap FactorisationOperad.toFinPtd f i = some (0 : Fin 1) ↔ i = a :=
    positionAt_eq_some_iff.trans eq_comm
  have hp : KeepsColours f := keepsColours_stepAt ha
  let o₁ := toOutputIdentity (0 : Fin 1) f
  let o₂ := toInputIdentity ((hb a).2 rfl)
  have h₁ : KeepsColours o₁.pre := hp
  have h₁' : KeepsColours o₁.post := keepsColours_id _
  have h₂ : KeepsColours o₂.pre := keepsColours_id _
  have h₂' : KeepsColours o₂.post := hp
  have E {ρ σ : FactorisationOperation.{u + 1}} {o : ρ ⟶ σ} (h : KeepsColours o.pre)
      (h' : KeepsColours o.post) (R : CommAlgCat.{u} k) : (Functor.Fiber.inducedFunctor
        (fiberInclusion_comp_eq (localTransport hL₂ o) R)).IsEquivalence :=
    isEquivalence_fiber_operationTransport_of_backLift (exists_isHomLift_of_leftFibrations hL₂)
      (existsUnique_factor_of_leftFibrations hL₂) o R fun _ hb _ =>
        exists_chainBackLift hL₂ hH₂ h h' hb
  have hout (r : Fin 1) : Prestack.IsPointwiseEquivalence (deRhamMap
      (localTransport hL₂ (toOutputIdentity (r : Fin 1) f))) :=
    isWeakEquivalence_fibre_deRhamMap _ fun R _ => E hp (keepsColours_id _) R
  obtain ⟨e⟩ := OperationFibre.nonempty_transportPullback_iso
    (exists_isHomLift_of_leftFibrations hL₂) (existsUnique_factor_of_leftFibrations hL₂)
    (isPullback_localChains k H₂ X) (leftFibrations_localPoints hL₂)
    (isCoCartesianFibration_localHeckeSheaves (X := X) hH₂) (Y := Y) (Z := steps 1)
    (f := f) (b := a) (r := (0 : Fin 1)) hb hout (B := ⟨⟨x⟩⟩) (N := ⟨⟨v⟩⟩) (φ := ψ) hψ
  have hcov : CoversLocus (localTransport hL₂ o₂) Set.univ :=
    coversLocus_of_iso (fun _ => trivial) fun c _ => by
      obtain ⟨b, ⟨i⟩⟩ := (E h₂ h₂' ((localFibre hL₂ _).p.obj c)).essSurj.mem_essImage
        (Functor.Fiber.mk (p := (localFibre hL₂ _).p) rfl)
      exact ⟨b.1, ⟨Functor.Fiber.fiberInclusion.mapIso i.symm⟩⟩
  have := fun Y => quasicategory_fibre (sheafFamily.proj (automorphicPoints.toOperation k H₂ X)
    (automorphicPoints.toAlgebras k H₂ X)) (nerveEquiv.symm Y)
  have := fun ρ => (Prestack.isStableCategory_qcoh (localFibre hL₂ ρ).deRham).quasicategory
  obtain ⟨e₁⟩ := (areNaturallyEquivalent_pointCrystal hL₂ hH₂ (steps 1)
    (0 : Fin 1)).nonempty_iso_hoFunctor
  obtain ⟨e₂⟩ := (areNaturallyEquivalent_pointCrystal hL₂ hH₂ Y a).nonempty_iso_hoFunctor
  have hM := (mem_zeroCrystals_iff (M := hoObj ((colourCrystal hL₂ hH₂ (steps 1)
    (0 : Fin 1)).app _ v))).1 hv
  have hK := ZeroOver.of_pullback_iso hcov mem_pointsOff_of_hom e (fun b hb =>
    (localTransport_mem_pointsOff_iff hφ hL₁ hL₂ hH₁ hH₂ h₁ h₁').2
      ((localTransport_mem_pointsOff_iff hφ hL₁ hL₂ hH₁ hH₂ h₂ h₂').1 hb))
        (hM.of_iso (e₁.app (hoObj v)).symm)
  exact (mem_zeroCrystals_iff (M := hoObj ((colourCrystal hL₂ hH₂ Y a).app _ x))).2
    (hK.of_iso (e₂.app (hoObj x)))

end MainEquivalence
