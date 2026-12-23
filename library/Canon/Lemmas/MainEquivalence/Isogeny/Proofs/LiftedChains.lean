import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.FramedChains
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.JointLifts
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.ApartLabels

/-!
# Chains that lift along an isogeny

Chains with a frame come from the chains of a second group along an isogeny as soon as those of
their parts do that have all steps, and over a field, after an extension, as soon as the parts at
all inputs do.

## Main results

* `MainEquivalence.firstTransport_mem_pointsOff`: parts with all steps.
* `MainEquivalence.exists_firstTransport_mem_pointsOff`: parts at the inputs.
-/

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra SSet DerivedGeometry InfinityCat
  ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
  SatakeTheory SatakeTheory.LocalHecke LanglandsStatement.FactorisationOperation

noncomputable section

namespace MainEquivalence

/-- Labelled points do not change along maps that fix the algebra. -/
theorem point_heq_of_map {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    {P : ClassicalPrestack k} {ι : Type*} (x : PointLabels X P ι) (i : ι) {a b : P.obj} {m : a ⟶ b}
    (h : ∃ e, P.p.map m = eqToHom e) : x.point i a ≍ x.point i b := by
  obtain ⟨e, h⟩ := h
  exact (testHom_eqToHom_comp_heq e _).symm.trans
    (heq_of_eq ((congrArg (testHom · ≫ _) h).symm.trans (x.map_point i m)))

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₂)]
  {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hφ : DetTransfer.{u, u + 1} φ)
  (hL₁ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₁ X)))
  (hL₂ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₂ X)))
  {ρ σ : FactorisationOperation.{u + 1}} (hρ : IsParallel ρ) (hσ : IsParallel σ)

omit [ConnectedSpace (PrimeSpectrum H₂)] in
/-- A chain of the first group whose image receives a part comes from the whole. -/
theorem exists_firstTransport_hom (hH₁ : IsReductive k H₁) {o : ρ ⟶ σ} (hr : ReachesSteps o)
    (a : (firstChains hL₂ hρ).obj) (c : (firstChains hL₁ hσ).obj)
    (m : (firstTransport hL₂ hρ hσ o).obj a ⟶ (firstChainsMap hφ hL₁ hL₂ hσ).obj c) :
    ∃ (b : (firstChains hL₁ hρ).obj) (ψ : (firstTransport hL₁ hρ hσ o).obj b ⟶ c),
      (firstChains hL₁ hσ).p.IsHomLift (𝟙 ((firstChains hL₁ hσ).p.obj c)) ψ :=
  exists_hom_firstTransport hL₁ hH₁ hρ hσ hr (localFibreMap_mem_locus hφ hL₁ hL₂
    (mem_locus_of_elementsTransport m (operationTransport_mem_locus hL₂ o a.1)))

/-- **Chains lift when a part with all steps does.** -/
theorem firstTransport_mem_pointsOff (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂)
    {o : ρ ⟶ σ} (hr : ReachesSteps o) {a : (firstChains hL₂ hρ).obj}
    (ha : a ∈ pointsOff (firstChainsMap hφ hL₁ hL₂ hρ)) :
    (firstTransport hL₂ hρ hσ o).obj a ∈ pointsOff (firstChainsMap hφ hL₁ hL₂ hσ) :=
  obj_mem_pointsOff (fun b => (exists_firstChainsMap_iso hφ hL₁ hL₂ hρ hσ o b).nonempty)
    (fun a b => (bijective_map_firstTransport hL₂ hH₂ hρ hσ hr a b).2)
    (exists_firstTransport_hom hφ hL₁ hL₂ hρ hσ hH₁ hr) ha

open Factorisation (IsInputPart) in
/-- **Chains over fields lift when their parts at the inputs do.** -/
theorem exists_firstTransport_mem_pointsOff (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂)
    {σ : heckeInputs ρ → FactorisationOperation.{u + 1}} (hσ : ∀ i, IsParallel (σ i))
    {f : ∀ i, ρ ⟶ σ i} (hf : ∀ i, IsInputPart (f i) i.1) {a : (firstChains hL₂ hρ).obj}
    (ha : IsField ((firstChains hL₂ hρ).p.obj a))
    (h : a ∈ pointsOff (firstChainsMap hφ hL₁ hL₂ hρ)) :
    ∃ i, (firstTransport hL₂ hρ (hσ i) (f i)).obj a ∈
      pointsOff (firstChainsMap hφ hL₁ hL₂ (hσ i)) := by
  refine exists_obj_mem_pointsOff (T₁ := fun i => firstTransport hL₁ hρ (hσ i) (f i))
    (isJoint_firstTransport hL₂ hH₂ hρ hσ hf) (fun i b => ?_) (fun a c hm => ?_) ha h
  · obtain ⟨s, hs⟩ := exists_firstChainsMap_iso hφ hL₁ hL₂ hρ (hσ i) (f i) b
    exact ⟨s.hom, hs⟩
  · have hc (i) : (firstChains hL₁ (hσ i)).p.obj (c i) = (firstChains hL₂ hρ).p.obj a := by
      obtain ⟨-, e, -⟩ := hm i
      exact (((firstChainsMap hφ hL₁ hL₂ (hσ i)).w_obj (c i)).symm.trans e.symm).trans
        ((firstTransport hL₂ hρ (hσ i) (f i)).w_obj a)
    obtain ⟨b, e, g, hg⟩ := exists_hom_of_parts hL₁ hH₁ hρ hf hσ c hc
      (x := fun i => (labelledPoints hL₂ ρ).point i a.1)
      (fun i j hij => isDisjoint_labelledPoints hL₂ hij a.1) fun i l =>
        (point_heq_of_map (firstLabels hL₂ (hσ i)) l (hm i).choose_spec).symm.trans
          (keepsLabel_firstTransport hL₂ hρ (hσ i) (f i) l a)
    exact ⟨b, e, fun i => ⟨g i, _, hg i⟩⟩

end MainEquivalence

end
