import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.LoopSheaves
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.TransportedCrystals
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.CrystalTransport

/-!
# The crystal at a colour with one label of a tuple

The crystal at a colour of a sheaf over a tuple is that of a crystal on loops as soon as the crystal
of the sheaf at this colour is.

## Main results

* `SatakeTheory.isEquivalence_crystalPullback_transport`: transport to parts with the same labels,
  nodes and runs.
* `SatakeTheory.nonempty_colourCrystal_iso`: the crystal at the colour.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement LanglandsSpectral
  DerivedGeometry LanglandsTheory LanglandsTheory.Hecke SSet InfinityCat
open LanglandsStatement.FactorisationOperation (heckeInputs inputsBelow labelMap)
open SatakeTheory.OneLabel
open SatakeTheory.LocalHecke

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}

include hH in
/-- Pullback along transport to a part with the same labels, nodes and runs is an equivalence. -/
theorem isEquivalence_crystalPullback_transport {ρ σ : FactorisationOperation.{u + 1}} {o : ρ ⟶ σ}
    (ho : IsBijectivePart o) : (crystalPullback (localTransport hL o)).IsEquivalence := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have := fun Y : Prestack k => Prestack.quasicategory_qcoh Y
  exact isEquivalence_hoFunctor_map (Prestack.isEquivalence_underlying_pullback_of_fibrewise _
    (ClassicalPrestack.isWeakEquivalence_fibre_deRhamMap _ fun R _ =>
      isEquivalence_fiber_rootedTransport_of_isBijectivePart
        (invertible_runDet_chainPoint hH) (fun {_ _} f {_ _} e => exists_runPushMap hH f e)
        (fun P _ _ _ e => RunMul.exists_runCompositeMap hH P e)
        (fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ e e' {_ _ _ _ _ _} =>
          isRunComposite_of_isRunPushed hH f h₁ h₂ h₃ e e')
        (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL) ho R))

variable [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  (hq : IsCoCartesianFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)))
  {Y : FactorisationOperad.{u + 1}} {r : Fin Y.index.card} (h : HasOneLabel (colourIdentity Y r))

include h in
/-- The part of a tuple at a colour with one label has one label. -/
theorem hasOneLabel_positionMap : HasOneLabel
    (⟨Y, FactorisationOperad.single (Y.colour r), SatakeTheory.positionMap Y r, (0 : Fin 1)⟩ :
      FactorisationOperation.{u + 1}) where
  isHecke := h.isHecke
  subsingleton := h.subsingleton
  subsingleton_input a := by
    have e : r = a.1 := (eq_of_positionIndex a.2.2).symm
    exact e ▸ h.subsingleton

/-- **The crystal at a colour of a tuple** is that of a crystal on loops when the crystal of the
sheaf at this colour is. -/
theorem nonempty_colourCrystal_iso
    (h' : HasOneLabel (colourIdentity (FactorisationOperad.single (Y.colour r)) (0 : Fin 1)))
    {A : StableHomotopy (isStableCategory_fibreQCat
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X) Y)}
    {N : Crystals (loopPrestack k H (Fin 2))}
    (e : (colourCrystalHo hL hH (FactorisationOperad.single (Y.colour r)) (0 : Fin 1)).obj
      ((sheafTransport hq (SatakeTheory.positionMap Y r)).obj A) ≅
        (rootedCrystals hH 𝒜 F h' hL (endNodes h'.isHecke)).obj N) :
    Nonempty ((colourCrystalHo hL hH Y r).obj A ≅
      (rootedCrystals hH 𝒜 F h hL (endNodes h.isHecke)).obj N) := by
  let f := SatakeTheory.positionMap Y r
  have hf := positionMap_eq_some_iff Y r
  let o := toInputIdentity ((hf r).2 rfl)
  let o' := toOutputIdentity (0 : Fin 1) f
  obtain ⟨i⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_fibreQCat _ _ Y)
    (hD := Prestack.isStableCategory_qcoh _)
      (areNaturallyEquivalent_colourCrystal hL hH (fun s => Subsingleton.elim (α := Fin 1) _ s) hf
        (carries_chosenTransport hq f))
  have h₀ := hasOneLabel_positionMap h
  have ho' : inputsBelow o' = heckeInputs _ := inputsBelow_toOutputPart _
  have ho : inputsBelow o = heckeInputs _ :=
    Set.Subset.antisymm FactorisationOperation.inputsBelow_subset fun a ha =>
      ⟨ha.1, a, trivial, rfl, congrArg some (eq_of_positionIndex ha.2)⟩
  have key {σ : FactorisationOperation.{u + 1}} (hσ : HasOneLabel σ)
      {g : (⟨Y, FactorisationOperad.single (Y.colour r), f, (0 : Fin 1)⟩ :
        FactorisationOperation.{u + 1}) ⟶ σ} (hg : inputsBelow g = heckeInputs _) :=
    have := h₀.subsingleton
    have hl : Function.Surjective (labelMap g) := fun j => ⟨0, Subsingleton.elim _ j⟩
    nonempty_rootedCrystals_transport_iso hH 𝒜 F h₀ hσ hg (c := endNodes h₀.isHecke)
      (c' := endNodes hσ.isHecke) (Fin.forall_fin_two.2
        ⟨lift_startNode hg hl hσ.isHecke, lift_endNode hg hl hσ.isHecke⟩) hL N
  obtain ⟨j⟩ := key h ho
  obtain ⟨j'⟩ := key h' ho'
  have := isEquivalence_crystalPullback_transport hH (hL := hL)
    (isBijectivePart_toInputIdentity Y r ((hf r).2 rfl))
  have i' : (crystalPullback (localTransport hL o')).obj
      ((colourCrystalHo hL hH (FactorisationOperad.single (Y.colour r)) (0 : Fin 1)).obj
        ((sheafTransport hq f).obj A)) ≅ (crystalPullback (localTransport hL o)).obj
          ((colourCrystalHo hL hH Y r).obj A) := i.app A
  exact ⟨(crystalPullback (localTransport hL o)).preimageIso
    (i'.symm ≪≫ (crystalPullback (localTransport hL o')).mapIso e ≪≫ j' ≪≫ j.symm)⟩

end SatakeTheory

end
