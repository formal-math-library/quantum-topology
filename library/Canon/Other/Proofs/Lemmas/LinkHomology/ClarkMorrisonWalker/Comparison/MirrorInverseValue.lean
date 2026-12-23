import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.DrawnThirdMove
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.StepLifts

/-!
# The value of a mirrored third move from that of its inverse

A map of a third move in the second configuration carries one projection back to the other. A
formal inverse, lifted with the unit between the projections, carries them exactly the other way
and is an inverse up to homotopy, so the values of the two at the oriented resolutions multiply to
one. Hence the first is worth one as soon as every map that carries the projections that way is.

## Main results

* `ClarkMorrisonWalker.exists_inverse_projections`;
* `ClarkMorrisonWalker.hasValueOne_mirrorThree_of_projections`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open CategoryTheory LinkHomology BarNatan UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram changeRingHom)
open Triangle (ofMirrorThree)

section inverse

variable {R : Type} [CommRing R] {ω : Rˣ}
  {G : BarNatan.UndottedCob R 0 ⥤ UndottedDisorientedCob R ω} [G.Additive]
  {D D' : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
  {h : IsSquareZero R ω D} {h' : IsSquareZero R ω D'} {M : ReidemeisterThreeData D.mirror D'.mirror}
  {κ : FormalComparison G hD} {κ' : FormalComparison G hD'}

/-- The entries of the lift of the identity. -/
theorem mapEntry_lift_id (B A : Finset (Fin D.numCrossings)) :
    mapEntry (κ.lift κ (h := h) (h' := h) (𝟙 _)) B A =
      if hBA : B = A then eqToHom (congrArg (fun X =>
        (⟨disorientedSmoothing D X, stateShift D X⟩ : UndottedDisorientedCob R ω)) hBA) else 0 := by
  rw [κ.lift_id]
  by_cases hr : stateHeight D A = stateHeight D B
  · refine (dif_pos hr).trans ?_
    show (𝟙 (bracketObj R ω D (stateHeight D B))) (⟨B, rfl⟩ : StateLayer D _) ⟨A, hr⟩ = _
    by_cases e : B = A
    · subst e
      rw [dif_pos rfl, eqToHom_refl]
      exact Mat_.id_apply_self (bracketObj R ω D _) _
    · rw [dif_neg e]
      exact Mat_.id_apply_of_ne (bracketObj R ω D _) _ _ fun e' => e (congrArg Subtype.val e')
  · rw [dif_neg fun e => hr (by rw [e])]
    exact dif_neg hr

/-- A lifted formal inverse, times the unit between the projections, carries the projection before
the slide exactly to that after it, and is inverse to the map up to homotopy. -/
theorem exists_inverse_projections {φ : disorientedComplex D h ⟶ disorientedComplex D' h'}
    {g : ∀ A J, StateHom (D := D) (D' := D) R ω A J}
    {g' : ∀ B' J, StateHom (D := D') (D' := D) R ω B' J} {u : Rˣ}
    (hl : ∀ A J, (ofMirrorThree M).InSummand J → g A J = κ.entry κ (mirrorEntry R hD hD A J
      (M.leftLink (Jᶜ : Finset (Fin D.numCrossings)) (Aᶜ : Finset (Fin D.numCrossings)))))
    (hu : ∀ A J, (ofMirrorThree M).InSummand J → g' A J = (u : R) • κ'.entry κ
      (mirrorEntry R hD' hD A J (M.rightLink (Jᶜ : Finset (Fin D.numCrossings))
        (Aᶜ : Finset (Fin D'.numCrossings)))))
    (hcol : ∀ B J, (ofMirrorThree M).InSummand J → ∑ A, mapEntry φ B A ≫ g' A J = g B J) :
    ∃ ψ₀, (ReidemeisterMove.mirrorThree M).IsFormalInverseMoveMap R hD hD' ψ₀ ∧
      (∀ B' J, (ofMirrorThree M).InSummand J →
        ∑ A, mapEntry (κ'.lift κ (h := h') (h' := h) ψ₀ ≫ scalarMap h (u : R)) B' A ≫ g A J =
          g' B' J) ∧
      Nonempty (Homotopy (φ ≫ κ'.lift κ (h := h') (h' := h) ψ₀ ≫ scalarMap h (u : R))
        (κ.lift κ (h := h) (h' := h) (𝟙 _))) := by
  obtain ⟨Z, dZ, Q, Q', ⟨hF, -⟩, ⟨hG, -⟩, col, span⟩ := M.exists_mirror_retraction_pair R hD hD'
  obtain ⟨ψ₀, hψ₀⟩ := exists_hom_of_matrix hG
    (by rw [← Category.assoc, Q'.comm_f, Category.assoc, Q.comm_g, Category.assoc])
  have hψ₀' : ∀ r, ψ₀.f r = Mat_.block (ofLinkDiagram D').stateDegree (ofLinkDiagram D).stateDegree
      (Q'.f ≫ Q.g) r r := fun r => Mat_.hom_ext _ _ (hψ₀ r)
  have hinv : ∀ B' J, (ofMirrorThree M).InSummand J →
      ∑ A, mapEntry (κ'.lift κ (h := h') (h' := h) ψ₀ ≫ scalarMap h (u : R)) B' A ≫ g A J =
        g' B' J := fun B' J hJ => by
    obtain ⟨w, hwl, hwr⟩ := col J ((mirrorThree_inSummand_iff M).1 hJ)
    have e : mirrorEntry R hD' hD B' J
        (M.rightLink (Jᶜ : Finset (Fin D.numCrossings)) (B'ᶜ : Finset (Fin D'.numCrossings))) =
        ∑ A, (Q'.f ≫ Q.g) B' A ≫ mirrorEntry R hD hD A J
          (M.leftLink (Jᶜ : Finset (Fin D.numCrossings)) (Aᶜ : Finset (Fin D.numCrossings))) := by
      refine (hwr B').trans (Eq.symm ?_)
      refine (Finset.sum_congr rfl fun A _ => (congrArg (_ ≫ ·) (hwl A)).trans
        ((Preadditive.comp_sum _ _ _).trans (Finset.sum_congr rfl fun z _ =>
          (Category.assoc _ _ _).symm))).trans (Finset.sum_comm.trans
            (Finset.sum_congr rfl fun z _ => (Preadditive.sum_comp _ _ _).symm.trans
              (congrArg (· ≫ w z) ((Mat_.comp_apply (Q'.f ≫ Q.g) Q.f B' z).symm.trans ?_))))
      rw [Category.assoc, Q.g_f, Category.comp_id]
    rw [hu B' J hJ, e, κ'.entry_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [mapEntry_comp_scalarMap, κ'.mapEntry_lift κ hG hψ₀', hl A J hJ, Linear.smul_comp,
      κ'.entry_comp κ κ]
  refine ⟨ψ₀, fun r B J hJ => ?_, hinv, ?_⟩
  · simp only [hψ₀]
    obtain ⟨w, hwl, hwr⟩ := col _ hJ
    exact ((Finset.sum_congr rfl fun A _ => congrArg (_ ≫ ·) (hwl (layerState A))).trans
      (sum_layer_comp_column Q' Q hG w B)).trans (hwr (layerState B)).symm
  have hQ : IsDegreeZero R hD hD (Q.f ≫ Q.g) := by
    have := hF.comp hG
    rwa [Category.assoc, ← Category.assoc Q'.g, Q'.g_f, Category.id_comp] at this
  refine FormalComparison.nonempty_homotopy_of_columns κ Q κ hQ (fun J => M.InSummand Jᶜ)
    (fun A J => mirrorEntry R hD hD A J (M.leftLink (Jᶜ : Finset (Fin D.numCrossings))
      (Aᶜ : Finset (Fin D.numCrossings)))) (fun z => (span z).imp fun _ hc => hc.1)
    fun J hJ B => ?_
  have hJ' := (mirrorThree_inSummand_iff M).2 hJ
  simp only [mapEntry_comp _ (κ'.lift κ ψ₀ ≫ scalarMap h (u : R)), ← hl _ J hJ',
    Preadditive.sum_comp, Category.assoc]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun A _ => (Preadditive.comp_sum _ _ _).symm.trans
    (congrArg (_ ≫ ·) (hinv A J hJ'))).trans ((hcol B J hJ').trans ?_)
  rw [Finset.sum_eq_single_of_mem B (Finset.mem_univ _) fun A _ hA => by
    rw [mapEntry_lift_id, dif_neg hA.symm, Limits.zero_comp]]
  rw [mapEntry_lift_id, dif_pos rfl, eqToHom_refl, Category.id_comp]

end inverse

variable {D D' : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar}
  {hD' : (ofLinkDiagram D').IsPlanar}
  {κ : FormalComparison (plainFunctor GaussianInt gaussianUnitI) hD}
  {κ' : FormalComparison (plainFunctor GaussianInt gaussianUnitI) hD'}
  {k : PointColouring D} {k' : PointColouring D'} {h : IsSquareZero GaussianInt gaussianUnitI D}
  {h' : IsSquareZero GaussianInt gaussianUnitI D'}

/-- A mirrored third move is worth one if every map that carries the projection before the slide
to that after it is. -/
theorem hasValueOne_mirrorThree_of_projections (hκ : ∀ B, κ.IsColouredAt k B)
    (hκ' : ∀ B, κ'.IsColouredAt k' B)
    (hk : IsCanonicalColour D (ofLinkDiagram D).orientedLayer.1 k)
    (hk' : IsCanonicalColour D' (ofLinkDiagram D').orientedLayer.1 k')
    (ht : κ.IsTwistedAt (ofLinkDiagram D).orientedLayer.1 (hk.colourCycle hD).colour)
    (ht' : κ'.IsTwistedAt (ofLinkDiagram D').orientedLayer.1 (hk'.colourCycle hD').colour)
    {M : ReidemeisterThreeData D.mirror D'.mirror}
    (hkeep : (ReidemeisterMove.mirrorThree M).KeepsColours k k')
    {φ : disorientedComplex D h ⟶ disorientedComplex D' h'}
    (hφ : Triangle.CarriesProjections GaussianInt gaussianUnitI M φ)
    (hcore : ∀ (ψ : disorientedComplex D' h' ⟶ disorientedComplex D h)
      (g : ∀ A J, StateHom (D := D) (D' := D) GaussianInt gaussianUnitI A J)
      (g' : ∀ B' J, StateHom (D := D') (D' := D) GaussianInt gaussianUnitI B' J),
      (∀ A J, (ofMirrorThree M).InSummand J → Triangle.IsReverseEntryOf GaussianInt gaussianUnitI
        ((ofMirrorThree M).IsRetractEntry GaussianInt J A) (g A J)) →
      (∀ B' J, (ofMirrorThree M).InSummand J → Triangle.IsReverseEntryOf GaussianInt gaussianUnitI
        ((ofMirrorThree M).IsSlideEntry GaussianInt J B') (g' B' J)) →
      (∀ A J, (ofMirrorThree M).InSummand J → ∑ C, edgeMap gaussianUnitI D A C ≫ g C J =
        ∑ J₁ ∈ Finset.univ.filter (ofMirrorThree M).InSummand,
          g A J₁ ≫ ∑ C, edgeMap gaussianUnitI D J₁ C ≫ g C J) →
      (∀ B' J, (ofMirrorThree M).InSummand J → ∑ C, edgeMap gaussianUnitI D' B' C ≫ g' C J =
        ∑ J₁ ∈ Finset.univ.filter (ofMirrorThree M).InSummand,
          g' B' J₁ ≫ ∑ C, edgeMap gaussianUnitI D J₁ C ≫ g C J) →
      (∀ B' J, (ofMirrorThree M).InSummand J → ∑ A, mapEntry ψ B' A ≫ g A J = g' B' J) →
      HasValueOne ψ) :
    HasValueOne φ := by
  have hω : (gaussianUnitI : GaussianInt) ^ 2 = -1 := by decide
  obtain ⟨φ₀, hφ₀, w, ⟨Hφ⟩⟩ :=
    exists_isLiftUpToUnit_mirrorThree (h := h) (h' := h') hω hκ hκ' hk hk' M hkeep
      ⟨hω, φ, ⟨Homotopy.refl φ⟩, hφ⟩
  obtain ⟨hl, hr⟩ := mirrorThree_projections hω hκ hκ' hk hk' M hkeep
  obtain ⟨g, g', hg, hg', hgd, hg'd, hcol⟩ := hφ
  obtain ⟨u, hu⟩ := hr g' hg' fun A J hJ => (hg'd A J hJ).trans
    (Finset.sum_congr rfl fun J₁ _ => congrArg (g' A J₁ ≫ ·)
      (Finset.sum_congr rfl fun C _ => congrArg (_ ≫ ·) (hl g hg hgd C J hJ)))
  obtain ⟨ψ₀, hψ₀, hinv, ⟨K⟩⟩ := exists_inverse_projections (h := h) (h' := h')
    (hl g hg hgd) hu hcol
  obtain ⟨χ, hχ⟩ := (MovieStep.move (.mirrorThree M)).exists_isFormalStepMap ℤ hD hD'
  obtain ⟨χ', hχ'⟩ := (MovieStep.unmove (.mirrorThree M)).exists_isFormalStepMap ℤ hD' hD
  obtain ⟨H₀⟩ := MovieStep.IsFormalStepMap.nonempty_homotopy
    (s := MovieStep.move (.mirrorThree M)) hφ₀ (hχ.changeRing (Int.castRingHom GaussianInt))
  obtain ⟨H₁⟩ := MovieStep.IsFormalStepMap.nonempty_homotopy
    (s := MovieStep.unmove (.mirrorThree M)) hψ₀ (hχ'.changeRing (Int.castRingHom GaussianInt))
  have : IsEmpty (disorientedSmoothing D (hk.colourCycle hD).index.1).Mark :=
    isEmpty_mark_orientedLayer
  have : IsEmpty (disorientedSmoothing D' (hk'.colourCycle hD').index.1).Mark :=
    isEmpty_mark_orientedLayer
  set a := hk.colourCycle hD
  set a' := hk'.colourCycle hD'
  have vφ := FormalComparison.homColour_eq_of_homotopy (a := a) (a' := a') ht ht'
    (Hφ.trans ((κ.liftHomotopy κ' H₀).compRight _))
  rw [FormalComparison.homColour_lift_comp_scalarMap (a := a) (a' := a') ht ht'] at vφ
  have vψ := FormalComparison.homColour_eq_of_homotopy (a := a') (a' := a) ht' ht
    ((κ'.liftHomotopy κ (h := h') (h' := h) H₁).compRight (scalarMap h (u : GaussianInt)))
  rw [FormalComparison.homColour_lift_comp_scalarMap (a := a') (a' := a) ht' ht] at vψ
  have vid := FormalComparison.homColour_lift_comp_scalarMap (a := a) (a' := a) (h := h) (h' := h)
    ht ht (𝟙 _) 1
  rw [comp_scalarMap_one, VirtualTangleDiagram.changeRingHom_id, colourPairing_id, one_mul,
    _root_.map_one] at vid
  have vcomp := FormalComparison.homColour_eq_of_homotopy (a := a) (a' := a) ht ht
    ((K.symm.trans ((Hφ.trans ((κ.liftHomotopy κ' H₀).compRight _)).compRight _)).trans
      (((κ'.liftHomotopy κ (h := h') (h' := h) H₁).compRight
        (scalarMap h (u : GaussianInt))).compLeft _))
  rw [vid, Category.assoc, ← Category.assoc (scalarMap h' (w : GaussianInt)), scalarMap_comm,
    Category.assoc, ← Category.assoc, κ.lift_comp κ' κ, ← VirtualTangleDiagram.changeRingHom_comp,
    ← Category.assoc, comp_scalarMap_scalarMap,
    FormalComparison.homColour_lift_comp_scalarMap (a := a) (a' := a) ht ht,
    ReidemeisterMove.colourPairing_comp_inverse hk hk' hkeep hχ χ'] at vcomp
  have hone : homColour (X := ⟨disorientedSmoothing D' a'.index.1, stateShift D' a'.index.1⟩)
      (Y := ⟨disorientedSmoothing D a.index.1, stateShift D a.index.1⟩)
      (fun _ => false) (fun _ => false)
      ((κ'.lift κ (h := h') (h' := h) ψ₀ ≫ scalarMap h (u : GaussianInt)).f 0 a'.index a.index) =
        1 :=
    hcore _ g g' hg hg' hgd hg'd hinv
  rw [vψ] at hone
  refine vφ.trans ?_
  simp only [map_mul] at hone vcomp ⊢
  linear_combination -vcomp - (GaussianInt.toComplex (w : GaussianInt) *
    GaussianInt.toComplex (colourPairing a a' χ)) * hone

end Canon.ClarkMorrisonWalker

end
