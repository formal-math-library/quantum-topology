import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.MirrorThirdTwin

/-!
# The maps of twin third moves in the second configuration are twins

Bar-Natan's maps of twin third moves in the second configuration, and their inverses, can be
chosen to be twins: they keep the `1`-smoothing of `c`, so they do not lower the height off the
switched crossings, and where they keep it their entries are the kept ones, which are carried.

## Main results

* `LinkHomology.Twin.IsThreeStep.exists_isTwinMap_mirror`,
  `LinkHomology.Twin.IsThreeStep.exists_isTwinMap_mirror_inverse`.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory
open VirtualTangleDiagram (ofLinkDiagram)

namespace ReidemeisterThreeData

/-- Between states that agree away from the triangle the height off the switched crossings rises
by one where `c` gains a `1`-smoothing, falls by one where it loses it, and else stays. -/
theorem restHeight_eq {D D' : LinkDiagram} (M : ReidemeisterThreeData D D')
    {arc : Finset (Fin D.numCrossings)} {arc' : Finset (Fin D'.numCrossings)}
    (hc : M.crossingC ∉ arc) (ha : M.crossingA ∈ arc) (hb : M.crossingB ∈ arc)
    (harc : ∀ x, M.samePlace x ∈ arc' ↔ x ∈ arc) {B : Finset (Fin D.numCrossings)}
    {C : Finset (Fin D'.numCrossings)} (h : M.AgreeOutside B C) :
    (M.crossingC ∉ B → M.samePlace M.crossingC ∈ C →
        restHeight arc' C = restHeight arc B + 1) ∧
      (M.crossingC ∈ B → M.samePlace M.crossingC ∉ C →
        restHeight arc B = restHeight arc' C + 1) ∧
      ((M.samePlace M.crossingC ∈ C ↔ M.crossingC ∈ B) →
        restHeight arc' C = restHeight arc B) := by
  have := M.restHeight_add hc ha hb harc h
  refine ⟨fun h₁ h₂ => ?_, fun h₁ h₂ => ?_, fun h₁ => ?_⟩
  · simpa [h₁, h₂] using this
  · simpa [h₁, h₂] using this.symm
  · simpa [h₁] using this

variable {k : Type*} [CommRing k] {D D' : LinkDiagram}
  (M : ReidemeisterThreeData D.mirror D'.mirror)
  {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
  {arc : Finset (Fin D.numCrossings)} {arc' : Finset (Fin D'.numCrossings)}
  {B : Finset (Fin D.numCrossings)} {C : Finset (Fin D'.numCrossings)}
  (hc : M.crossingC ∉ arc) (ha : M.crossingA ∈ arc) (hb : M.crossingB ∈ arc)
  (harc : ∀ x, M.samePlace x ∈ arc' ↔ x ∈ arc)
include hc ha hb harc

/-- A matrix with the kept entries of the second configuration does not lower the height off the
switched crossings and has the kept entries where it keeps it. -/
theorem mirrorKept_of_restHeight {F : allStates k hD ⟶ allStates k hD'}
    (hF : ∀ (S : Finset (Fin D.numCrossings)) (C : Finset (Fin D'.numCrossings)),
      (M.crossingC ∉ (Sᶜ : Finset (Fin D.numCrossings)) ∨
        M.samePlace M.crossingC ∈ (Cᶜ : Finset (Fin D'.numCrossings)) ∨ ¬M.AgreeOutside S C) →
      F S C = M.mirrorKeptEntry k hD hD' S C) :
    (restHeight arc' C < restHeight arc B → F B C = 0) ∧
      (restHeight arc' C = restHeight arc B → F B C = M.mirrorKeptEntry k hD hD' B C) := by
  have hkept : restHeight arc' C ≤ restHeight arc B →
      F B C = M.mirrorKeptEntry k hD hD' B C := by
    intro hle
    refine hF B C ?_
    by_contra hn
    simp only [not_or, not_not] at hn
    have : restHeight arc' C = restHeight arc B + 1 :=
      (M.restHeight_eq (B := B) (C := C) hc ha hb harc hn.2.2).1 (Finset.mem_compl.1 hn.1)
        (not_not.1 fun h => hn.2.1 (Finset.mem_compl.2 h))
    omega
  refine ⟨fun hlt => (hkept hlt.le).trans ?_, fun he => hkept he.le⟩
  by_contra hne
  have hl := (M.mirrorKeptEntry_ne_zero hne).1
  obtain ⟨P, hP⟩ := M.exists_image_samePlace (Cᶜ : Finset (Fin D'.numCrossings))
  have hJ : ((M.mirrorSlidMiddle C)ᶜ : Finset (Fin D.numCrossings)) = M.middle P :=
    (compl_compl _).trans ((congrArg M.inverseMiddle hP.symm).trans (M.inverseMiddle_image P))
  rw [hJ] at hl
  have hmem : ∀ x, x ≠ M.crossingA → x ≠ M.crossingB → (M.samePlace x ∈ C ↔ x ∈ B) := by
    intro x h h'
    have e : M.samePlace x ∈ (Cᶜ : Finset (Fin D'.numCrossings)) ↔
        x ∈ (Bᶜ : Finset (Fin D.numCrossings)) :=
      ((iff_of_eq (congrArg (M.samePlace x ∈ ·) hP.symm)).trans
        M.samePlace_injective.mem_finset_image).trans
        ((M.mem_middle h h').symm.trans (M.mem_of_leftLink hl h h').symm)
    exact not_iff_not.1 (Finset.mem_compl.symm.trans (e.trans Finset.mem_compl))
  have : restHeight arc' C = restHeight arc B :=
    (M.restHeight_eq (B := B) (C := C) hc ha hb harc
      fun x hx => hmem x (Ne.symm (hx 0)) (Ne.symm (hx 1))).2.2
      (hmem _ M.crossing_ne.2.1.symm M.crossing_ne.2.2.symm)
  omega

/-- The inverse likewise. -/
theorem mirrorInverseKept_of_restHeight {G : allStates k hD' ⟶ allStates k hD}
    (hG : ∀ (C : Finset (Fin D'.numCrossings)) (S : Finset (Fin D.numCrossings)),
      (M.samePlace M.crossingC ∉ (Cᶜ : Finset (Fin D'.numCrossings)) ∨
        M.crossingC ∈ (Sᶜ : Finset (Fin D.numCrossings)) ∨ ¬M.AgreeOutside S C) →
      G C S = M.mirrorInverseKeptEntry k hD hD' C S) :
    (restHeight arc B < restHeight arc' C → G C B = 0) ∧
      (restHeight arc B = restHeight arc' C →
        G C B = M.mirrorInverseKeptEntry k hD hD' C B) := by
  have hkept : restHeight arc B ≤ restHeight arc' C →
      G C B = M.mirrorInverseKeptEntry k hD hD' C B := by
    intro hle
    refine hG C B ?_
    by_contra hn
    simp only [not_or, not_not] at hn
    have : restHeight arc B = restHeight arc' C + 1 :=
      (M.restHeight_eq (B := B) (C := C) hc ha hb harc hn.2.2).2.1
        (not_not.1 fun h => hn.2.1 (Finset.mem_compl.2 h)) (Finset.mem_compl.1 hn.1)
    omega
  refine ⟨fun hlt => (hkept hlt.le).trans ?_, fun he => hkept he.le⟩
  by_contra hne
  have hr := (M.mirrorInverseKeptEntry_ne_zero hne).2
  rw [show ((M.mirrorMiddle B)ᶜ : Finset (Fin D.numCrossings)) = M.middle Bᶜ from
    compl_compl _] at hr
  obtain ⟨hag, hcc⟩ := M.agreeOutside_of_rightLink hr
  have : restHeight arc' C = restHeight arc B :=
    (M.restHeight_eq (B := B) (C := C) hc ha hb harc (M.agreeOutside_compl.1 hag)).2.2
      (not_iff_not.1 (Finset.mem_compl.symm.trans (hcc.trans Finset.mem_compl)))
  omega

omit hc in
/-- States of one height off the switched crossings and of one degree are balanced together. -/
theorem card_inter_eq_iff_mirror (hBC : restHeight arc' C = restHeight arc B)
    (hd : (ofLinkDiagram D').stateDegree C = (ofLinkDiagram D).stateDegree B) :
    (C ∩ arc').card = (arc'.filter fun c => D'.isPositive c = false).card ↔
      (B ∩ arc).card = (arc.filter fun c => D.isPositive c = false).card :=
  card_inter_eq_iff_of_equiv ((Equiv.swap M.crossingA M.crossingB).trans
    (finCongr M.numCrossings_eq)) (fun x => Bool.not_inj (M.isPositive_eq x))
    (M.cornerExchange_mem_iff ha hb harc) hBC hd

end ReidemeisterThreeData

namespace Twin.IsThreeStep

variable {D D' E E' : LinkDiagram} {τ : Twin D E} {τ' : Twin D' E'}
  {M : ReidemeisterThreeData D.mirror D'.mirror} {M₂ : ReidemeisterThreeData E.mirror E'.mirror}
  (h : IsThreeStep τ.mirror τ'.mirror M M₂) (k : Type*) [CommRing k]
  {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
  {hE : (ofLinkDiagram E).IsPlanar} {hE' : (ofLinkDiagram E').IsPlanar}
include h

/-- Bar-Natan's maps of twin third moves in the second configuration can be chosen to be twins, the
first carrying points off the sides along where the height is kept. -/
theorem exists_isTwinMap_mirror :
    ∃ (φ : (ofLinkDiagram D).bracket k hD ⟶ (ofLinkDiagram D').bracket k hD')
      (F : allStates k hD ⟶ allStates k hD')
      (φ₂ : (ofLinkDiagram E).bracket k hE ⟶ (ofLinkDiagram E').bracket k hE')
      (F₂ : allStates k hE ⟶ allStates k hE'),
      ((ReidemeisterMove.mirrorThree M).IsFormalMoveMap k hD hD' φ ∧ IsHomogeneousMap 0 φ ∧
        IsDegreeZero k hD hD' F ∧
        ∀ r S S', chainEntry k hD hD' φ r S S' = F (layerState S) (layerState S')) ∧
      ((ReidemeisterMove.mirrorThree M₂).IsFormalMoveMap k hE hE' φ₂ ∧ IsHomogeneousMap 0 φ₂ ∧
        IsDegreeZero k hE hE' F₂ ∧
        ∀ r S S', chainEntry k hE hE' φ₂ r S S' = F₂ (layerState S) (layerState S')) ∧
      IsTwinMap τ τ' k F F₂ ∧ ∀ p q, ¬M.IsSidePoint p → ¬M.IsSidePoint q →
        CarriesPairKept τ.arc τ'.arc F (mirrorPoint D p) (mirrorPoint D q)
          (mirrorPoint D' (M.slidPoint p)) (mirrorPoint D' (M.slidPoint q)) := by
  classical
  obtain ⟨φ, F, hF, hFe, hφ, hφh, hk⟩ := M.exists_mirror_kept_map k hD hD'
  obtain ⟨φ₂, F₂, hF₂, hFe₂, hφ₂, hφh₂, hk₂⟩ := M₂.exists_mirror_kept_map k hE hE'
  obtain ⟨hc₂, ha₂, hb₂, harc₂⟩ := h.switched
  have P := fun B C => M.mirrorKept_of_restHeight (arc := τ.arc) (arc' := τ'.arc)
    h.crossingC_notMem h.crossingA_mem h.crossingB_mem h.mem_arc_iff (B := B) (C := C) hk
  have P₂ := fun B C => M₂.mirrorKept_of_restHeight (arc := τ.arc') (arc' := τ'.arc')
    hc₂ ha₂ hb₂ harc₂ (B := B) (C := C) hk₂
  have carried : ∀ {p q}, ¬M.IsSidePoint p → ¬M.IsSidePoint q → ∀ B C,
      restHeight τ'.arc C ≤ restHeight τ.arc B →
      tubeEnd k hD B (mirrorPoint D p) (mirrorPoint D q) ≫ F B C = (F B C ≫
        tubeEnd k hD' C (mirrorPoint D' (M.slidPoint p)) (mirrorPoint D' (M.slidPoint q)) :
          StateHom k hD hD' B C) := by
    intro p q hp hq B C hle
    rcases hle.lt_or_eq with hlt | he
    · rw [(P B C).1 hlt]; simp
    · rw [(P B C).2 he]; exact M.tubeEnd_comp_mirrorKeptEntry hp hq B C
  refine ⟨φ, F, φ₂, F₂, ⟨hφ, hφh, hF, hFe⟩, ⟨hφ₂, hφh₂, hF₂, hFe₂⟩,
    ⟨fun B C => (P B C).1, fun B C => (P₂ B C).1, fun B C hB he hC => ?_, 1, fun B C _ he => ?_⟩,
    fun p q hp hq => ⟨carried hp hp, carried hp hq, carried hq hq⟩⟩
  · refine hF B C fun hd => hC ?_
    exact (M.card_inter_eq_iff_mirror (arc := τ.arc) (arc' := τ'.arc) h.crossingA_mem
      h.crossingB_mem h.mem_arc_iff he (hd.trans (add_zero _))).2 hB
  · rw [(P B C).2 he, (P₂ _ _).2 (by simpa using he),
      h.cylinder_comp_mirrorKeptEntry k (hD' := hD')]
    by_cases hz : M.mirrorKeptEntry k hD hD' B C = 0
    · simp [hz]
    · simp [sign, h.gauge_mirrorKeptEntry k hz]

/-- The inverses can be chosen to be twins. -/
theorem exists_isTwinMap_mirror_inverse :
    ∃ (φ : (ofLinkDiagram D').bracket k hD' ⟶ (ofLinkDiagram D).bracket k hD)
      (G : allStates k hD' ⟶ allStates k hD)
      (φ₂ : (ofLinkDiagram E').bracket k hE' ⟶ (ofLinkDiagram E).bracket k hE)
      (G₂ : allStates k hE' ⟶ allStates k hE),
      ((ReidemeisterMove.mirrorThree M).IsFormalInverseMoveMap k hD hD' φ ∧
        IsHomogeneousMap 0 φ ∧ IsDegreeZero k hD' hD G ∧
        ∀ r S S', chainEntry k hD' hD φ r S S' = G (layerState S) (layerState S')) ∧
      ((ReidemeisterMove.mirrorThree M₂).IsFormalInverseMoveMap k hE hE' φ₂ ∧
        IsHomogeneousMap 0 φ₂ ∧ IsDegreeZero k hE' hE G₂ ∧
        ∀ r S S', chainEntry k hE' hE φ₂ r S S' = G₂ (layerState S) (layerState S')) ∧
      IsTwinMap τ' τ k G G₂ ∧ ∀ p q, ¬M.IsSidePoint p → ¬M.IsSidePoint q →
        CarriesPairKept τ'.arc τ.arc G (mirrorPoint D' (M.slidPoint p))
          (mirrorPoint D' (M.slidPoint q)) (mirrorPoint D p) (mirrorPoint D q) := by
  classical
  obtain ⟨φ, G, hG, hGe, hφ, hφh, hk⟩ := M.exists_mirror_inverse_kept_map k hD hD'
  obtain ⟨φ₂, G₂, hG₂, hGe₂, hφ₂, hφh₂, hk₂⟩ := M₂.exists_mirror_inverse_kept_map k hE hE'
  obtain ⟨hc₂, ha₂, hb₂, harc₂⟩ := h.switched
  have P := fun C B => M.mirrorInverseKept_of_restHeight (arc := τ.arc) (arc' := τ'.arc)
    h.crossingC_notMem h.crossingA_mem h.crossingB_mem h.mem_arc_iff (C := C) (B := B) hk
  have P₂ := fun C B => M₂.mirrorInverseKept_of_restHeight (arc := τ.arc') (arc' := τ'.arc')
    hc₂ ha₂ hb₂ harc₂ (C := C) (B := B) hk₂
  have carried : ∀ {p q}, ¬M.IsSidePoint p → ¬M.IsSidePoint q → ∀ C B,
      restHeight τ.arc B ≤ restHeight τ'.arc C →
      tubeEnd k hD' C (mirrorPoint D' (M.slidPoint p)) (mirrorPoint D' (M.slidPoint q)) ≫ G C B =
        (G C B ≫ tubeEnd k hD B (mirrorPoint D p) (mirrorPoint D q) :
          StateHom k hD' hD C B) := by
    intro p q hp hq C B hle
    rcases hle.lt_or_eq with hlt | he
    · rw [(P C B).1 hlt]; simp
    · rw [(P C B).2 he]; exact M.tubeEnd_comp_mirrorInverseKeptEntry hp hq C B
  refine ⟨φ, G, φ₂, G₂, ⟨hφ, hφh, hG, hGe⟩, ⟨hφ₂, hφh₂, hG₂, hGe₂⟩,
    ⟨fun C B => (P C B).1, fun C B => (P₂ C B).1, fun C B hC he hB => ?_, 1, fun C B _ he => ?_⟩,
    fun p q hp hq => ⟨carried hp hp, carried hp hq, carried hq hq⟩⟩
  · refine hG C B fun hd => hB ?_
    exact (M.card_inter_eq_iff_mirror (arc := τ.arc) (arc' := τ'.arc) h.crossingA_mem
      h.crossingB_mem h.mem_arc_iff he.symm (hd.trans (add_zero _)).symm).1 hC
  · rw [(P C B).2 he, (P₂ _ _).2 (by simpa using he),
      h.cylinder_comp_mirrorInverseKeptEntry k (hD := hD)]
    by_cases hz : M.mirrorInverseKeptEntry k hD hD' C B = 0
    · simp [hz]
    · simp [sign, h.gauge_mirrorInverseKeptEntry k hz]

end Twin.IsThreeStep

end Canon.LinkHomology
