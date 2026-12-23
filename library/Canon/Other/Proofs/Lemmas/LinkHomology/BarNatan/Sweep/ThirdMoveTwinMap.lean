import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.ThirdMoveCarry

/-!
# The maps of twin third moves are twins

Bar-Natan's maps of twin third moves, and their inverses, can be chosen to be twins: where the
height off the switched crossings is kept their entries are the kept ones, whose links are carried
and whose states have one gauge.

## Main results

* `LinkHomology.Twin.IsThreeStep.exists_isTwinMap`,
  `LinkHomology.Twin.IsThreeStep.exists_isTwinMap_inverse`.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory
open VirtualTangleDiagram (ofLinkDiagram)

/-- States of one height off the switched crossings and of one degree are balanced together if the
crossings correspond with their signs and switches. -/
theorem card_inter_eq_iff_of_equiv {D D' : LinkDiagram} {arc B : Finset (Fin D.numCrossings)}
    {arc' C : Finset (Fin D'.numCrossings)} (e : Fin D.numCrossings ≃ Fin D'.numCrossings)
    (he : ∀ x, D'.isPositive (e x) = D.isPositive x) (harc : ∀ x, e x ∈ arc' ↔ x ∈ arc)
    (hBC : restHeight arc' C = restHeight arc B)
    (hd : (ofLinkDiagram D').stateDegree C = (ofLinkDiagram D).stateDegree B) :
    (C ∩ arc').card = (arc'.filter fun c => D'.isPositive c = false).card ↔
      (B ∩ arc).card = (arc.filter fun c => D.isPositive c = false).card := by
  have key : ∀ (s : Finset (Fin D.numCrossings)) (s' : Finset (Fin D'.numCrossings)),
      (∀ x, e x ∈ s' ↔ x ∈ s) → (s'.filter fun c => D'.isPositive c = false).card =
        (s.filter fun c => D.isPositive c = false).card := fun s s' hs =>
    (Finset.card_equiv e fun x => by simp [hs, he]).symm
  have hn := key arc arc' harc
  have hd' : (C.card : ℤ) - D'.numNegative = (B.card : ℤ) - D.numNegative := hd
  have hall : D'.numNegative = D.numNegative := key Finset.univ Finset.univ fun x => by simp
  rw [hall] at hd'
  have eC := Finset.card_sdiff_add_card_inter C arc'
  have eB := Finset.card_sdiff_add_card_inter B arc
  simp only [restHeight] at hBC
  omega

namespace ReidemeisterThreeData

variable {k : Type*} [CommRing k] {D D' : LinkDiagram} (M : ReidemeisterThreeData D D')
  {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
  {arc : Finset (Fin D.numCrossings)} {arc' : Finset (Fin D'.numCrossings)}
  {B A : Finset (Fin D.numCrossings)} {C : Finset (Fin D'.numCrossings)}

theorem inverseMiddle_image (P : Finset (Fin D.numCrossings)) :
    M.inverseMiddle (P.image M.samePlace) = M.middle P := by
  refine congrArg M.middle (Finset.ext fun x => ?_)
  simp [M.samePlace_injective.mem_finset_image]

/-- A state that is its middle state or differs from it at `a` and `b` has one of these
`1`-smoothed. -/
theorem crossingA_mem_iff_of_middle (hc : M.crossingC ∉ B)
    (h : B = M.middle B ∨ B = M.swapped (M.middle B)) :
    M.crossingA ∈ B ↔ M.crossingB ∉ B := by
  obtain ⟨hab, -, -⟩ := M.crossing_ne
  have hm : M.middle B = insert M.crossingA (B.erase M.crossingB) := if_neg hc
  rcases h with e | e <;> rw [e, hm] <;> simp [swapped, hab, hab.symm]

theorem eq_middle_of_leftLink (h : M.leftLink (M.middle B) B ≠ none) :
    B = M.middle B ∨ B = M.swapped (M.middle B) := by
  rw [leftLink] at h
  split_ifs at h with h₁ h₂
  exacts [.inl h₁, .inr h₂.2, absurd rfl h]

theorem eq_middle_of_rightLink (h : M.rightLink (M.middle B) (B.image M.samePlace) ≠ none) :
    B = M.middle B ∨ B = M.swapped (M.middle B) := by
  have inj := Finset.image_injective M.samePlace_injective
  simp only [rightLink, ← M.image_swapped] at h
  split_ifs at h with h₁ h₂ h₃ h₄
  exacts [.inl (inj h₂), absurd rfl h, .inr (inj h₃), .inl (inj h₄), absurd rfl h]

theorem keptEntry_ne_zero (h : M.keptEntry k hD hD' B C ≠ 0) :
    M.leftLink (M.middle B) B ≠ none ∧ M.rightLink (M.middle B) C ≠ none := by
  constructor <;> refine fun e => h ?_ <;> simp [keptEntry, linkEntry, e]

theorem inverseKeptEntry_ne_zero (h : M.inverseKeptEntry k hD hD' C A ≠ 0) :
    M.leftLink (M.inverseMiddle C) A ≠ none ∧ M.rightLink (M.inverseMiddle C) C ≠ none := by
  constructor <;> refine fun e => h ?_ <;> simp [inverseKeptEntry, linkEntry, e]

variable (hc : M.crossingC ∉ arc) (ha : M.crossingA ∈ arc) (hb : M.crossingB ∈ arc)
  (harc : ∀ x, M.samePlace x ∈ arc' ↔ x ∈ arc)
include hc ha hb harc

/-- A matrix with the kept entries does not lower the height off the switched crossings and has
the kept entries where it keeps it. -/
theorem kept_of_restHeight {F : allStates k hD ⟶ allStates k hD'}
    (hF : ∀ S C, (M.crossingC ∈ S ∨ M.samePlace M.crossingC ∉ C ∨ ¬M.AgreeOutside S C) →
      F S C = M.keptEntry k hD hD' S C) :
    (restHeight arc' C < restHeight arc B → F B C = 0) ∧
      (restHeight arc' C = restHeight arc B → F B C = M.keptEntry k hD hD' B C) := by
  have hkept : restHeight arc' C ≤ restHeight arc B → F B C = M.keptEntry k hD hD' B C := by
    intro hle
    refine hF B C ?_
    by_contra hn
    simp only [not_or, not_not] at hn
    have := M.restHeight_add hc ha hb harc hn.2.2
    simp only [hn.1, hn.2.1, if_true, if_false] at this
    omega
  refine ⟨fun hlt => (hkept hlt.le).trans ?_, fun he => hkept he.le⟩
  by_contra hne
  obtain ⟨hag, hcc⟩ := M.agreeOutside_of_rightLink (M.keptEntry_ne_zero hne).2
  have := M.restHeight_add hc ha hb harc hag
  simp only [hcc] at this
  omega

/-- The inverse likewise. -/
theorem inverseKept_of_restHeight {G : allStates k hD' ⟶ allStates k hD}
    (hG : ∀ C A, (M.samePlace M.crossingC ∈ C ∨ M.crossingC ∉ A ∨ ¬M.AgreeOutside A C) →
      G C A = M.inverseKeptEntry k hD hD' C A) :
    (restHeight arc A < restHeight arc' C → G C A = 0) ∧
      (restHeight arc A = restHeight arc' C → G C A = M.inverseKeptEntry k hD hD' C A) := by
  have hkept : restHeight arc A ≤ restHeight arc' C →
      G C A = M.inverseKeptEntry k hD hD' C A := by
    intro hle
    refine hG C A ?_
    by_contra hn
    simp only [not_or, not_not] at hn
    have := M.restHeight_add hc ha hb harc hn.2.2
    simp only [hn.1, hn.2.1, if_true, if_false] at this
    omega
  refine ⟨fun hlt => (hkept hlt.le).trans ?_, fun he => hkept he.le⟩
  by_contra hne
  obtain ⟨hl, hr⟩ := M.inverseKeptEntry_ne_zero hne
  obtain ⟨P, rfl⟩ : ∃ P : Finset (Fin D.numCrossings), P.image M.samePlace = C :=
    ⟨C.image (Fin.cast M.numCrossings_eq.symm), by
      rw [Finset.image_image]; exact Finset.image_id'⟩
  rw [M.inverseMiddle_image] at hl hr
  have hmem : ∀ x, x ≠ M.crossingA → x ≠ M.crossingB →
      (M.samePlace x ∈ P.image M.samePlace ↔ x ∈ A) := fun x h h' =>
    M.samePlace_injective.mem_finset_image.trans
      ((M.mem_middle h h').symm.trans (M.mem_of_leftLink hl h h').symm)
  have := M.restHeight_add hc ha hb harc (B := A) (C := P.image M.samePlace)
    fun x hx => hmem x (Ne.symm (hx 0)) (Ne.symm (hx 1))
  simp only [hmem _ M.crossing_ne.2.1.symm M.crossing_ne.2.2.symm] at this
  omega

omit hc in
/-- The exchange of `a` and `b` on the places keeps the switched crossings. -/
theorem cornerExchange_mem_iff (x : Fin D.numCrossings) :
    (Equiv.swap M.crossingA M.crossingB).trans (finCongr M.numCrossings_eq) x ∈ arc' ↔ x ∈ arc :=
  (harc _).trans <| by
    rw [Equiv.swap_apply_def]
    split_ifs with h₁ h₂ <;> simp [*]

omit hc in
/-- States of one height off the switched crossings and of one degree are balanced together. -/
theorem card_inter_eq_iff (hBC : restHeight arc' C = restHeight arc B)
    (hd : (ofLinkDiagram D').stateDegree C = (ofLinkDiagram D).stateDegree B) :
    (C ∩ arc').card = (arc'.filter fun c => D'.isPositive c = false).card ↔
      (B ∩ arc).card = (arc.filter fun c => D.isPositive c = false).card :=
  card_inter_eq_iff_of_equiv ((Equiv.swap M.crossingA M.crossingB).trans
    (finCongr M.numCrossings_eq)) M.isPositive_eq (M.cornerExchange_mem_iff ha hb harc) hBC hd

end ReidemeisterThreeData

namespace Twin

/-- Squares side by side, with a scalar, make a square. -/
private theorem comp_smul_eq {k C : Type*} [CommRing k] [Category C] [Preadditive C]
    [Linear k C] {W X Y W' X' Y' : C} {u : W ⟶ W'} {v : X ⟶ X'} {w : Y ⟶ Y'} {f : W ⟶ X}
    {g : X ⟶ Y} {f' : W' ⟶ X'} {g' : X' ⟶ Y'} {c : k} (h₁ : u ≫ f' = f ≫ v)
    (h₂ : v ≫ g' = g ≫ w) : u ≫ (c • (f' ≫ g')) = (c • (f ≫ g)) ≫ w := by
  rw [Linear.comp_smul, Linear.smul_comp, Category.assoc, ← h₂, ← Category.assoc, h₁,
    Category.assoc]

variable {D E : LinkDiagram}

theorem crossing_mem_arc' (τ : Twin D E) (x : Fin D.numCrossings) :
    τ.crossing x ∈ τ.arc' ↔ x ∈ τ.arc := by
  simp [arc']

namespace IsThreeStep

variable {D' E' : LinkDiagram} {τ : Twin D E} {τ' : Twin D' E'}
  {M : ReidemeisterThreeData D D'} {M₂ : ReidemeisterThreeData E E'}
  (h : IsThreeStep τ τ' M M₂) (k : Type*) [CommRing k]
  {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
  {hE : (ofLinkDiagram E).IsPlanar} {hE' : (ofLinkDiagram E').IsPlanar}
include h

/-- In the twins too the corners `a` and `b` are switched and `c` is not. -/
theorem switched :
    M₂.crossingC ∉ τ.arc' ∧ M₂.crossingA ∈ τ.arc' ∧ M₂.crossingB ∈ τ.arc' ∧
      ∀ y, M₂.samePlace y ∈ τ'.arc' ↔ y ∈ τ.arc' := by
  refine ⟨?_, ?_, ?_, fun y => ?_⟩
  · rw [← h.crossing_crossingC, τ.crossing_mem_arc']
    exact h.crossingC_notMem
  · rw [← h.crossing_crossingB, τ.crossing_mem_arc']
    exact h.crossingB_mem
  · rw [← h.crossing_crossingA, τ.crossing_mem_arc']
    exact h.crossingA_mem
  · obtain ⟨x, rfl⟩ := τ.crossing.surjective y
    rw [← h.crossing_samePlace, τ.crossing_mem_arc', τ'.crossing_mem_arc', h.mem_arc_iff]

/-- The kept entries are carried. -/
theorem cylinder_comp_keptEntry (B : Finset (Fin D.numCrossings))
    (C : Finset (Fin D'.numCrossings)) :
    (τ.cylinder k B ≫ M₂.keptEntry k hE hE' (τ.state B) (τ'.state C) :
        StateHom k hD hE' B (τ'.state C)) =
      M.keptEntry k hD hD' B C ≫ τ'.cylinder k C := by
  have hX := M.inSummand_middle B
  have h₁ := (h.carriedLink_leftLink hX B).flip
  have h₂ := h.carriedLink_rightLink hX C
  have hs : M.leftLink (M.middle B) B ≠ none →
      M₂.collapseSign k (τ.state B) = M.collapseSign k B := fun hne => by
    obtain ⟨ha, -, hc⟩ := h.mem_state_corners B
    unfold ReidemeisterThreeData.collapseSign
    refine if_congr ?_ rfl rfl
    rw [hc, ha]
    by_cases hcB : M.crossingC ∈ B
    · simp [hcB]
    · rw [M.crossingA_mem_iff_of_middle hcB (M.eq_middle_of_leftLink hne)]
  rw [ReidemeisterThreeData.keptEntry, ReidemeisterThreeData.keptEntry, ← h.state_middle]
  refine Eq.trans ?_ (comp_smul_eq
    (cylinder_comp_linkEntry (hD' := hE) (hE' := hE) h₁)
    (cylinder_comp_linkEntry (hD' := hE) (hE' := hE') h₂))
  by_cases hne : M.leftLink (M.middle B) B = none
  · rw [h₁.eq_none_iff.1 (by rw [hne]; rfl)]
    simp only [linkEntry, Option.elim_none]
    erw [Limits.zero_comp, smul_zero, smul_zero]
  · rw [hs hne]

/-- States joined by a kept entry have one gauge. -/
theorem gauge_keptEntry {B : Finset (Fin D.numCrossings)} {C : Finset (Fin D'.numCrossings)}
    (hne : M.keptEntry k hD hD' B C ≠ 0) : τ.gauge B + τ'.gauge C = 0 := by
  obtain ⟨hl, hr⟩ := M.keptEntry_ne_zero hne
  rw [h.gauge_leftLink (M.inSummand_middle B) hl, h.gauge_rightLink (M.inSummand_middle B) hr]
  exact (by decide : ∀ z : ZMod 2, z + z = 0) _

/-- The inverse kept entries are carried. -/
theorem cylinder_comp_inverseKeptEntry (C : Finset (Fin D'.numCrossings))
    (A : Finset (Fin D.numCrossings)) :
    (τ'.cylinder k C ≫ M₂.inverseKeptEntry k hE hE' (τ'.state C) (τ.state A) :
        StateHom k hD' hE C (τ.state A)) =
      M.inverseKeptEntry k hD hD' C A ≫ τ.cylinder k A := by
  obtain ⟨P, rfl⟩ : ∃ P : Finset (Fin D.numCrossings), P.image M.samePlace = C :=
    ⟨C.image (Fin.cast M.numCrossings_eq.symm), by
      rw [Finset.image_image]; exact Finset.image_id'⟩
  have hX := M.inSummand_middle P
  have h₁ := (h.carriedLink_rightLink hX (P.image M.samePlace)).flip
  have h₂ := h.carriedLink_leftLink hX A
  have hm : M₂.inverseMiddle (τ'.state (P.image M.samePlace)) = τ.state (M.middle P) := by
    rw [h.state_image, M₂.inverseMiddle_image, h.state_middle]
  have hs : M.rightLink (M.middle P) (P.image M.samePlace) ≠ none →
      M₂.inverseCollapseSign k (τ'.state (P.image M.samePlace)) =
        M.inverseCollapseSign k (P.image M.samePlace) := fun hne => by
    obtain ⟨ha, -, hc⟩ := h.mem_state_corners P
    unfold ReidemeisterThreeData.inverseCollapseSign
    refine if_congr ?_ rfl rfl
    rw [h.state_image, M₂.samePlace_injective.mem_finset_image,
      M₂.samePlace_injective.mem_finset_image, M.samePlace_injective.mem_finset_image,
      M.samePlace_injective.mem_finset_image, hc, ha, not_not]
    by_cases hcP : M.crossingC ∈ P
    · simp [hcP]
    · rw [M.crossingA_mem_iff_of_middle hcP (M.eq_middle_of_rightLink hne), not_not]
  rw [ReidemeisterThreeData.inverseKeptEntry, ReidemeisterThreeData.inverseKeptEntry, hm,
    M.inverseMiddle_image]
  refine Eq.trans ?_ (comp_smul_eq
    (cylinder_comp_linkEntry (hD' := hE') (hE' := hE) h₁)
    (cylinder_comp_linkEntry (hD' := hE) (hE' := hE) h₂))
  by_cases hne : M.rightLink (M.middle P) (P.image M.samePlace) = none
  · rw [h₁.eq_none_iff.1 (by rw [hne]; rfl)]
    simp only [linkEntry, Option.elim_none]
    erw [Limits.zero_comp, smul_zero, smul_zero]
  · rw [hs hne]

/-- States joined by an inverse kept entry have one gauge. -/
theorem gauge_inverseKeptEntry {C : Finset (Fin D'.numCrossings)}
    {A : Finset (Fin D.numCrossings)} (hne : M.inverseKeptEntry k hD hD' C A ≠ 0) :
    τ'.gauge C + τ.gauge A = 0 := by
  obtain ⟨hl, hr⟩ := M.inverseKeptEntry_ne_zero hne
  have hX : M.InSummand (M.inverseMiddle C) := M.inSummand_middle _
  rw [h.gauge_leftLink hX hl, h.gauge_rightLink hX hr]
  exact (by decide : ∀ z : ZMod 2, z + z = 0) _

/-- Bar-Natan's maps of twin third moves can be chosen to be twins, the first carrying points off
the sides along where the height is kept. -/
theorem exists_isTwinMap :
    ∃ (φ : (ofLinkDiagram D).bracket k hD ⟶ (ofLinkDiagram D').bracket k hD')
      (F : allStates k hD ⟶ allStates k hD')
      (φ₂ : (ofLinkDiagram E).bracket k hE ⟶ (ofLinkDiagram E').bracket k hE')
      (F₂ : allStates k hE ⟶ allStates k hE'),
      ((ReidemeisterMove.three M).IsFormalMoveMap k hD hD' φ ∧ IsHomogeneousMap 0 φ ∧
        IsDegreeZero k hD hD' F ∧
        ∀ r S S', chainEntry k hD hD' φ r S S' = F (layerState S) (layerState S')) ∧
      ((ReidemeisterMove.three M₂).IsFormalMoveMap k hE hE' φ₂ ∧ IsHomogeneousMap 0 φ₂ ∧
        IsDegreeZero k hE hE' F₂ ∧
        ∀ r S S', chainEntry k hE hE' φ₂ r S S' = F₂ (layerState S) (layerState S')) ∧
      IsTwinMap τ τ' k F F₂ ∧ ∀ p q, ¬M.IsSidePoint p → ¬M.IsSidePoint q →
        CarriesPairKept τ.arc τ'.arc F p q (M.slidPoint p) (M.slidPoint q) := by
  classical
  obtain ⟨φ, F, hF, hFe, hφ, hφh, hk⟩ := M.exists_kept_map k hD hD'
  obtain ⟨φ₂, F₂, hF₂, hFe₂, hφ₂, hφh₂, hk₂⟩ := M₂.exists_kept_map k hE hE'
  obtain ⟨hc₂, ha₂, hb₂, harc₂⟩ := h.switched
  have P := fun B C => M.kept_of_restHeight h.crossingC_notMem h.crossingA_mem h.crossingB_mem
    h.mem_arc_iff (B := B) (C := C) hk
  have P₂ := fun B C => M₂.kept_of_restHeight hc₂ ha₂ hb₂ harc₂ (B := B) (C := C) hk₂
  have carried : ∀ {p q}, ¬M.IsSidePoint p → ¬M.IsSidePoint q → ∀ B C,
      restHeight τ'.arc C ≤ restHeight τ.arc B → tubeEnd k hD B p q ≫ F B C =
        (F B C ≫ tubeEnd k hD' C (M.slidPoint p) (M.slidPoint q) : StateHom k hD hD' B C) := by
    intro p q hp hq B C hle
    rcases hle.lt_or_eq with hlt | he
    · rw [(P B C).1 hlt]; simp
    · rw [(P B C).2 he]; exact M.tubeEnd_comp_keptEntry hp hq B C
  refine ⟨φ, F, φ₂, F₂, ⟨hφ, hφh, hF, hFe⟩, ⟨hφ₂, hφh₂, hF₂, hFe₂⟩,
    ⟨fun B C => (P B C).1, fun B C => (P₂ B C).1, fun B C hB he hC => ?_, 1, fun B C _ he => ?_⟩,
    fun p q hp hq => ⟨carried hp hp, carried hp hq, carried hq hq⟩⟩
  · refine hF B C fun hd => hC ?_
    exact (M.card_inter_eq_iff h.crossingA_mem h.crossingB_mem h.mem_arc_iff he
      (hd.trans (add_zero _))).2 hB
  · rw [(P B C).2 he, (P₂ _ _).2 (by simpa using he), h.cylinder_comp_keptEntry k (hD' := hD')]
    by_cases hz : M.keptEntry k hD hD' B C = 0
    · simp [hz]
    · simp [sign, h.gauge_keptEntry k hz]

/-- The inverses can be chosen to be twins. -/
theorem exists_isTwinMap_inverse :
    ∃ (φ : (ofLinkDiagram D').bracket k hD' ⟶ (ofLinkDiagram D).bracket k hD)
      (G : allStates k hD' ⟶ allStates k hD)
      (φ₂ : (ofLinkDiagram E').bracket k hE' ⟶ (ofLinkDiagram E).bracket k hE)
      (G₂ : allStates k hE' ⟶ allStates k hE),
      ((ReidemeisterMove.three M).IsFormalInverseMoveMap k hD hD' φ ∧ IsHomogeneousMap 0 φ ∧
        IsDegreeZero k hD' hD G ∧
        ∀ r S S', chainEntry k hD' hD φ r S S' = G (layerState S) (layerState S')) ∧
      ((ReidemeisterMove.three M₂).IsFormalInverseMoveMap k hE hE' φ₂ ∧ IsHomogeneousMap 0 φ₂ ∧
        IsDegreeZero k hE' hE G₂ ∧
        ∀ r S S', chainEntry k hE' hE φ₂ r S S' = G₂ (layerState S) (layerState S')) ∧
      IsTwinMap τ' τ k G G₂ ∧ ∀ p q, ¬M.IsSidePoint p → ¬M.IsSidePoint q →
        CarriesPairKept τ'.arc τ.arc G (M.slidPoint p) (M.slidPoint q) p q := by
  classical
  obtain ⟨φ, G, hG, hGe, hφ, hφh, hk⟩ := M.exists_inverse_kept_map k hD hD'
  obtain ⟨φ₂, G₂, hG₂, hGe₂, hφ₂, hφh₂, hk₂⟩ := M₂.exists_inverse_kept_map k hE hE'
  obtain ⟨hc₂, ha₂, hb₂, harc₂⟩ := h.switched
  have P := fun C A => M.inverseKept_of_restHeight h.crossingC_notMem h.crossingA_mem
    h.crossingB_mem h.mem_arc_iff (C := C) (A := A) hk
  have P₂ := fun C A => M₂.inverseKept_of_restHeight hc₂ ha₂ hb₂ harc₂ (C := C) (A := A) hk₂
  have carried : ∀ {p q}, ¬M.IsSidePoint p → ¬M.IsSidePoint q → ∀ C A,
      restHeight τ.arc A ≤ restHeight τ'.arc C →
      tubeEnd k hD' C (M.slidPoint p) (M.slidPoint q) ≫ G C A =
        (G C A ≫ tubeEnd k hD A p q : StateHom k hD' hD C A) := by
    intro p q hp hq C A hle
    rcases hle.lt_or_eq with hlt | he
    · rw [(P C A).1 hlt]; simp
    · rw [(P C A).2 he]; exact M.tubeEnd_comp_inverseKeptEntry hp hq C A
  refine ⟨φ, G, φ₂, G₂, ⟨hφ, hφh, hG, hGe⟩, ⟨hφ₂, hφh₂, hG₂, hGe₂⟩,
    ⟨fun C A => (P C A).1, fun C A => (P₂ C A).1, fun C A hC he hA => ?_, 1, fun C A _ he => ?_⟩,
    fun p q hp hq => ⟨carried hp hp, carried hp hq, carried hq hq⟩⟩
  · refine hG C A fun hd => hA ?_
    exact (M.card_inter_eq_iff h.crossingA_mem h.crossingB_mem h.mem_arc_iff he.symm
      (hd.trans (add_zero _)).symm).1 hC
  · rw [(P C A).2 he, (P₂ _ _).2 (by simpa using he), h.cylinder_comp_inverseKeptEntry k (hD := hD)]
    by_cases hz : M.inverseKeptEntry k hD hD' C A = 0
    · simp [hz]
    · simp [sign, h.gauge_inverseKeptEntry k hz]

end IsThreeStep

end Twin

end Canon.LinkHomology
