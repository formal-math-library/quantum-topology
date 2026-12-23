import Canon.Other.Proofs.Lemmas.LinkHomology.ReidemeisterTwo.Identify

/-!
# Parts of brackets that are identified by a transfer

When the crossings outside two resolved sets and the circles of all corresponding states
correspond, `transferChains` is a bijection of generators of the two parts that keeps height and
degree and commutes with the components of the differentials inside the parts.
-/

namespace Canon.LinkHomology

open UnorientedDiagram KhovanovGenerator

variable {R : Type*} [CommRing R] {D D' : UnorientedDiagram}

/-- A crossing map `e` and a point map `φ` that identify the resolution `E` of `S` in `D` with
the resolution `F` of `S'` in `D'`, the crossings outside keeping their order. -/
structure IsPartEquiv (S E : Finset (Fin D.numCrossings)) (S' F : Finset (Fin D'.numCrossings))
    (e : Fin D.numCrossings → Fin D'.numCrossings) (φ : MarkedPoint D → MarkedPoint D') :
    Prop where
  injective : Function.Injective e
  mem_image : ∀ c', c' ∉ S' → ∃ c, c ∉ S ∧ e c = c'
  not_mem : ∀ c, c ∉ S → e c ∉ S'
  lt_iff : ∀ c d, e c < e d ↔ c < d
  lt_resolved : ∀ c, c ∉ S → (∀ x ∈ S, c < x) ∧ ∀ x' ∈ S', e c < x'
  subset : E ⊆ S
  subset' : F ⊆ S'
  card_eq : E.card = F.card
  circlesAgree : ∀ B B', B ∩ S = E → B' ∩ S' = F → B' \ S' = (B \ S).image e → CirclesAgree φ B B'
  cover : ∀ q, ∃ p, ∀ B B', B ∩ S = E → B' ∩ S' = F → B' \ S' = (B \ S).image e →
    markedCircle q B' = markedCircle (φ p) B'
  slots : ∀ c, c ∉ S → ∃ i j : Fin 4, (i = 0 ∧ j = 2 ∨ i = 2 ∧ j = 0) ∧
    ∀ B B', B ∩ S = E → B' ∩ S' = F → B' \ S' = (B \ S).image e →
      markedCircle (φ (.inl (c, 0))) B' = markedCircle (.inl (e c, i)) B' ∧
        markedCircle (φ (.inl (c, 2))) B' = markedCircle (.inl (e c, j)) B'

namespace IsPartEquiv

variable {S E : Finset (Fin D.numCrossings)} {S' F : Finset (Fin D'.numCrossings)}
  {e : Fin D.numCrossings → Fin D'.numCrossings} {φ : MarkedPoint D → MarkedPoint D'}

/-- `g'` is the generator that corresponds to `g`. -/
structure Transferred (S E : Finset (Fin D.numCrossings)) (S' F : Finset (Fin D'.numCrossings))
    (e : Fin D.numCrossings → Fin D'.numCrossings) (φ : MarkedPoint D → MarkedPoint D')
    (g : KhovanovGenerator D) (g' : KhovanovGenerator D') : Prop where
  inter_eq : g.state ∩ S = E
  inter_eq' : g'.state ∩ S' = F
  sdiff_eq : g'.state \ S' = (g.state \ S).image e
  label_eq : ∀ p, g'.label (markedCircle (φ p) g'.state) = g.label (markedCircle p g.state)

theorem Transferred.mem_iff (h : IsPartEquiv S E S' F e φ) {g : KhovanovGenerator D}
    {g' : KhovanovGenerator D'} (hg : Transferred S E S' F e φ g g') {c : Fin D.numCrossings}
    (hc : c ∉ S) : e c ∈ g'.state ↔ c ∈ g.state := by
  have := Finset.ext_iff.1 hg.sdiff_eq (e c)
  simp only [Finset.mem_sdiff, h.not_mem c hc, not_false_eq_true, and_true,
    Finset.mem_image] at this
  rw [this]
  exact ⟨fun ⟨d, ⟨hd, _⟩, e'⟩ => h.injective e' ▸ hd, fun hd => ⟨c, ⟨hd, hc⟩, rfl⟩⟩

theorem exists_transferred (h : IsPartEquiv S E S' F e φ) (g : KhovanovGenerator D)
    (hg : g.state ∩ S = E) :
    ∃ g', Transferred S E S' F e φ g g' ∧
      transferChains R S E S' F e φ (Pi.single g 1) = Pi.single g' 1 := by
  let B' := (g.state \ S).image e ∪ F
  have hdisj : Disjoint ((g.state \ S).image e) S' := by
    rw [Finset.disjoint_left]
    intro c hc
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
    exact h.not_mem d (Finset.mem_sdiff.1 hd).2
  have hF : B' ∩ S' = F := by
    rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.1 hdisj,
      Finset.empty_union, Finset.inter_eq_left.2 h.subset']
  have hB' : B' \ S' = (g.state \ S).image e := by
    rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hdisj,
      Finset.sdiff_eq_empty_iff_subset.2 h.subset', Finset.union_empty]
  obtain ⟨g', hs, hl, hT⟩ := exists_transferChains_single (R := R) (e := e) (φ := φ) g hg hF hB'
    (fun p q => (h.circlesAgree g.state B' hg hF hB' p q).1)
    (fun q => (h.cover q).imp fun _ hp => hp g.state B' hg hF hB')
  exact ⟨g', ⟨hg, hs ▸ hF, hs ▸ hB', hl⟩, hT⟩

theorem exists_transferred_left (h : IsPartEquiv S E S' F e φ) (g' : KhovanovGenerator D')
    (hg' : g'.state ∩ S' = F) : ∃ g, Transferred S E S' F e φ g g' := by
  let B := Finset.univ.filter (fun c => c ∉ S ∧ e c ∈ g'.state) ∪ E
  have hE : B ∩ S = E := by
    ext c
    simp only [B, Finset.mem_inter, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ => h1.resolve_left fun h3 => h3.1 h2, fun hc => ⟨Or.inr hc, h.subset hc⟩⟩
  have hB : g'.state \ S' = (B \ S).image e := by
    ext c'
    simp only [B, Finset.mem_sdiff, Finset.mem_image, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hc, hS⟩
      obtain ⟨c, hcS, rfl⟩ := h.mem_image c' hS
      exact ⟨c, ⟨Or.inl ⟨hcS, hc⟩, hcS⟩, rfl⟩
    · rintro ⟨c, ⟨hc | hc, hcS⟩, rfl⟩
      · exact ⟨hc.2, h.not_mem c hcS⟩
      · exact absurd (h.subset hc) hcS
  obtain ⟨g, hgs, hl⟩ := exists_generator B (fun p => g'.label (markedCircle (φ p) g'.state))
    fun p q hpq => congrArg g'.label ((h.circlesAgree B g'.state hE hg' hB p q).2 hpq)
  exact ⟨g, hgs ▸ hE, hg', hgs ▸ hB, fun p => (hl p).symm⟩

theorem Transferred.eq (h : IsPartEquiv S E S' F e φ) {g : KhovanovGenerator D}
    {g₁ g₂ : KhovanovGenerator D'} (h₁ : Transferred S E S' F e φ g g₁)
    (h₂ : Transferred S E S' F e φ g g₂) : g₁ = g₂ := by
  have hs : g₁.state = g₂.state :=
    eq_of_inter_sdiff h₁.inter_eq' h₁.sdiff_eq h₂.inter_eq' h₂.sdiff_eq
  refine generator_ext hs fun q => ?_
  obtain ⟨p, hp'⟩ := h.cover q
  have hp := hp' g.state g₁.state h₁.inter_eq h₁.inter_eq' h₁.sdiff_eq
  obtain ⟨B, l⟩ := g₂
  obtain rfl : g₁.state = B := hs
  rw [hp]
  exact (h₁.label_eq p).trans (h₂.label_eq p).symm

theorem Transferred.eq_left (h : IsPartEquiv S E S' F e φ) {g₁ g₂ : KhovanovGenerator D}
    {g' : KhovanovGenerator D'} (h₁ : Transferred S E S' F e φ g₁ g')
    (h₂ : Transferred S E S' F e φ g₂ g') : g₁ = g₂ :=
  generator_ext (eq_of_inter_sdiff h₁.inter_eq
      (Finset.image_injective h.injective (h₁.sdiff_eq.symm.trans h₂.sdiff_eq)) h₂.inter_eq rfl)
    fun p => (h₁.label_eq p).symm.trans (h₂.label_eq p)

theorem transfer_single_of_ne {g : KhovanovGenerator D} (hg : g.state ∩ S ≠ E) :
    transferChains R S E S' F e φ (Pi.single g 1) = 0 := by
  funext k
  simp only [transferChains, mulVecLin_single, Pi.zero_apply]
  exact if_neg fun h' => hg h'.1

theorem transfer_apply (h : IsPartEquiv S E S' F e φ) (v : KhovanovGenerator D → R)
    {g : KhovanovGenerator D} {g' : KhovanovGenerator D'} (hg : Transferred S E S' F e φ g g') :
    transferChains R S E S' F e φ v g' = v g := by
  refine apply_eq_of_single ?_ (fun k hk => ?_) v
  · obtain ⟨k', hk', hT⟩ := h.exists_transferred (R := R) g hg.inter_eq
    rw [hT, hg.eq h hk', Pi.single_eq_same]
  · by_cases hkE : k.state ∩ S = E
    · obtain ⟨k', hk', hT⟩ := h.exists_transferred (R := R) k hkE
      rw [hT, Pi.single_eq_of_ne]
      rintro rfl
      exact hk (hk'.eq_left h hg)
    · rw [transfer_single_of_ne hkE, Pi.zero_apply]

theorem transfer_apply_eq_zero (v : KhovanovGenerator D → R) {g' : KhovanovGenerator D'}
    (hg' : g'.state ∩ S' ≠ F) : transferChains R S E S' F e φ v g' = 0 := by
  refine apply_eq_zero_of_single (fun g => ?_) v
  simp only [transferChains, mulVecLin_single]
  exact if_neg fun h' => hg' h'.2.1

theorem injOn (h : IsPartEquiv S E S' F e φ) :
    Set.InjOn (transferChains R S E S' F e φ) (resolutionPart R D S E) := by
  intro v hv w hw hvw
  funext g
  by_cases hg : g.state ∩ S = E
  · obtain ⟨g', hg', -⟩ := h.exists_transferred (R := R) g hg
    rw [← h.transfer_apply v hg', ← h.transfer_apply w hg', hvw]
  · rw [hv g hg, hw g hg]

theorem map_part (h : IsPartEquiv S E S' F e φ) :
    (resolutionPart R D S E).map (transferChains R S E S' F e φ) = resolutionPart R D' S' F := by
  refine le_antisymm ?_ fun w hw => ?_
  · rintro _ ⟨v, -, rfl⟩ g' hg'
    exact transfer_apply_eq_zero v hg'
  · classical
    refine ⟨fun g => if hg : g.state ∩ S = E then
      w (h.exists_transferred (R := R) g hg).choose else 0, fun g hg => dif_neg hg, funext ?_⟩
    intro g'
    by_cases hg' : g'.state ∩ S' = F
    · obtain ⟨g, hg⟩ := h.exists_transferred_left g' hg'
      rw [h.transfer_apply _ hg, dif_pos hg.inter_eq]
      exact congrArg w ((h.exists_transferred (R := R) g hg.inter_eq).choose_spec.1.eq h hg)
    · rw [transfer_apply_eq_zero _ hg', hw g' hg']

theorem Transferred.card_eq (h : IsPartEquiv S E S' F e φ) {g : KhovanovGenerator D}
    {g' : KhovanovGenerator D'} (hg : Transferred S E S' F e φ g g') :
    g'.state.card = g.state.card := by
  rw [← Finset.card_sdiff_add_card_inter g'.state S', ← Finset.card_sdiff_add_card_inter g.state S,
    hg.sdiff_eq, hg.inter_eq, hg.inter_eq', Finset.card_image_of_injective _ h.injective, h.card_eq]

theorem Transferred.degree_eq (h : IsPartEquiv S E S' F e φ) {g : KhovanovGenerator D}
    {g' : KhovanovGenerator D'} (hg : Transferred S E S' F e φ g g') :
    g'.bracketHeight = g.bracketHeight ∧ g'.bracketDegree = g.bracketDegree := by
  have hcard : (g'.state.card : ℤ) = g.state.card := by rw [hg.card_eq h]
  refine ⟨hcard, ?_⟩
  have hA := h.circlesAgree g.state g'.state hg.inter_eq hg.inter_eq' hg.sdiff_eq
  choose π hπ using markedCircle_surjective (D := D) g.state
  let G : D.Circle g.state → D'.Circle g'.state := fun C => markedCircle (φ (π C)) g'.state
  have hbij : Function.Bijective G := by
    refine ⟨fun C C' hCC => ?_, fun C' => ?_⟩
    · rw [← hπ C, ← hπ C']
      exact (hA _ _).1 hCC
    · obtain ⟨q, rfl⟩ := markedCircle_surjective _ C'
      obtain ⟨p, hp'⟩ := h.cover q
      have hp := hp' g.state g'.state hg.inter_eq hg.inter_eq' hg.sdiff_eq
      refine ⟨markedCircle p g.state, ?_⟩
      rw [hp]
      exact (hA _ p).2 (hπ _)
  have hsum : ∑ C', (g'.label C').degree = ∑ C, (g.label C).degree :=
    (Fintype.sum_bijective G hbij _ _ fun C => by
      have := hg.label_eq (π C)
      rw [hπ] at this
      exact (congrArg KhovanovLabel.degree this).symm).symm
  rw [bracketDegree, bracketDegree, hsum, hcard]

theorem raisesBidegree (h : IsPartEquiv S E S' F e φ) :
    RaisesBidegree R (transferChains R S E S' F e φ) 0 := fun g => by
  by_cases hg : g.state ∩ S = E
  · obtain ⟨g', hg', hT⟩ := h.exists_transferred (R := R) g hg
    rw [hT, add_zero]
    exact single_mem_supportedChains (hg'.degree_eq h) 1
  · rw [transfer_single_of_ne hg]
    exact Submodule.zero_mem _

theorem not_mem_of_inter {B : Finset (Fin D.numCrossings)} {c : Fin D.numCrossings}
    (hB : B ∩ S = E) (hc : c ∉ B) (hE : insert c B ∩ S = E) : c ∉ S := fun hcS => hc
  (Finset.mem_of_mem_inter_left
    (hB.symm ▸ hE ▸ Finset.mem_inter.2 ⟨Finset.mem_insert_self c B, hcS⟩))

theorem card_later (h : IsPartEquiv S E S' F e φ) {g : KhovanovGenerator D}
    {g' : KhovanovGenerator D'} (hg : Transferred S E S' F e φ g g') {c : Fin D.numCrossings}
    (hc : c ∉ S) :
    (g'.state.filter fun b => e c < b).card = (g.state.filter fun b => c < b).card := by
  obtain ⟨hlt, hlt'⟩ := h.lt_resolved c hc
  have split : ∀ {n} (B T : Finset (Fin n)) (p : Fin n → Prop) [DecidablePred p],
      (∀ x ∈ T, p x) → (B.filter p).card = ((B \ T).filter p).card + (B ∩ T).card := by
    intro n B T p _ hp
    have : (B ∩ T).filter p = B ∩ T :=
      Finset.filter_true_of_mem fun x hx => hp x (Finset.mem_inter.1 hx).2
    conv_lhs => rw [← Finset.sdiff_union_inter B T]
    rw [Finset.filter_union, this, Finset.card_union_of_disjoint]
    exact (Finset.disjoint_sdiff_inter B T).mono_left (Finset.filter_subset _ _)
  rw [split g'.state S' _ hlt', split g.state S _ hlt, hg.inter_eq, hg.inter_eq', h.card_eq,
    hg.sdiff_eq, Finset.filter_image, Finset.card_image_of_injective _ h.injective]
  simp only [h.lt_iff]

/-- The transfer commutes with the differentials inside the parts, for every deformation. -/
theorem transfer_proj_d_proj (h : IsPartEquiv S E S' F e φ) (hD : D.IsPlanar) (η τ : R) :
    transferChains R S E S' F e φ ∘ₗ supportProjection R D (fun g => g.state ∩ S = E) ∘ₗ
        bracketDifferential R D η τ ∘ₗ supportProjection R D (fun g => g.state ∩ S = E) =
      (supportProjection R D' (fun g => g.state ∩ S' = F) ∘ₗ bracketDifferential R D' η τ ∘ₗ
        supportProjection R D' (fun g => g.state ∩ S' = F)) ∘ₗ transferChains R S E S' F e φ := by
  refine LinearMap.ext fun v => eqOn_supportedChains (P := fun _ => True)
    (fun g _ => ?_) (fun g hg => absurd trivial hg)
  simp only [LinearMap.comp_apply]
  by_cases hg : g.state ∩ S = E
  swap
  · simp only [supportProjection_single, if_neg hg, map_zero, transfer_single_of_ne hg]
  obtain ⟨g', hg', hT⟩ := h.exists_transferred (R := R) g hg
  simp only [hT, supportProjection_single, if_pos hg, if_pos hg'.inter_eq']
  funext k'
  by_cases hk' : k'.state ∩ S' = F
  swap
  · rw [transfer_apply_eq_zero _ hk', supportProjection_apply, if_neg hk']
  obtain ⟨k, hk⟩ := h.exists_transferred_left k' hk'
  rw [h.transfer_apply _ hk, supportProjection_apply, supportProjection_apply, if_pos hk',
    if_pos hk.inter_eq, bracketDifferential_single, bracketDifferential_single]
  by_cases H : ∃ c, c ∉ g.state ∧ k.state = insert c g.state
  · obtain ⟨c, hc, hkc⟩ := H
    have hcS : c ∉ S := not_mem_of_inter hg hc (hkc ▸ hk.inter_eq)
    have hc' : e c ∉ g'.state := fun h' => hc ((hg'.mem_iff h hcS).1 h')
    have hkc' : k'.state = insert (e c) g'.state := by
      refine eq_of_inter_sdiff hk' hk.sdiff_eq ?_ ?_
      · rw [Finset.insert_inter_of_notMem (h.not_mem c hcS), hg'.inter_eq']
      · rw [Finset.insert_sdiff_of_notMem _ (h.not_mem c hcS), hg'.sdiff_eq, hkc,
          Finset.insert_sdiff_of_notMem _ hcS, Finset.image_insert]
    obtain ⟨i, j, hij, hs⟩ := h.slots c hcS
    obtain ⟨hg₀, hg₂⟩ := hs _ _ hg hg'.inter_eq' hg'.sdiff_eq
    obtain ⟨hk₀, hk₂⟩ := hs _ _ hk.inter_eq hk' hk.sdiff_eq
    rw [differentialCoeff_of_insert hc hkc, differentialCoeff_of_insert hc' hkc',
      h.card_later hg' hcS]
    refine congrArg _ (edgeCoeff_transport_circles
      (h.circlesAgree _ _ hg hg'.inter_eq' hg'.sdiff_eq)
      (h.circlesAgree _ _ hk.inter_eq hk' hk.sdiff_eq) hg'.label_eq hk.label_eq
      (hij.imp id fun hij => ⟨hij.1, hij.2, fun hne => ?_⟩) hg₀ hg₂ hk₀ hk₂ fun q => ?_).symm
    · have hm := (hD.isMerge_or_isMerge hc).resolve_right fun h' =>
        hne ((markedCircle_inl_eq_iff g.state).2 h'.1)
      exact (markedCircle_inl_eq_iff k.state).2 (hkc ▸ hm.2.rel)
    · obtain ⟨p, hp⟩ := h.cover q
      exact Or.inl ⟨p, hp _ _ hg hg'.inter_eq' hg'.sdiff_eq, hp _ _ hk.inter_eq hk' hk.sdiff_eq⟩
  · push Not at H
    rw [differentialCoeff_eq_zero_of_forall H]
    refine (differentialCoeff_eq_zero_of_forall fun c' hc' hkc' => ?_).symm
    have hcS' : c' ∉ S' := not_mem_of_inter hg'.inter_eq' hc' (hkc' ▸ hk')
    obtain ⟨c, hcS, rfl⟩ := h.mem_image c' hcS'
    refine H c (fun h' => hc' ((hg'.mem_iff h hcS).2 h')) ?_
    refine eq_of_inter_sdiff hk.inter_eq rfl ?_ ?_
    · rw [Finset.insert_inter_of_notMem hcS, hg]
    · refine Finset.image_injective h.injective ?_
      rw [← hk.sdiff_eq, hkc', Finset.insert_sdiff_of_notMem _ (h.not_mem c hcS), hg'.sdiff_eq,
        Finset.insert_sdiff_of_notMem _ hcS, Finset.image_insert]

/-- The transfer commutes with the components of the differentials inside the parts. -/
theorem transfer_differentialComponent (h : IsPartEquiv S E S' F e φ) (hD : D.IsPlanar) :
    transferChains R S E S' F e φ ∘ₗ differentialComponent R D S E E =
      differentialComponent R D' S' F F ∘ₗ transferChains R S E S' F e φ :=
  h.transfer_proj_d_proj hD 0 0

end IsPartEquiv

end Canon.LinkHomology
