import Canon.Other.Proofs.Lemmas.LinkHomology.Invariance.ReidemeisterOne
import Canon.Other.Proofs.Lemmas.LinkHomology.MoveMaps.HeightSign
import Canon.Other.Proofs.Lemmas.LinkHomology.MoveMaps.MirrorDual

/-!
# The chain maps of a first move

For a curl whose `0`-resolution cuts off a small circle `ρ₁` is the section of the projection to
the coordinate `x` on that circle. The other curl is the mirror image of such a one, and up to one
global sign the dual of that projection is `v ↦ ± v ⊗ 1`.
-/

namespace Canon.LinkHomology.ReidemeisterOneData

open LinearMap KhovanovGenerator UnorientedDiagram

variable {R : Type*} [CommRing R] {D D' : LinkDiagram} (M : ReidemeisterOneData D D')

theorem old_strictMono : StrictMono M.old := fun _ _ h => h

theorem old_lt_crossing (c : Fin D.numCrossings) : M.old c < M.crossing := c.castSucc_lt_last

theorem numSigns :
    D'.numPositive = D.numPositive + (if (M.s : ℕ) % 2 = 0 then 1 else 0) ∧
      D'.numNegative = D.numNegative + (if (M.s : ℕ) % 2 = 0 then 0 else 1) := by
  have hp : D'.isPositive M.crossing = decide ((M.s : ℕ) % 2 = 0) :=
    LinkDiagram.isPositive_of_isKink M.isKink
  have hcount : ∀ b, (Finset.univ.filter fun x => D'.isPositive x = b).card =
      (Finset.univ.filter fun x => D.isPositive x = b).card +
        if D'.isPositive M.crossing = b then 1 else 0 := fun b => by
    rw [Finset.card_filter, Finset.card_filter]
    refine ((finCongr M.numCrossings_eq).sum_comp _).symm.trans
      ((Fin.sum_univ_castSucc _).trans ?_)
    simp only [finCongr_apply, crossing, M.isPositive_eq]
    rfl
  constructor
  · rw [LinkDiagram.numPositive, LinkDiagram.numPositive, hcount, hp]
    simp
  · rw [LinkDiagram.numNegative, LinkDiagram.numNegative, hcount, hp]
    rcases Nat.mod_two_eq_zero_or_one (M.s : ℕ) with h | h <;> simp [h]

theorem isSplitKink (hs : (M.s : ℕ) % 2 = 0) :
    D'.IsSplitKink D.toUnorientedDiagram M.old M.crossing M.s :=
  ⟨M.isKink, (by decide : ∀ r : Fin 4, (r : ℕ) % 2 = 0 → r = 0 ∨ r = 2) _ hs, M.isErasure,
    M.old_strictMono, M.old_lt_crossing⟩

theorem corresponds_iff (hs : (M.s : ℕ) % 2 = 0)
    (v : KhovanovGenerator D.toUnorientedDiagram → R)
    (w : KhovanovGenerator D'.toUnorientedDiagram → R) :
    M.Corresponds R v w ↔ w = (M.isSplitKink hs).section₁ (0 : R) 0 v := by
  set h := M.isSplitKink hs
  rw [Corresponds, if_pos hs, ← h.differentialComponent_eq_crossing]
  constructor
  · rintro ⟨y, rfl, hw⟩
    have hmem := (h.mem_kernel_iff (kinkTensor R M.old M.crossing M.s .one y +
      kinkTensor R M.old M.crossing M.s .x v)).1
      ⟨(h.mem_resolutionPart_zero _).2 (by simp [h.coord_kinkTensor]), LinearMap.mem_ker.2 hw⟩
    rw [hmem]
    simp [h.coord_kinkTensor]
  · rintro rfl
    refine ⟨-h.mergeX (0 : R) 0 v, by simp [IsSplitKink.section₁, sub_eq_add_neg, add_comm], ?_⟩
    exact LinearMap.mem_ker.1 ((h.mem_kernel_iff _).2
      (by rw [(h.coord_section₁ (hh := (0 : R)) (t := 0) v).2.2])).2

theorem exists_extensionPair_of_even (hD' : D'.IsPlanar) (hs : (M.s : ℕ) % 2 = 0) :
    IsExtensionPair (M.Corresponds R) ((M.isSplitKink hs).section₁ 0 0)
      ((M.isSplitKink hs).coord (some .x)) := by
  set h := M.isSplitKink hs
  obtain ⟨hpos, hneg⟩ := M.numSigns
  rw [if_pos hs] at hpos hneg
  exact
    { isChainMap := isKhovanovChainMap_of_raisesBidegree (h.raisesBidegree_section₁ hD')
        (by simp [hneg]) (by simp [hpos, hneg]) (h.differential_section₁ hD')
      isChainMap_inv := isKhovanovChainMap_of_raisesBidegree h.raisesBidegree_coord_x
        (by simp [hneg]) (by simp [hpos, hneg]) fun v => (h.coord_some_differential .x v).symm
      homotopic_left := by rw [h.coord_x_comp_section₁]; exact AreChainHomotopic.refl
      homotopic_right := ⟨_, h.sub_section₁_coord_x⟩
      map_eq := fun v w hvw => ((M.corresponds_iff hs v w).1 hvw).symm
      inv_eq := fun v w hvw => by
        rw [(M.corresponds_iff hs v w).1 hvw]
        exact (h.coord_section₁ (hh := (0 : R)) (t := 0) v).2.2
      exists_left := fun y => ⟨_, (M.corresponds_iff hs _ _).2 rfl⟩
      exists_right := fun v => ⟨v, (M.corresponds_iff hs _ _).2 rfl⟩ }

/-- The mirror image of a first move. -/
def mirror : ReidemeisterOneData D.mirror D'.mirror where
  numCrossings_eq := M.numCrossings_eq
  s := M.s - D'.mirrorShift M.crossing
  isKink := by
    show D'.mirror.edge (M.crossing, M.s - D'.mirrorShift M.crossing) = _
    refine (D'.mirror_edge_sub (M.crossing, M.s)).trans ?_
    rw [show D'.edge (M.crossing, M.s) = (M.crossing, M.s + 1) from M.isKink]
    exact Prod.ext rfl ((by decide : ∀ u k : Fin 4, u + 1 - k = u - k + 1) _ _)
  isErasure := M.isErasure.rotate _ _ fun c => by
    show (if D'.isPositive (M.old c) then (3 : Fin 4) else 1) = if D.isPositive c then 3 else 1
    rw [M.isPositive_eq c]
    rfl
  isPositive_eq c := congrArg (! ·) (M.isPositive_eq c)

theorem mirror_s_even (hs : (M.s : ℕ) % 2 = 1) : (M.mirror.s : ℕ) % 2 = 0 :=
  (by decide : ∀ u k : Fin 4, (u : ℕ) % 2 = 1 → (k : ℕ) % 2 = 1 → ((u - k : Fin 4) : ℕ) % 2 = 0)
    _ _ hs (LinkDiagram.mirrorShift_mod _)

theorem mirrorPoint_mapPoint (p : MarkedPoint D.mirror.toUnorientedDiagram) :
    mirrorPoint D' (mapPoint M.mirror.old (kinkPoint M.mirror.crossing M.mirror.s) p) =
      mapPoint M.old (kinkPoint M.crossing M.s) (mirrorPoint D p) := by
  rcases p with ⟨c, r⟩ | i
  · show Sum.inl (M.old c, r + if D'.isPositive (M.old c) then 3 else 1) =
      Sum.inl (M.old c, r + if D.isPositive c then (3 : Fin 4) else 1)
    rw [M.isPositive_eq c]
    rfl
  · show mirrorPoint D' (kinkPoint M.mirror.crossing M.mirror.s i) = kinkPoint M.crossing M.s i
    by_cases hi : (i : ℕ) < D'.numFreeCircles
    · simp only [kinkPoint]
      rw [dif_pos (show (i : ℕ) < D'.mirror.numFreeCircles from hi), dif_pos hi]
      rfl
    · simp only [kinkPoint]
      rw [dif_neg (show ¬(i : ℕ) < D'.mirror.numFreeCircles from hi), dif_neg hi]
      refine congrArg Sum.inl (Prod.ext rfl ?_)
      exact (by decide : ∀ u k : Fin 4, u - k + 2 + k = u + 2) M.s (D'.mirrorShift M.crossing)

open Finset in
theorem sdiff_compl_eq_image {n m : ℕ} {a : Fin m} {e : Fin n → Fin m}
    (he : Function.Injective e) (hr : ∀ c, c ≠ a ↔ ∃ d, e d = c)
    (B : Finset (Fin m)) (B₀ : Finset (Fin n)) :
    Bᶜ \ {a} = B₀ᶜ.image e ↔ B \ {a} = B₀.image e := by
  have key : ∀ (X : Finset (Fin m)) (Y : Finset (Fin n)),
      X \ {a} = Y.image e ↔ ∀ d, e d ∈ X ↔ d ∈ Y := fun X Y => by
    constructor
    · intro h d
      have := Finset.ext_iff.1 h (e d)
      simpa [(hr (e d)).2 ⟨d, rfl⟩, he.eq_iff] using this
    · intro h
      ext c
      by_cases hc : c = a
      · subst hc
        simpa using fun d _ hd => (hr (e d)).2 ⟨d, rfl⟩ hd
      · obtain ⟨d, rfl⟩ := (hr c).1 hc
        simp [hc, h d, he.eq_iff]
  rw [key, key]
  exact forall_congr' fun d => by rw [Finset.mem_compl, Finset.mem_compl, not_iff_not]

theorem compl_inter_singleton {n : ℕ} (B : Finset (Fin n)) (a : Fin n) :
    (Bᶜ ∩ {a} = ∅ ↔ B ∩ {a} = {a}) ∧ (Bᶜ ∩ {a} = {a} ↔ B ∩ {a} = ∅) := by
  by_cases h : a ∈ B <;> simp [h, (Finset.singleton_ne_empty a).symm]

theorem compl_sdiff_singleton_eq_iff {n : ℕ} (B C : Finset (Fin n)) (a : Fin n) :
    Bᶜ \ {a} = Cᶜ \ {a} ↔ B \ {a} = C \ {a} := by
  simp only [Finset.ext_iff, Finset.mem_sdiff, Finset.mem_compl]
  exact forall_congr' fun c => by
    by_cases hc : c ∈ ({a} : Finset (Fin n)) <;> simp [hc, not_iff_not]

/-- The unit on the loop of the other curl is the mirror image of `x` on the loop. -/
theorem unitOnLoop_single (hs : (M.s : ℕ) % 2 = 1)
    (g : KhovanovGenerator D.mirror.toUnorientedDiagram) :
    M.unitOnLoop R (Pi.single (mirrorGenerator D g) 1) =
      Pi.single (mirrorGenerator D'
        ((M.mirror.isSplitKink (M.mirror_s_even hs)).lift g (some .x))) 1 := by
  set h := M.mirror.isSplitKink (M.mirror_s_even hs)
  have hr : ∀ c, c ≠ M.crossing ↔ ∃ d, M.old d = c := fun c =>
    ⟨fun hc => h.mem_range_iff.2 hc, fun ⟨d, hd⟩ => hd ▸ (M.old_lt_crossing d).ne⟩
  have hsdiff : ∀ (k : KhovanovGenerator D'.mirror.toUnorientedDiagram)
      (l : KhovanovGenerator D.mirror.toUnorientedDiagram),
      (mirrorGenerator D' k).state \ {M.crossing} = (mirrorGenerator D l).state.image M.old ↔
        k.state \ {M.crossing} = l.state.image M.mirror.old := fun k l => by
    rw [mirrorGenerator_state, mirrorGenerator_state]
    exact sdiff_compl_eq_image M.old_strictMono.injective hr k.state l.state
  have hinter : ∀ k : KhovanovGenerator D'.mirror.toUnorientedDiagram,
      ((mirrorGenerator D' k).state ∩ {M.crossing} = ∅ ↔ k.state ∩ {M.crossing} = {M.crossing}) ∧
        ((mirrorGenerator D' k).state ∩ {M.crossing} = {M.crossing} ↔
          k.state ∩ {M.crossing} = ∅) := fun k => by
    rw [mirrorGenerator_state]
    exact compl_inter_singleton k.state M.crossing
  have hT : transferChains R ∅ ∅ {M.crossing} ∅ M.old
      (mapPoint M.old (kinkPoint M.crossing M.s)) (Pi.single (mirrorGenerator D g) 1) =
        Pi.single (mirrorGenerator D' (h.lift g none)) 1 := by
    refine mulVecLin_ite_single fun k => ?_
    obtain ⟨k, rfl⟩ := (mirrorGenerator D').surjective k
    obtain ⟨g₁, o, rfl⟩ := h.lift_cases k
    rw [(mirrorGenerator D').injective.eq_iff]
    have hc := h.transferCondition_iff g₁ o g
    constructor
    · rintro ⟨-, h1, h2, h3⟩
      rw [Finset.sdiff_empty] at h2
      obtain ⟨rfl, rfl⟩ := hc.1 ⟨by simp, (hinter _).1.1 h1,
        by rw [Finset.sdiff_empty]; exact (hsdiff _ _).1 h2, fun p => exchangeLabel.injective <| by
          rw [← mirrorGenerator_label, ← mirrorGenerator_label, M.mirrorPoint_mapPoint]
          exact h3 _⟩
      rfl
    · intro he
      have hg : o = none ∧ g = g₁ := by
        obtain ⟨hr₁, hl₁⟩ := h.lift_spec g₁ o
        exact ⟨hr₁.symm.trans ((congrArg _ he).trans (h.lift_spec g none).1),
          ((h.exists_unique_restrictsTo _).unique hl₁ (he ▸ (h.lift_spec g none).2)).symm⟩
      obtain ⟨-, h1, h2, h3⟩ := hc.2 hg
      rw [Finset.sdiff_empty] at h2
      refine ⟨by simp, (hinter _).1.2 h1,
        by rw [Finset.sdiff_empty]; exact (hsdiff _ _).2 h2, fun q => ?_⟩
      obtain ⟨p, rfl⟩ := mirrorPoint_surjective D q
      rw [← M.mirrorPoint_mapPoint, mirrorGenerator_label, mirrorGenerator_label]
      exact congrArg exchangeLabel (h3 p)
  rw [unitOnLoop, LinearMap.comp_apply, hT]
  refine mulVecLin_ite_single fun k => ?_
  obtain ⟨k, rfl⟩ := (mirrorGenerator D').surjective k
  obtain ⟨g₁, o, rfl⟩ := h.lift_cases k
  rw [(mirrorGenerator D').injective.eq_iff]
  have hc := h.adjoinCondition_iff g₁ g o .x
  have hp : mirrorPoint D' (.inl (M.mirror.crossing, M.mirror.s)) = .inl (M.crossing, M.s) :=
    congrArg Sum.inl (Prod.ext rfl
      ((by decide : ∀ u k : Fin 4, u - k + k = u) M.s (D'.mirrorShift M.crossing)))
  have hne : ∀ (l : KhovanovGenerator D'.mirror.toUnorientedDiagram)
      (p q : MarkedPoint D'.mirror.toUnorientedDiagram),
      markedCircle (mirrorPoint D' p) (mirrorGenerator D' l).state =
        markedCircle (mirrorPoint D' q) (mirrorGenerator D' l).state ↔
          markedCircle p l.state = markedCircle q l.state := fun l p q =>
    (SlotMatch.ofMirror D').circleOf_point_iff l.state p q
  have hsd : ∀ k l : KhovanovGenerator D'.mirror.toUnorientedDiagram,
      (mirrorGenerator D' k).state \ {M.crossing} = (mirrorGenerator D' l).state \ {M.crossing} ↔
        k.state \ {M.crossing} = l.state \ {M.crossing} := fun k l => by
    rw [mirrorGenerator_state, mirrorGenerator_state]
    exact compl_sdiff_singleton_eq_iff k.state l.state M.crossing
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨rfl, rfl⟩ := hc.1 ⟨(hinter _).1.1 h1, (hinter _).2.1 h2, (hsd _ _).1 h3,
      exchangeLabel.injective (by rw [← mirrorGenerator_label, hp]; exact h4), fun q hq =>
        exchangeLabel.injective (by
          rw [← mirrorGenerator_label, ← mirrorGenerator_label]
          exact h5 _ fun e => hq ((hne _ _ _).1 (by rwa [hp])))⟩
    rfl
  · intro he
    have hg : o = some .x ∧ g = g₁ := by
      obtain ⟨hr₁, hl₁⟩ := h.lift_spec g₁ o
      exact ⟨hr₁.symm.trans ((congrArg _ he).trans (h.lift_spec g (some .x)).1),
        ((h.exists_unique_restrictsTo _).unique hl₁ (he ▸ (h.lift_spec g (some .x)).2)).symm⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hc.2 hg
    refine ⟨(hinter _).1.2 h1, (hinter _).2.2 h2, (hsd _ _).2 h3, ?_, fun q hq => ?_⟩
    · rw [← hp, mirrorGenerator_label]
      exact congrArg exchangeLabel h4
    · obtain ⟨p, rfl⟩ := mirrorPoint_surjective D' q
      rw [mirrorGenerator_label, mirrorGenerator_label]
      refine congrArg exchangeLabel (h5 p fun e => hq ?_)
      rw [← hp]
      exact (hne _ _ _).2 e

theorem transposeMap_coord_x {E E' : UnorientedDiagram}
    {e : Fin E.numCrossings → Fin E'.numCrossings}
    {a : Fin E'.numCrossings} {s : Fin 4} (h : E'.IsSplitKink E e a s) (g : KhovanovGenerator E) :
    transposeMap (h.coord (R := R) (some .x)) (Pi.single g 1) = Pi.single (h.lift g (some .x)) 1 :=
  funext fun k => by
    rw [transposeMap_single, h.coord_apply]
    simp [Pi.single_apply, eq_comm]

theorem exists_extensionPair_of_odd (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    (hs : (M.s : ℕ) % 2 = 1) :
    ∃ f g, IsExtensionPair (M.Corresponds R) f g := by
  set h := M.mirror.isSplitKink (M.mirror_s_even hs)
  have hm : D'.mirror.IsPlanar := (D'.isPlanar_rotate_iff _).2 hD'
  have P := M.mirror.exists_extensionPair_of_even (R := R) hm (M.mirror_s_even hs)
  set ε : R := (-1) ^ (D.numCrossings + D.numNegative) with hε
  have hεε : ε * ε = 1 := by rw [hε, ← pow_add, ← two_mul, pow_mul]; simp
  set f₀ := mirrorAdjoint (D := D) (D' := D') (h.coord (R := R) (some .x))
  set g₀ := mirrorAdjoint (D := D') (D' := D) (h.section₁ (0 : R) 0)
  set f := M.unitOnLoop R ∘ₗ heightSign R D with hf
  have hff : f = ε • f₀ := by
    refine linearMap_ext_single fun g' => ?_
    obtain ⟨g, rfl⟩ := (mirrorGenerator D).surjective g'
    have hsign : heightSign R D (Pi.single (mirrorGenerator D g) 1) =
        (-1 : R) ^ ((mirrorGenerator D g).state.card + D.numNegative) •
          Pi.single (mirrorGenerator D g) 1 := by
      funext k
      by_cases hk : k = mirrorGenerator D g
      · subst hk; simp [heightSign_apply]
      · simp [heightSign_apply, hk]
    rw [hf, LinearMap.comp_apply, hsign, map_smul, M.unitOnLoop_single hs, LinearMap.smul_apply]
    simp only [f₀, mirrorAdjoint, LinearMap.comp_apply, LinearEquiv.coe_coe, mirrorEquiv_single,
      map_smul, transposeMap_coord_x, mirrorEquiv_symm_single, smul_smul]
    refine congrArg (· • _) ?_
    have hcard : (mirrorGenerator D g).state.card = D.numCrossings - g.state.card :=
      (congrArg Finset.card (mirrorGenerator_state g)).trans
        ((Finset.card_compl _).trans (congrArg (· - _) (Fintype.card_fin _)))
    have hle : g.state.card ≤ D.numCrossings :=
      g.state.card_le_univ.trans (Fintype.card_fin _).le
    have hlater : SlotMatch.laterCount (h.lift g (some .x)).state =
        SlotMatch.laterCount g.state + g.state.card := by
      have hB : (h.lift g (some .x)).state = g.state.image M.mirror.old := by
        rw [← h.sdiff_singleton (h.lift_spec g _).2]
        refine (Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton_right.2
          fun ha => ?_)).symm
        exact Option.some_ne_none _ ((h.mem_state_lift_iff g _).1 ha)
      rw [hB, laterCount_eq, laterCount_eq, Finset.sum_image fun x _ y _ => fun e =>
        M.mirror.old_strictMono.injective e, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      show D'.numCrossings - 1 - (c : ℕ) = D.numCrossings - 1 - (c : ℕ) + 1
      have h1 := M.numCrossings_eq
      have h2 : (c : ℕ) < D.numCrossings := c.isLt
      omega
    rw [hε, hcard, hlater, ← pow_add, ← pow_add]
    exact neg_one_pow_congr (by
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hle
      rw [hr]
      simp only [Nat.add_sub_cancel_left, parity_simps]
      tauto)
  have hd₀' : AreChainHomotopic R D' D' LinearMap.id (f₀ ∘ₗ g₀) := by
    have := P.homotopic_right.mirrorAdjoint hD' hD'
    rwa [mirrorAdjoint_id, mirrorAdjoint_comp] at this
  have hgf : (ε • g₀) ∘ₗ f = LinearMap.id := by
    rw [hff, LinearMap.comp_smul, LinearMap.smul_comp, smul_smul, hεε, one_smul,
      ← mirrorAdjoint_comp, h.coord_x_comp_section₁, mirrorAdjoint_id]
  have hcor : ∀ v w, M.Corresponds R v w ↔ w = f v := fun v w => by
    rw [Corresponds, if_neg (by omega)]
    rfl
  refine ⟨f, ε • g₀,
    { isChainMap := hff ▸ (isKhovanovChainMap_mirrorAdjoint hD hD' P.isChainMap_inv).smul ε
      isChainMap_inv := (isKhovanovChainMap_mirrorAdjoint hD' hD P.isChainMap).smul ε
      homotopic_left := by rw [hgf]; exact AreChainHomotopic.refl
      homotopic_right := by
        rw [hff, LinearMap.comp_smul, LinearMap.smul_comp, smul_smul, hεε, one_smul]
        exact hd₀'
      map_eq := fun v w hvw => ((hcor v w).1 hvw).symm
      inv_eq := fun v w hvw => by
        rw [(hcor v w).1 hvw]
        exact LinearMap.congr_fun hgf v
      exists_left := fun y => ⟨_, (hcor _ _).2 rfl⟩
      exists_right := fun v => ⟨v, (hcor _ _).2 rfl⟩ }⟩

theorem exists_extensionPair (hD : D.IsPlanar) (hD' : D'.IsPlanar) :
    ∃ f g, IsExtensionPair (M.Corresponds R) f g := by
  rcases Nat.mod_two_eq_zero_or_one (M.s : ℕ) with hs | hs
  exacts [⟨_, _, M.exists_extensionPair_of_even hD' hs⟩, M.exists_extensionPair_of_odd hD hD' hs]

end Canon.LinkHomology.ReidemeisterOneData
