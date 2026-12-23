import Canon.Other.Proofs.Lemmas.LinkHomology.TriangleParts

/-!
# The edges that leave the bigon resolutions of a third Reidemeister move

The edge at the last crossing out of `100` corresponds to the edge out of `010` of the slid
diagram followed by the unit, and the edge out of `100` followed by the unit to the edge at the
last crossing of the slid diagram.
-/

namespace Canon.LinkHomology.ReidemeisterThreeData

open Triangle UnorientedDiagram KhovanovGenerator

variable {R : Type*} [CommRing R] {η τ : R} {D D' : LinkDiagram}
  (M : ReidemeisterThreeData D D')

theorem localPoint_of_not_side (ψ : Fin 3 × Fin 4 → Fin 3 × Fin 4) {x : Fin D.numCrossings × Fin 4}
    (hx : ¬ M.IsSidePoint (.inl x)) (hψ : ∀ l, Triangle.side l = l → ψ l = l) :
    M.localPoint ψ (.inl x) = .inl x := by
  simp only [localPoint, Sum.map_inl]
  by_cases h : ∃ l, M.localSlot l = x
  · obtain ⟨l, rfl⟩ := h
    rw [M.isSidePoint_inl_iff, not_not] at hx
    rw [extendLocal_apply M.localSlot_injective, hψ l hx]
  · rw [extendLocal_of_not ψ fun l hl => h ⟨l, hl⟩]

/-- Off the sides of the triangle the three maps of points agree. -/
theorem point_of_not_side (ψ : Fin 3 × Fin 4 → Fin 3 × Fin 4)
    {u : MarkedPoint D.toUnorientedDiagram} (hu : ¬ M.IsSidePoint u)
    (hψ : ∀ l, Triangle.side l = l → ψ l = l) :
    (M.slidPoint ∘ M.localPoint ψ) u = M.slidPoint u := by
  rcases u with x | i
  · rw [Function.comp_apply, M.localPoint_of_not_side ψ hu hψ]
  · rfl

theorem not_side_crossing (u : MarkedPoint D.toUnorientedDiagram) :
    ¬ M.IsSlidSidePoint ((M.slidPoint ∘ M.localPoint crossing) u) := by
  have hinj : ∀ x y, M.slidPoint (.inl x) = M.slidPoint (.inl y) → x = y := fun x y e => by
    rw [M.slidPoint_inl, M.slidPoint_inl] at e
    exact M.slideEquiv.injective (Sum.inl.inj e)
  rcases u with x | i
  · simp only [Function.comp_apply, localPoint, Sum.map_inl]
    by_cases h : ∃ l, M.localSlot l = x
    · obtain ⟨l, rfl⟩ := h
      rw [extendLocal_apply M.localSlot_injective, M.isSlidSidePoint_inl_iff, not_not]
      exact crossing_outer l
    · rw [extendLocal_of_not crossing fun l hl => h ⟨l, hl⟩]
      rintro ⟨l, -, e⟩
      exact h ⟨l, (hinj _ _ e).symm⟩
  · rintro ⟨l, -, e⟩
    rw [M.slidPoint_inl] at e
    simp [slidPoint, localPoint] at e

theorem mem_of_inter_eq {n : ℕ} {B S E : Finset (Fin n)} (h : B ∩ S = E) {c : Fin n} (hc : c ∈ S) :
    c ∈ B ↔ c ∈ E := by
  rw [← h, Finset.mem_inter]
  exact ⟨fun h' => ⟨h', hc⟩, And.left⟩

theorem circle_eq_of_mem {B' : Finset (Fin D'.numCrossings)}
    {ψ ψ' : Fin 3 × Fin 4 → Fin 3 × Fin 4}
    (h : ∀ l, OnCircle (slidPairing (M.cornerBits' B')) (ψ' l) (ψ l))
    (u : MarkedPoint D.toUnorientedDiagram) :
    markedCircle ((M.slidPoint ∘ M.localPoint ψ') u) B' =
      markedCircle ((M.slidPoint ∘ M.localPoint ψ) u) B' := by
  rcases u with x | i
  · simp only [Function.comp_apply, localPoint, Sum.map_inl, M.markedCircle_slide_iff]
    by_cases hx : ∃ l, M.localSlot l = x
    · obtain ⟨l, rfl⟩ := hx
      rw [extendLocal_apply M.localSlot_injective, extendLocal_apply M.localSlot_injective]
      exact (M.isLocalPicture' B').rel
        ((onCircle_iff (slidPairing_involutive _) _ _).1 (h l))
    · rw [extendLocal_of_not ψ fun l hl => hx ⟨l, hl⟩,
        extendLocal_of_not ψ' fun l hl => hx ⟨l, hl⟩]
  · rfl

/-- The crossings `a`, `b`, `c` of both diagrams in states that correspond under the bigon
transfer. -/
structure BigonEdgeStates (g : KhovanovGenerator D.toUnorientedDiagram)
    (g' : KhovanovGenerator D'.toUnorientedDiagram) : Prop where
  memA : M.crossingA ∈ g.state
  memB : M.crossingB ∉ g.state
  memC : M.crossingC ∉ g.state
  memA' : M.samePlace M.crossingA ∉ g'.state
  memB' : M.samePlace M.crossingB ∈ g'.state
  memC' : M.samePlace M.crossingC ∉ g'.state
  agree : M.AgreeOutside g.state g'.state

theorem bigonEdgeStates {g : KhovanovGenerator D.toUnorientedDiagram}
    {g' : KhovanovGenerator D'.toUnorientedDiagram}
    (hg : IsPartEquiv.Transferred {M.crossingA, M.crossingB, M.crossingC} {M.crossingA}
      {M.samePlace M.crossingA, M.samePlace M.crossingB, M.samePlace M.crossingC}
      {M.samePlace M.crossingB} M.samePlace M.bigonPoint g g') : M.BigonEdgeStates g g' := by
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  have h := hg.sdiff_eq
  rw [M.image_triple] at h
  constructor
  · exact (mem_of_inter_eq hg.inter_eq (by simp)).2 (by simp)
  · exact fun h => by simpa [hab.symm] using (mem_of_inter_eq hg.inter_eq (by simp)).1 h
  · exact fun h => by simpa [hac.symm] using (mem_of_inter_eq hg.inter_eq (by simp)).1 h
  · exact fun h => by
      simpa [M.samePlace_injective.eq_iff, hab] using (mem_of_inter_eq hg.inter_eq' (by simp)).1 h
  · exact (mem_of_inter_eq hg.inter_eq' (by simp)).2 (by simp)
  · exact fun h => by
      simpa [M.samePlace_injective.eq_iff, hbc.symm] using
        (mem_of_inter_eq hg.inter_eq' (by simp)).1 h
  · exact M.agreeOutside_of_sdiff (fun _ => M.not_mem_triple.2) h

theorem merge_of_planar (hD : D.IsPlanar) {g k : KhovanovGenerator D.toUnorientedDiagram}
    {c : Fin D.numCrossings} (hc : c ∉ g.state) (hk : k.state = insert c g.state)
    (hne : D.circleThrough g.state (c, 0) ≠ D.circleThrough g.state (c, 2)) :
    D.circleThrough k.state (c, 0) = D.circleThrough k.state (c, 2) := by
  have hm := (hD.isMerge_or_isMerge hc).resolve_right fun h' =>
    hne ((markedCircle_inl_eq_iff g.state).2 h'.1)
  exact (markedCircle_inl_eq_iff k.state).2 (hk ▸ hm.2.rel)

theorem transferred_isotopy {z : KhovanovGenerator D.toUnorientedDiagram}
    {z' : KhovanovGenerator D'.toUnorientedDiagram}
    (hz : IsPartEquiv.Transferred {M.crossingC} {M.crossingC} {M.samePlace M.crossingC}
      {M.samePlace M.crossingC} M.samePlace M.isotopyPoint z z') :
    ∀ c, c ≠ M.crossingC → (M.samePlace c ∈ z'.state ↔ c ∈ z.state) := fun _ hc =>
  hz.mem_iff M.isPartEquiv_isotopy (Finset.notMem_singleton.2 hc)

variable (hD : D.IsPlanar) (hD' : D'.IsPlanar)
  {g z : KhovanovGenerator D.toUnorientedDiagram}
  {g' z' : KhovanovGenerator D'.toUnorientedDiagram}
  (hg : IsPartEquiv.Transferred {M.crossingA, M.crossingB, M.crossingC} {M.crossingA}
    {M.samePlace M.crossingA, M.samePlace M.crossingB, M.samePlace M.crossingC}
    {M.samePlace M.crossingB} M.samePlace M.bigonPoint g g')
  (hz : IsPartEquiv.Transferred {M.crossingC} {M.crossingC} {M.samePlace M.crossingC}
    {M.samePlace M.crossingC} M.samePlace M.isotopyPoint z z')
include hD hD' hg hz

/-- The edge `100 → 101` is the edge `010 → 110` of the slid diagram. -/
theorem edge_crossingC (hzs : z.state = insert M.crossingC g.state) :
    ∃ y' : KhovanovGenerator D'.toUnorientedDiagram,
      M.slidSmallCircle.block y'.state = 3 ∧
      y'.state = insert (M.samePlace M.crossingA) g'.state ∧
      z'.state = insert (M.samePlace M.crossingC) (y'.state.erase (M.samePlace M.crossingB)) ∧
      (∀ u, ¬ M.IsSlidSidePoint u →
        z'.label (markedCircle u z'.state) = y'.label (markedCircle u y'.state)) ∧
      edgeCoeff η τ M.crossingC g z =
        edgeCoeff η τ (M.samePlace M.crossingA) g' y' := by
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  have hG := M.bigonEdgeStates hg
  have hZ := M.transferred_isotopy hz
  have za : M.samePlace M.crossingA ∈ z'.state := (hZ _ hac).2 (by simp [hzs, hG.memA])
  have zb : M.samePlace M.crossingB ∉ z'.state := fun h => hG.memB <| by
    simpa [hzs, hbc] using (hZ _ hbc).1 h
  have zc : M.samePlace M.crossingC ∈ z'.state :=
    (mem_of_inter_eq hz.inter_eq' (by simp)).2 (by simp)
  obtain ⟨y', hy3, hys, hlab⟩ :=
    M.slidSmallCircle.exists_of_last hD' (z := z') za zb zc
  have hys' : y'.state = insert (M.samePlace M.crossingA) g'.state := by
    rw [hys]
    ext c'
    obtain ⟨c, rfl⟩ : ∃ c, M.samePlace c = c' := ⟨Fin.cast M.numCrossings_eq.symm c', rfl⟩
    simp only [slidSmallCircle, Finset.mem_insert, Finset.mem_erase, ne_eq,
      M.samePlace_injective.eq_iff]
    by_cases ha : c = M.crossingA
    · subst ha; simp [za, hac]
    by_cases hb : c = M.crossingB
    · subst hb; simp [hG.memB']
    by_cases hc : c = M.crossingC
    · subst hc; simp [hG.memC', hac.symm, hbc.symm]
    have hk : ∀ k, M.corner k ≠ c := fun k e => by
      fin_cases k
      exacts [ha e.symm, hb e.symm, hc e.symm]
    simp [ha, hb, hc, hZ c hc, hG.agree c hk, hzs]
  have hzs' : z'.state =
      insert (M.samePlace M.crossingC) (y'.state.erase (M.samePlace M.crossingB)) := by
    rw [hys]
    show z'.state = insert (M.samePlace M.crossingC) ((insert (M.samePlace M.crossingB)
      (z'.state.erase (M.samePlace M.crossingC))).erase (M.samePlace M.crossingB))
    rw [Finset.erase_insert fun h => zb (Finset.mem_of_mem_erase h), Finset.insert_erase zc]
  refine ⟨y', hy3, hys', hzs', hlab, ?_⟩
  have bg : M.cornerBits g.state = bits true false false ∧
      M.cornerBits' g'.state = bits false true false := by
    rw [M.cornerBits_eq, M.cornerBits'_eq]
    simp [hG.memA, hG.memB, hG.memC, hG.memA', hG.memB', hG.memC']
  have bz : M.cornerBits z.state = bits true false true ∧
      M.cornerBits' y'.state = bits true true false ∧
      M.cornerBits' z'.state = bits true false true := by
    rw [M.cornerBits_eq, M.cornerBits'_eq, M.cornerBits'_eq]
    simp [hzs, hys', hG.memA, hG.memB, hG.memB', hG.memC', hbc, M.samePlace_injective.eq_iff,
      hac.symm, za, zb, zc]
  have hout : M.AgreeOutside z.state y'.state := fun c hc => by
    simp [hzs, hys', M.samePlace_injective.eq_iff, hG.agree c hc,
      show c ≠ M.crossingC from (hc 2).symm, show c ≠ M.crossingA from (hc 0).symm]
  obtain ⟨i, j, hij, hs⟩ := M.exists_slots (k := 2) (k' := 1) (δ := 0) (Or.inl rfl)
    (ψ := crossing)
  have hsg := hs g'.state fun r => bg.2 ▸ (by simpa using crossing_slots false r)
  have hsy := hs y'.state fun r => bz.2.1 ▸ (by simpa using crossing_slots true r)
  refine (edgeCoeff_transport_circles
    (M.circlesAgree_slid (χ := collapse (2, 2) (0, 3) (0, 3)) hG.agree
      (by rw [bg.1, bg.2]; exact match_crossing₀))
    (M.circlesAgree_slid (χ := collapse (1, 3) (1, 3) (1, 3)) hout
      (by rw [bz.1, bz.2.1]; exact match_crossing))
    (fun u => ?_) (fun u => ?_) (hij.imp id fun h => ⟨h.1, h.2, ?_⟩)
    hsg.1 hsg.2 hsy.1 hsy.2 fun q => ?_).symm
  · rw [M.circle_eq_of_mem (ψ := bigon) (fun l => bg.2 ▸ bigon_mem l) u, ← M.bigonPoint_eq]
    exact hg.label_eq u
  · rw [← hlab _ (M.not_side_crossing u),
      M.circle_eq_of_mem (ψ := isotopy) (fun l => bz.2.2 ▸ isotopy_mem l) u, ← M.isotopyPoint_eq]
    exact hz.label_eq u
  · exact merge_of_planar hD hG.memC hzs
  · obtain ⟨p, hp⟩ := M.exists_point_of_cover crossing (collapse (2, 3) (1, 3) (1, 3)) q
    exact Or.inl ⟨p, hp _ fun l => bg.2 ▸ crossing_cover false l,
      hp _ fun l => bz.2.1 ▸ crossing_cover true l⟩

omit hD' in
/-- The edge `100 → 110` is the edge `010 → 011` of the slid diagram. -/
theorem edge_crossingB
    (hzs : z'.state = insert (M.samePlace M.crossingC) g'.state) :
    ∃ y : KhovanovGenerator D.toUnorientedDiagram,
      M.smallCircle.block y.state = 3 ∧ y.state = insert M.crossingB g.state ∧
      z.state = insert M.crossingC (y.state.erase M.crossingA) ∧
      (∀ u, ¬ M.IsSidePoint u →
        z.label (markedCircle u z.state) = y.label (markedCircle u y.state)) ∧
      edgeCoeff η τ M.crossingB g y =
        edgeCoeff η τ (M.samePlace M.crossingC) g' z' := by
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  have hG := M.bigonEdgeStates hg
  have hZ := M.transferred_isotopy hz
  have za : M.crossingA ∉ z.state := fun h => hG.memA' <| by
    simpa [hzs, M.samePlace_injective.eq_iff, hac] using (hZ _ hac).2 h
  have zb : M.crossingB ∈ z.state := (hZ _ hbc).1 (by simp [hzs, hG.memB'])
  have zc : M.crossingC ∈ z.state := (mem_of_inter_eq hz.inter_eq (by simp)).2 (by simp)
  obtain ⟨y, hy3, hys, hlab⟩ := M.smallCircle.exists_of_last hD (z := z) zb za zc
  have hys' : y.state = insert M.crossingB g.state := by
    rw [hys]
    ext c
    simp only [smallCircle, Finset.mem_insert, Finset.mem_erase, ne_eq]
    by_cases ha : c = M.crossingA
    · subst ha; simp [hG.memA]
    by_cases hb : c = M.crossingB
    · subst hb; simp [zb, hbc]
    by_cases hc : c = M.crossingC
    · subst hc; simp [hG.memC, hac.symm, hbc.symm]
    have hk : ∀ k, M.corner k ≠ c := fun k e => by
      fin_cases k
      exacts [ha e.symm, hb e.symm, hc e.symm]
    simp [ha, hb, hc, ← hZ c hc, hzs, M.samePlace_injective.eq_iff, hG.agree c hk]
  have hzs' : z.state = insert M.crossingC (y.state.erase M.crossingA) := by
    rw [hys]
    show z.state = insert M.crossingC
      ((insert M.crossingA (z.state.erase M.crossingC)).erase M.crossingA)
    rw [Finset.erase_insert fun h => za (Finset.mem_of_mem_erase h), Finset.insert_erase zc]
  refine ⟨y, hy3, hys', hzs', hlab, ?_⟩
  have bg : M.cornerBits g.state = bits true false false ∧
      M.cornerBits' g'.state = bits false true false := by
    rw [M.cornerBits_eq, M.cornerBits'_eq]
    simp [hG.memA, hG.memB, hG.memC, hG.memA', hG.memB', hG.memC']
  have bz : M.cornerBits y.state = bits true true false ∧
      M.cornerBits' z'.state = bits false true true := by
    rw [M.cornerBits_eq, M.cornerBits'_eq]
    simp [hzs, hys', hG.memA, hG.memC, hG.memA', hG.memB', hbc.symm, hac,
      M.samePlace_injective.eq_iff]
  have hout : M.AgreeOutside y.state z'.state := fun c hc => by
    simp [hzs, hys', M.samePlace_injective.eq_iff, hG.agree c hc,
      show c ≠ M.crossingC from (hc 2).symm, show c ≠ M.crossingB from (hc 1).symm]
  obtain ⟨i, j, hij, hs⟩ := M.exists_slots (k := 1) (k' := 2) (δ := 0) (Or.inl rfl) (ψ := bigon)
  have hsg := hs g'.state fun r => bg.2 ▸ (by simpa using bigon_slots false r)
  have hsz := hs z'.state fun r => bz.2 ▸ (by simpa using bigon_slots true r)
  have hagree := M.circlesAgree_slid (χ := collapse (2, 2) (1, 3) (0, 2)) hout
    (ψ := bigon) (by rw [bz.1, bz.2]; exact match_bigon₁)
  refine (edgeCoeff_transport_circles
    (M.circlesAgree_slid (χ := collapse (2, 2) (0, 3) (0, 3)) (ψ := bigon) hG.agree
      (by rw [bg.1, bg.2]; exact match_bigon))
    hagree (fun u => ?_) (fun u => ?_) (hij.imp id fun h => ⟨h.1, h.2, ?_⟩)
    hsg.1 hsg.2 hsz.1 hsz.2 fun q => ?_).symm
  · rw [← M.bigonPoint_eq]
    exact hg.label_eq u
  · obtain ⟨v, hv, hvu⟩ := (M.smallCircle.absorbs_erase hy3).exists_not_inner hD u
    have hv' : ¬ M.IsSidePoint v := hv
    rw [(hagree u v).2 hvu.symm, ← congrArg y.label hvu, ← hlab v hv,
      M.point_of_not_side bigon hv' fun l hl => (fixes_outer l hl).1,
      ← M.point_of_not_side isotopy hv' fun l hl => (fixes_outer l hl).2.1, ← M.isotopyPoint_eq]
    exact hz.label_eq v
  · exact merge_of_planar hD hG.memB hys'
  · obtain ⟨p, hp⟩ := M.exists_point_of_cover bigon (collapse (2, 2) (1, 3) (0, 3)) q
    exact Or.inl ⟨p, hp _ fun l => bg.2 ▸ bigon_cover false l,
      hp _ fun l => bz.2 ▸ bigon_cover true l⟩

end Canon.LinkHomology.ReidemeisterThreeData
