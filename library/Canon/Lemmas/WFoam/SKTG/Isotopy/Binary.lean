import Canon.Lemmas.WFoam.Diagram
import Canon.Lemmas.WFoam.SKTG.Isotopy.Glue
import Canon.Lemmas.WFoam.SKTG.Isotopy.Jump
import Canon.Lemmas.WFoam.SKTG.Isotopy.Reverse
import Canon.Lemmas.WFoam.SKTG.Plane.Stick
import Canon.Lemmas.WFoam.SKTG.Plane.Union

/-!
# Insertions, disjoint unions and stick-ons respect isotopy

The operations with two inputs of signed knotted trivalent graphs, applied to isotopic diagrams,
give isotopic diagrams. A Reidemeister move of one of the inputs is a Reidemeister move of the
result, except where a tangle has been put at the place of the move; before such a move the tangle
is slid to another place of its edge.

## Main results

* `WFoamB.SKTG.Isotopic.glue`: the operations with two inputs respect isotopy.
-/

namespace WFoamB.SKTG

open WFoamB.Diagram

variable {d d' J J' S S' T T' : Diagram Bool}

/-- A move writes the diagram differently, or it can be made in every diagram of which the diagram
is a part. -/
theorem Move.relisted_or_extends (h : Move d d') :
    Relisted d d' ∨ ∀ N, d.chords.length ≤ N → Extends N d d' := by
  obtain ⟨hd, hd', h | h | h | h | h | h⟩ := h
  · exact Or.inl h
  · exact Or.inr fun N _ => extends_renumber hd hd' h
  · exact Or.inr fun N _ => extends_moveR1s hd hd' h
  · exact Or.inr fun N _ => extends_moveR2 hd hd' h
  · exact Or.inr fun N _ => extends_moveR3 hd hd' h
  · exact Or.inr fun N hN => extends_slide hN hd hd' h

/-- Putting a tangle into a diagram respects writing differently. -/
theorem relisted_plug (hst : (juxt J S).starts.Nodup) (hsp : (juxt J S).stops.Nodup)
    (h : Relisted J J') (h' : Relisted S S') (i : ℕ) : Relisted (plug i J S) (plug i J' S') := by
  unfold plug
  rw [h.1]
  exact relisted_setEnds (relisted_fuses (ChordRel.relisted_juxt h h') hst hsp
    [End.tangle (J.ends + (1 - i)), End.tangle (J.ends + i)]) _

/-- A move of a diagram into one of whose edges a tangle is put, away from the place of the
move. -/
theorem exists_isotopic_cutEdge (hT : IsDiagram T) (hS : IsDiagram S)
    (h : Extends (T.chords.length + S.chords.length) T T') {ε : End} {t : Strand}
    (ht : T.strandAt ε = some t) (i : ℕ) (hD : ∀ m, IsDiagram (plug i (cutEdge t m i T) S))
    (hD' : ∀ t' m, T'.strandAt ε = some t' → IsDiagram (plug i (cutEdge t' m i T') S)) :
    ∃ m t' m', T'.strandAt ε = some t' ∧
      Isotopic (plug i (cutEdge t m i T) S) (plug i (cutEdge t' m' i T') S) := by
  obtain ⟨s, F, v, l, g, f, hs, hloc, hf⟩ := h
    (fun c => if c < T.chords.length then sgn T c else sgn S (c - T.chords.length))
    fun c hc => if_pos hc
  have htm : t ∈ T.strands := List.mem_of_find?_eq_some ht
  obtain ⟨m, e, he, w⟩ : ∃ m e, End.leg v l ≠ e ∧ Within e 0 T (cutEdge t m i T) := by
    by_cases h1 : End.leg v l = t.1
    · refine ⟨t.2.1.length, t.2.2, fun h2 => ?_, within_cutEdge htm (Or.inr ⟨rfl, rfl⟩) i⟩
      have := (List.nodup_flatMap.1 (HasSkeleton.nodup_strandEnds hT.1.1)).1 t htm
      simp [← h1, ← h2] at this
    · exact ⟨0, t.1, h1, within_cutEdge htm (Or.inl ⟨rfl, rfl⟩) i⟩
  obtain ⟨m₁, hm₁⟩ := exists_cutEdge_dress (F := F) (g := atVertex v g) (fun _ => rfl) [] ht m i
  have ht₁ : (T.dress F (atVertex v g) ([] : List Bool)).strandAt ε =
      some (dressStrand F (atVertex v g) t) := by
    rw [strandAt_dress, ht]
    rfl
  have htm₁ := List.mem_of_find?_eq_some ht₁
  obtain ⟨m₂, hm₂⟩ := exists_cutEdge_dress (F := fun z => [z.map f]) (g := atVertex 0 fun _ => [])
    (fun _ => rfl) T'.chords ht₁ m₁ i
  have ht₂ := strandAt_dress (F := fun z => [z.map f]) (g := atVertex 0 fun _ => [])
    (cs := T'.chords) (ε := ε) (T := T.dress F (atVertex v g) ([] : List Bool))
  rw [← relabel_eq_dress, hf.relabel_eq] at hm₂ ht₂
  rw [← relabel_eq_dress, hm₁] at hm₂
  rw [ht₁] at ht₂
  have hn : names ((cutEdge t m i T).dress F (atVertex v g) []) =
      names (T.dress F (atVertex v g) []) := by rw [← hm₁, names_cutEdge htm₁]
  have hends : T'.ends = T.ends := by
    rw [← hf.relabel_eq]
    rfl
  have hK : ∀ t' m', plug i (cutEdge t' m' i T') S =
      (fuse (End.tangle (T.ends + (1 - i))) (fuse (End.tangle (T.ends + i))
        (juxt (cutEdge t' m' i T') S))).setEnds T.ends := fun t' m' => by
    rw [← hends]
    rfl
  refine ⟨m, _, m₂, ht₂, ?_⟩
  have := hD' _ m₂ ht₂
  rw [hK] at this ⊢
  refine isotopic_juxt_left (closes_fuse_fuse _ _ _) hT.1 hS.1 hloc hs he w (names_cutEdge htm m i)
    rfl hn rfl ⟨hm₂.symm, ?_, ?_, ?_⟩ (hD m) this
  · rw [hn]
    exact hf.injOn
  · rw [hn]
    exact hf.sgn_eq
  · rw [hn]
    exact fun c hc => hf.lt hc

/-- A move of a diagram into one of whose closed components a tangle is put. -/
theorem isotopic_cutLoop (hT : IsDiagram T) (hS : IsDiagram S)
    (h : Extends (T.chords.length + S.chords.length) T T') {k : ℕ} (hk : k < T.loops.length) (i : ℕ)
    (hD : IsDiagram (plug i (cutLoop k 0 i T) S)) (hD' : IsDiagram (plug i (cutLoop k 0 i T') S)) :
    Isotopic (plug i (cutLoop k 0 i T) S) (plug i (cutLoop k 0 i T') S) := by
  obtain ⟨s, F, v, l, g, f, hs, hloc, hf⟩ := h
    (fun c => if c < T.chords.length then sgn T c else sgn S (c - T.chords.length))
    fun c hc => if_pos hc
  have hm₁ := cutLoop_dress (T := T) (F := F) (g := atVertex v g) (fun _ => rfl) [] k i
  have hm₂ := cutLoop_dress (T := T.dress F (atVertex v g) ([] : List Bool))
    (F := fun z => [z.map f]) (g := atVertex 0 fun _ => []) (fun _ => rfl) T'.chords k i
  rw [← relabel_eq_dress, ← relabel_eq_dress, hm₁, hf.relabel_eq] at hm₂
  have hk₁ : k < (T.dress F (atVertex v g) ([] : List Bool)).loops.length := by
    unfold dress
    rwa [loops_mk, List.length_map]
  have hn : names ((cutLoop k 0 i T).dress F (atVertex v g) []) =
      names (T.dress F (atVertex v g) []) := by rw [← hm₁, names_cutLoop hk₁]
  have hends : T'.ends = T.ends := by
    rw [← hf.relabel_eq]
    rfl
  have hK : plug i (cutLoop k 0 i T') S =
      (fuse (End.tangle (T.ends + (1 - i))) (fuse (End.tangle (T.ends + i))
        (juxt (cutLoop k 0 i T') S))).setEnds T.ends := by
    rw [← hends]
    rfl
  rw [hK] at hD' ⊢
  refine isotopic_juxt_left (closes_fuse_fuse _ _ _) hT.1 hS.1 hloc hs (fun h => by cases h)
    (within_cutLoop hk i) (names_cutLoop hk 0 i) rfl hn rfl ⟨hm₂.symm, ?_, ?_, ?_⟩ hD hD'
  · rw [hn]
    exact hf.injOn
  · rw [hn]
    exact hf.sgn_eq
  · rw [hn]
    exact fun c hc => hf.lt hc

/-- The ends of an edge cut open and of the tangle that is put there. -/
theorem nodup_cutEdge (hT : IsDiagram T) (hS : IsDiagram S) (hI : Insertable S) {t : Strand}
    (ht : t ∈ T.strands) :
    let J := juxt (cutEdge t 0 (if S.isOut (End.tangle 0) then 1 else 0) T) S
    J.starts.Nodup ∧ J.stops.Nodup := by
  obtain ⟨-, hi, hj⟩ := hI.exists_ends hS.1.1
  exact ((cutsAt_cutEdge hT ht 0 _).juxt_facts hT.1 hS.1 hi hj).1

/-- The ends of a closed component cut open and of the tangle that is put there. -/
theorem nodup_cutLoop (hT : IsDiagram T) (hS : IsDiagram S) (hI : Insertable S) {k : ℕ}
    (hk : k < T.loops.length) :
    let J := juxt (cutLoop k 0 (if S.isOut (End.tangle 0) then 1 else 0) T) S
    J.starts.Nodup ∧ J.stops.Nodup := by
  obtain ⟨-, hi, hj⟩ := hI.exists_ends hS.1.1
  exact ((cutsAt_cutLoop hT hk 0 _).juxt_facts hT.1 hS.1 hi hj).1

/-- A move of the first input of an insertion into an edge. -/
theorem Move.isotopic_insert_left (h : Move T T') (hS : IsDiagram S) (ε : End) :
    Isotopic (insert ε T S) (insert ε T' S) := by
  have hε := h.map_strandAt ε
  cases ht : T.strandAt ε with
  | none =>
    have ht' : T'.strandAt ε = none := by simpa [ht] using hε
    unfold SKTG.insert
    rw [ht, ht']
    exact .rel _ _ h
  | some t =>
    obtain ⟨t', ht', -⟩ : ∃ t', T'.strandAt ε = some t' ∧ (t'.1, t'.2.2) = (t.1, t.2.2) := by
      simpa [ht] using hε
    by_cases hI : Insertable S
    · have hi := isotopic_plug_cutEdge h.1 hS hI (List.mem_of_find?_eq_some ht)
      rcases h.relisted_or_extends with hR | hE
      · have ht₁ := (find_eq h.1.1.1 hR.2.2.2.2.1 ε).1.trans ht
        obtain ⟨n1, n2⟩ := nodup_cutEdge h.1 hS hI (List.mem_of_find?_eq_some ht)
        rw [insert_eq_plug ht hI, insert_eq_plug ht₁ hI]
        refine .rel _ _ ⟨(hi 0 0).1, (isotopic_plug_cutEdge h.2.1 hS hI
          (List.mem_of_find?_eq_some ht₁) 0 0).1, Or.inl (relisted_plug n1 n2 ?_
            (ChordRel.relisted_refl S) _)⟩
        refine ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, ?_, hR.2.2.2.2.2⟩
        unfold cutEdge
        rw [hR.1]
        exact ((hR.2.2.2.2.1.erase t).cons _).cons _
      · obtain ⟨m, t₁, m', ht₁, h₁⟩ := exists_isotopic_cutEdge h.1 hS
          (hE _ (Nat.le_add_right _ _)) ht (if S.isOut (End.tangle 0) then 1 else 0)
          (fun m => (hi m m).1) fun t' m ht' =>
            (isotopic_plug_cutEdge h.2.1 hS hI (List.mem_of_find?_eq_some ht') m m).1
        rw [insert_eq_plug ht hI, insert_eq_plug ht₁ hI]
        exact ((hi 0 m).2.trans _ _ _ h₁).trans _ _ _
          (isotopic_plug_cutEdge h.2.1 hS hI (List.mem_of_find?_eq_some ht₁) m' 0).2
    · unfold SKTG.insert
      simp only [ht, ht', if_neg hI]
      exact .rel _ _ h

/-- A move of the first input of an insertion into a closed component. -/
theorem Move.isotopic_insertLoop_left (h : Move T T') (hS : IsDiagram S) (k : ℕ) :
    Isotopic (insertLoop k T S) (insertLoop k T' S) := by
  have hl := h.shape.2.2
  by_cases hk : k < T.loops.length
  · have hk' : k < T'.loops.length := hl ▸ hk
    by_cases hI : Insertable S
    · have hi := isotopic_plug_cutLoop h.1 hS hI hk
      have hi' := (isotopic_plug_cutLoop h.2.1 hS hI hk' 0 0).1
      rw [insertLoop_eq_plug hk hI, insertLoop_eq_plug hk' hI]
      rcases h.relisted_or_extends with hR | hE
      · have hc := ((ChordRel.relisted_iff T T').1 hR).2.2.2.2.2
        obtain ⟨r, hr⟩ : T.loops[k] ~r T'.loops[k] := by
          have := congrArg (fun L : List (Cycle Mark) => L[k]?) hc
          simp only [List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk',
            Option.map_some, Option.some.injEq] at this
          exact Cycle.coe_eq_coe.1 this.symm
        obtain ⟨n1, n2⟩ := nodup_cutLoop h.2.1 hS hI hk'
        refine (hi 0 r).2.trans _ _ _ (.rel _ _ ⟨(hi r r).1, hi', Or.inl (relisted_symm'
          (relisted_plug n1 n2 (relisted_symm' ?_) (ChordRel.relisted_refl S) _))⟩)
        refine (ChordRel.relisted_iff _ _).2 ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, ?_, ?_⟩
        · unfold cutLoop
          rw [hR.1, List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk', hr, List.rotate_zero]
          exact hR.2.2.2.2.1.cons _
        · have := congrArg (fun L : List (Cycle Mark) => L.eraseIdx k) hc
          rwa [List.eraseIdx_map, List.eraseIdx_map] at this
      · exact isotopic_cutLoop h.1 hS (hE _ (Nat.le_add_right _ _)) hk _ (hi 0 0).1 hi'
    · unfold SKTG.insertLoop
      simp only [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk', if_neg hI]
      exact .rel _ _ h
  · unfold SKTG.insertLoop
    rw [List.getElem?_eq_none (not_lt.1 hk), List.getElem?_eq_none (hl ▸ not_lt.1 hk)]
    exact .rel _ _ h

/-- A move keeps the tangles that can be inserted. -/
theorem Move.insertable_iff (h : Move d d') : Insertable d' ↔ Insertable d := by
  unfold Insertable
  rw [h.ends_eq, h.isOut_eq, h.isOut_eq]

/-- A move of a tangle that is put into a diagram. -/
theorem Move.isotopic_plug_right (h : Move S S') (hst : (juxt J S).starts.Nodup)
    (hsp : (juxt J S).stops.Nodup) (hJ : ∀ c ∈ names J, c < J.chords.length)
    (hJv : ∀ v l, End.leg v l ∈ J.strandEnds → v < J.vertices.length) (i : ℕ)
    (hD : IsDiagram (plug i J S)) (hD' : IsDiagram (plug i J S')) :
    Isotopic (plug i J S) (plug i J S') := by
  rcases h.relisted_or_extends with hR | hE
  · exact .rel _ _ ⟨hD, hD', Or.inl (relisted_plug hst hsp (ChordRel.relisted_refl J) hR i)⟩
  · exact isotopic_juxt_right (closes_fuse_fuse _ _ _) hJ hJv h.1.1 (hE _ (Nat.le_add_left _ _)) hD
      hD'

/-- The vertices at the ends of the edges of a diagram. -/
theorem lt_of_mem_strandEnds (hT : T.HasSkeleton) {v : ℕ} {l : Leg}
    (h : End.leg v l ∈ T.strandEnds) : v < T.vertices.length := by
  rcases mem_skeletonEnds_cases (hT.subset h) with ⟨i, -, h⟩ | ⟨w, hw, m, h⟩ | ⟨c, -, h⟩ <;> cases h
  exact hw

/-- The vertices at the ends of the edges of a diagram that is cut open. -/
theorem lt_of_leg_mem (hT : T.HasSkeleton) {x y : ℕ} (hv : J.vertices = T.vertices)
    (hst : J.starts.Perm (End.tangle y :: T.starts)) (hsp : J.stops.Perm (End.tangle x :: T.stops))
    {v : ℕ} {l : Leg} (h : End.leg v l ∈ J.strandEnds) : v < J.vertices.length := by
  have key : End.leg v l ∈ T.strandEnds := by
    obtain ⟨t, ht, h⟩ := ArrowFlow.mem_strandEnds.1 h
    rcases h with h | h
    · have : End.leg v l ∈ J.starts := List.mem_map.2 ⟨t, ht, h⟩
      exact mem_strandEnds_of_mem_starts
        ((List.mem_cons.1 (hst.mem_iff.1 this)).resolve_left fun h => by cases h)
    · have : End.leg v l ∈ J.stops := List.mem_map.2 ⟨t, ht, h⟩
      exact mem_strandEnds_of_mem_stops
        ((List.mem_cons.1 (hsp.mem_iff.1 this)).resolve_left fun h => by cases h)
  rw [hv]
  exact lt_of_mem_strandEnds hT key

/-- A move of the second input of an insertion into an edge. -/
theorem Move.isotopic_insert_right (h : Move S S') (hT : IsDiagram T) (ε : End) :
    Isotopic (insert ε T S) (insert ε T S') := by
  cases ht : T.strandAt ε with
  | none =>
    unfold SKTG.insert
    rw [ht]
    exact .refl _
  | some t =>
    by_cases hI : Insertable S
    · have hI' := h.insertable_iff.2 hI
      have htm := List.mem_of_find?_eq_some ht
      obtain ⟨n1, n2⟩ := nodup_cutEdge hT h.1 hI htm
      have hD := hT.insert h.1 ε
      have hD' := hT.insert h.2.1 ε
      have hc := cutsAt_cutEdge hT htm 0 (if S.isOut (End.tangle 0) then 1 else 0)
      rw [insert_eq_plug ht hI] at hD ⊢
      rw [insert_eq_plug ht hI', h.isOut_eq] at hD' ⊢
      exact h.isotopic_plug_right n1 n2
        (fun c hc => lt_of_mem_names hT.1 (names_cutEdge htm _ _ ▸ hc))
        (fun v l hv => lt_of_leg_mem hT.1.1 hc.vertices hc.starts hc.stops hv) _ hD hD'
    · unfold SKTG.insert
      simp only [ht, if_neg hI, if_neg (mt h.insertable_iff.1 hI)]
      exact .refl _

/-- A move of the second input of an insertion into a closed component. -/
theorem Move.isotopic_insertLoop_right (h : Move S S') (hT : IsDiagram T) (k : ℕ) :
    Isotopic (insertLoop k T S) (insertLoop k T S') := by
  by_cases hk : k < T.loops.length
  · by_cases hI : Insertable S
    · have hI' := h.insertable_iff.2 hI
      obtain ⟨n1, n2⟩ := nodup_cutLoop hT h.1 hI hk
      have hD := hT.insertLoop h.1 k
      have hD' := hT.insertLoop h.2.1 k
      have hc := cutsAt_cutLoop hT hk 0 (if S.isOut (End.tangle 0) then 1 else 0)
      rw [insertLoop_eq_plug hk hI] at hD ⊢
      rw [insertLoop_eq_plug hk hI', h.isOut_eq] at hD' ⊢
      exact h.isotopic_plug_right n1 n2
        (fun c hc => lt_of_mem_names hT.1 (names_cutLoop hk _ _ ▸ hc))
        (fun v l hv => lt_of_leg_mem hT.1.1 hc.vertices hc.starts hc.stops hv) _ hD hD'
    · unfold SKTG.insertLoop
      simp only [List.getElem?_eq_getElem hk, if_neg hI, if_neg (mt h.insertable_iff.1 hI)]
      exact .refl _
  · unfold SKTG.insertLoop
    rw [List.getElem?_eq_none (not_lt.1 hk)]
    exact .refl _

/-- A move of the first input of a disjoint union. -/
theorem Move.isotopic_union_left (h : Move T T') (hS : IsDiagram S) :
    Isotopic (union T S) (union T' S) := by
  have hD := h.1.union hS
  have hD' := h.2.1.union hS
  unfold SKTG.union at hD hD' ⊢
  rw [h.ends_eq] at hD' ⊢
  by_cases h1 : T.ends = 1 ∧ S.ends = 1
  · rw [if_pos h1] at hD hD' ⊢
    rw [if_pos h1]
    rcases h.relisted_or_extends with hR | hE
    · exact .rel _ _ ⟨hD, hD', Or.inl (ChordRel.relisted_juxt hR (ChordRel.relisted_refl S))⟩
    · obtain ⟨s, F, v, l, g, f, hs, hloc, hf⟩ := hE _ (Nat.le_add_right _ S.chords.length)
        (fun c => if c < T.chords.length then sgn T c else sgn S (c - T.chords.length))
        fun c hc => if_pos hc
      exact isotopic_juxt_left closes_id h.1.1 hS.1 hloc hs (e := End.cap 0) (fun h => by cases h)
        ⟨id, fun _ h => h, fun _ _ => Iff.rfl, le_rfl⟩ rfl rfl rfl rfl hf.counts hD hD'
  · rw [if_neg h1, if_neg h1]
    exact .rel _ _ h

/-- A move of the second input of a disjoint union. -/
theorem Move.isotopic_union_right (h : Move S S') (hT : IsDiagram T) :
    Isotopic (union T S) (union T S') := by
  have hD := hT.union h.1
  have hD' := hT.union h.2.1
  unfold SKTG.union at hD hD' ⊢
  rw [h.ends_eq] at hD' ⊢
  by_cases h1 : T.ends = 1 ∧ S.ends = 1
  · rw [if_pos h1] at hD hD' ⊢
    rw [if_pos h1]
    rcases h.relisted_or_extends with hR | hE
    · exact .rel _ _ ⟨hD, hD', Or.inl (ChordRel.relisted_juxt (ChordRel.relisted_refl T) hR)⟩
    · refine isotopic_juxt_right closes_id (fun c => lt_of_mem_names hT.1) (fun v l hv => ?_) h.1.1
        (hE _ (Nat.le_add_left _ _)) hD hD'
      exact lt_of_mem_strandEnds hT.1.1 hv
  · rw [if_neg h1, if_neg h1]
    exact .refl _

/-- The diagram with one end `d`, stuck onto a bare strand at a vertex of sign `sg`. -/
def onStrand (sg : Bool) (d : Diagram Bool) : Diagram Bool :=
  Diagram.mk 2 (d.vertices ++ [sg]) d.caps
    ((End.tangle 0, [], End.leg d.vertices.length (if sg then 1 else 0)) ::
      (End.leg d.vertices.length (if sg then 0 else 2), [], End.tangle 1) ::
        (d.mapEnds (stuckEnd sg d.vertices.length)).strands) d.loops d.chords

/-- Sticking a diagram onto a bare strand sees neither its marks nor its vertices. -/
theorem closes_onStrand (sg : Bool) : Closes (onStrand sg) where
  dress {d F v g} cs hv := by
    have h0 : ∀ l, atVertex v g (End.leg d.vertices.length l) = [] := fun l => by
      rcases hv with hv | rfl
      · exact if_neg (by omega)
      · rw [atVertex_nil]
    have h1 : ∀ e, atVertex v g (stuckEnd sg d.vertices.length e) = atVertex v g e := fun e => by
      by_cases h : e = End.tangle 0
      · rw [stuckEnd, if_pos h, h0, h]
        rfl
      · rw [stuckEnd, if_neg h]
    unfold onStrand dress mapEnds
    simp only [setStrands, strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, chords_mk,
      List.map_cons, List.map_map, Function.comp_def, h0, h1]
    rfl
  within d := by
    have hne : ∀ {e : End} {v : ℕ} {l : Leg}, v < d.vertices.length →
        (stuckEnd sg d.vertices.length e = End.leg v l ↔ e = End.leg v l) := fun {e v l} hv => by
      by_cases h : e = End.tangle 0
      · rw [stuckEnd, if_pos h, h]
        refine ⟨fun h => ?_, fun h => by cases h⟩
        have : d.vertices.length = v := congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj h))
        omega
      · rw [stuckEnd, if_neg h]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro x y ⟨w, hw, h⟩
      refine ⟨w, ?_, h⟩
      rcases List.mem_append.1 hw with hw | hw
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hw
        exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_map.2 ⟨_, List.mem_map_of_mem ht, rfl⟩)))
      · exact List.mem_append_right _ hw
    · rintro x v l - ⟨t, ht, h⟩
      have h1 : stuckEnd sg d.vertices.length (End.leg v l) = End.leg v l :=
        if_neg fun h => by cases h
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem ht)),
        h.imp (fun h => ⟨(congrArg (stuckEnd sg _) h.1).trans h1, h.2⟩)
          fun h => ⟨(congrArg (stuckEnd sg _) h.1).trans h1, h.2⟩⟩
    · intro v hv l
      have h1 : End.leg v l ≠ End.tangle 0 := fun h => by cases h
      have h2 : ∀ l', End.leg v l ≠ End.leg d.vertices.length l' := fun l' h => by
        have : v = d.vertices.length := congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj h))
        omega
      unfold starts onStrand mapEnds
      simp only [setStrands, strands_mk, List.map_cons, List.mem_cons, Nat.add_zero, h1, h2,
        false_or, List.map_map, List.mem_map, Function.comp_apply, hne hv]
    · simp [onStrand]
  names d := by
    have h : (onStrand sg d).marks = d.marks := by
      unfold marks words onStrand mapEnds
      simp only [setStrands, strands_mk, loops_mk, List.map_cons, List.map_map, List.cons_append,
        List.flatten_cons, List.nil_append]
      rfl
    unfold names
    rw [h]

/-- A move of a diagram that is stuck onto a bare strand. -/
theorem Move.isotopic_stuck (h : Move S S') (h1 : S.ends = 1) (sg : Bool) :
    Isotopic (stuckStrand sg S) (stuckStrand sg S') := by
  have h1' := h.ends_eq.trans h1
  have hD := h.1.stuckStrand h1 sg
  have hD' := h.2.1.stuckStrand h1' sg
  rw [stuckStrand_eq h.1.1.1 h1] at hD ⊢
  rw [stuckStrand_eq h.2.1.1.1 h1'] at hD' ⊢
  change IsDiagram (onStrand sg S) at hD
  change IsDiagram (onStrand sg S') at hD'
  change Isotopic (onStrand sg S) (onStrand sg S')
  rcases h.relisted_or_extends with hR | hE
  · refine .rel _ _ ⟨hD, hD', Or.inl ⟨rfl, ?_, hR.2.2.1, hR.2.2.2.1, ?_, hR.2.2.2.2.2⟩⟩
    · exact congrArg (· ++ [sg]) hR.2.1
    · unfold onStrand
      rw [hR.2.1]
      exact ((hR.2.2.2.2.1.map _).cons _).cons _
  · obtain ⟨s, F, v, l, g, f, hs, hloc, hf⟩ := hE _ (Nat.le_add_right _ 0)
        (fun c => if c < S.chords.length then sgn S c else sgn Diagram.empty (c - S.chords.length))
        fun c hc => if_pos hc
    have := isotopic_juxt_left (S := Diagram.empty) (e := End.cap 0) (closes_onStrand sg) h.1.1
      (by decide) hloc hs (fun h => by cases h) ⟨id, fun _ h => h, fun _ _ => Iff.rfl, le_rfl⟩ rfl
      rfl rfl rfl hf.counts
    rw [juxt_empty, juxt_empty] at this
    exact this hD hD'

/-- A stick-on onto an edge is an insertion. -/
theorem isotopic_stick (hT : IsDiagram T) (hS : IsDiagram S) (h1 : S.ends = 1) (ε : End)
    (sg : Bool) : Isotopic (insert ε T (stuckStrand sg S)) (stick ε sg T S) :=
  .rel _ _ ⟨hT.insert (hS.stuckStrand h1 sg) ε, hT.stick hS ε sg,
    Or.inl (relisted_stick hT hS h1 sg ε)⟩

/-- A stick-on onto a closed component is an insertion. -/
theorem isotopic_stickLoop (hT : IsDiagram T) (hS : IsDiagram S) (h1 : S.ends = 1) (k : ℕ)
    (sg : Bool) : Isotopic (insertLoop k T (stuckStrand sg S)) (stickLoop k sg T S) :=
  .rel _ _ ⟨hT.insertLoop (hS.stuckStrand h1 sg) k, hT.stickLoop hS k sg,
    Or.inl (relisted_stickLoop hT hS h1 sg k)⟩

/-- Only a diagram with one end is stuck onto an edge. -/
theorem stick_of_ne (h1 : S.ends ≠ 1) (ε : End) (sg : Bool) : stick ε sg T S = T := by
  unfold stick
  split
  · rfl
  · exact if_neg h1

/-- Only a diagram with one end is stuck onto a closed component. -/
theorem stickLoop_of_ne (h1 : S.ends ≠ 1) (k : ℕ) (sg : Bool) : stickLoop k sg T S = T := by
  unfold stickLoop
  split
  · rfl
  · exact if_neg h1

/-- Isotopic diagrams are both plane, or neither is. -/
theorem Isotopic.isDiagram_iff (h : Isotopic d d') : IsDiagram d ↔ IsDiagram d' := by
  induction h with
  | rel _ _ h => exact iff_of_true h.1 h.2.1
  | refl _ => exact Iff.rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h h' => exact h.trans h'

/-- An operation that makes isotopies of moves respects isotopy. -/
theorem Isotopic.map {φ : Diagram Bool → Diagram Bool} (h : Isotopic d d')
    (hφ : ∀ {d d'}, Move d d' → Isotopic (φ d) (φ d')) : Isotopic (φ d) (φ d') := by
  induction h with
  | rel _ _ h => exact hφ h
  | refl _ => exact .refl _
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h h' => exact h.trans _ _ _ h'

/-- **The operations with two inputs respect isotopy.** -/
theorem Isotopic.glue (hT : IsDiagram T) (hS : IsDiagram S) (h : Isotopic T T')
    (h' : Isotopic S S') (j : Op₂) : Isotopic (glue j T S) (glue j T' S') := by
  have hT' := h.isDiagram_iff.1 hT
  have h1 : ∀ {T T'}, Move T T' → Isotopic (SKTG.glue j T S) (SKTG.glue j T' S) := by
    intro T T' h
    rcases j with (ε | k) | u | ⟨ε | k, sg⟩
    · exact h.isotopic_insert_left hS ε
    · exact h.isotopic_insertLoop_left hS k
    · exact h.isotopic_union_left hS
    · show Isotopic (stick ε sg T S) (stick ε sg T' S)
      by_cases h1 : S.ends = 1
      · exact ((isotopic_stick h.1 hS h1 ε sg).symm.trans _ _ _
          (h.isotopic_insert_left (hS.stuckStrand h1 sg) ε)).trans _ _ _
            (isotopic_stick h.2.1 hS h1 ε sg)
      · rw [stick_of_ne h1, stick_of_ne h1]
        exact .rel _ _ h
    · show Isotopic (stickLoop k sg T S) (stickLoop k sg T' S)
      by_cases h1 : S.ends = 1
      · exact ((isotopic_stickLoop h.1 hS h1 k sg).symm.trans _ _ _
          (h.isotopic_insertLoop_left (hS.stuckStrand h1 sg) k)).trans _ _ _
            (isotopic_stickLoop h.2.1 hS h1 k sg)
      · rw [stickLoop_of_ne h1, stickLoop_of_ne h1]
        exact .rel _ _ h
  have h2 : ∀ {S S'}, Move S S' → Isotopic (SKTG.glue j T' S) (SKTG.glue j T' S') := by
    intro S S' h
    rcases j with (ε | k) | u | ⟨ε | k, sg⟩
    · exact h.isotopic_insert_right hT' ε
    · exact h.isotopic_insertLoop_right hT' k
    · exact h.isotopic_union_right hT'
    · show Isotopic (stick ε sg T' S) (stick ε sg T' S')
      by_cases h1 : S.ends = 1
      · have h1' := h.ends_eq.trans h1
        refine (isotopic_stick hT' h.1 h1 ε sg).symm.trans _ _ _ (.trans _ _ _
          ((h.isotopic_stuck h1 sg).map fun h => h.isotopic_insert_right hT' ε)
            (isotopic_stick hT' h.2.1 h1' ε sg))
      · rw [stick_of_ne h1, stick_of_ne (h.ends_eq ▸ h1)]
        exact .refl _
    · show Isotopic (stickLoop k sg T' S) (stickLoop k sg T' S')
      by_cases h1 : S.ends = 1
      · have h1' := h.ends_eq.trans h1
        refine (isotopic_stickLoop hT' h.1 h1 k sg).symm.trans _ _ _ (.trans _ _ _
          ((h.isotopic_stuck h1 sg).map fun h => h.isotopic_insertLoop_right hT' k)
            (isotopic_stickLoop hT' h.2.1 h1' k sg))
      · rw [stickLoop_of_ne h1, stickLoop_of_ne (h.ends_eq ▸ h1)]
        exact .refl _
  exact (h.map h1).trans _ _ _ (h'.map h2)

end WFoamB.SKTG
