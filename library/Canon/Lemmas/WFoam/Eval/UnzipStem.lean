import Canon.Lemmas.WFoam.Eval.UnzipSlide
import Canon.Lemmas.WFoam.Eval.CableFrame
import Canon.Lemmas.WFoam.RelSpan.DiscGlue
import Canon.Lemmas.WFoam.RelSpan.UnzipEdgeArrow

/-!
# The unzip of a crossed edge and of the edge cleared of its crossings

The unzip of an edge between two vertices and the unzip of a capped edge are unzips of a stem in
the sense of `WFoamB.Diagram.StemUnzip`. Hence an edge that can be unzipped loses by R4 and OC
its crossings before its first wen, all of them when it has no wens, it can still be unzipped,
and the unzipped diagrams differ by the numbers of their crossings.

## Main results

* `WFoamB.Diagram.exists_cleared_edgeUnzip`, `WFoamB.Diagram.exists_cleared_discUnzip`,
  `WFoamB.Diagram.exists_bare_edgeUnzip`, `WFoamB.Diagram.exists_bare_discUnzip`.
-/

namespace WFoamB

open Diagram

namespace Diagram

variable {d B : Diagram Bool} {v : ℕ}

/-- A diagram with the ends of a diagram with its skeleton has its skeleton. -/
theorem SameEnds.hasSkeleton (h : SameEnds d B) (hd : d.HasSkeleton) : B.HasSkeleton := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e : ∀ L : List Strand, endsOf L =
      (L.map fun s => (s.1, s.2.2)).flatMap fun p => [p.1, p.2] := fun L => by
    rw [List.flatMap_map]; rfl
  have hE : B.strandEnds = d.strandEnds := (e _).trans ((congrArg _ h4).trans (e _).symm)
  have hS : B.skeletonEnds = d.skeletonEnds := by unfold skeletonEnds; rw [h1, h2, h3]
  unfold HasSkeleton
  rw [hE, hS]
  exact hd

theorem SameEnds.starts_eq (h : SameEnds d B) : B.starts = d.starts := by
  have := congrArg (List.map Prod.fst) h.2.2.2
  rwa [List.map_map, List.map_map] at this

theorem SameEnds.stops_eq (h : SameEnds d B) : B.stops = d.stops := by
  have := congrArg (List.map Prod.snd) h.2.2.2
  rwa [List.map_map, List.map_map] at this

theorem SameEnds.isOut_eq (h : SameEnds d B) (ε : End) : B.isOut ε = d.isOut ε := by
  rw [Bool.eq_iff_iff, isOut_iff, isOut_iff, h.stops_eq]

theorem SameEnds.strandFrom_isSome (h : SameEnds d B) (ε : End) :
    (B.strandFrom ε).isSome = (d.strandFrom ε).isSome := by
  rw [Bool.eq_iff_iff, strandFrom_isSome_iff, strandFrom_isSome_iff, h.starts_eq]

/-- The edge from an end stops where it stops in a diagram with the same ends. -/
theorem SameEnds.strandFrom (h : SameEnds d B) {ε b : End} {w : List Mark}
    (hs : d.strandFrom ε = some (ε, w, b)) : ∃ w', B.strandFrom ε = some (ε, w', b) := by
  have key : ∀ L : List Strand,
      (L.find? fun s => decide (s.1 = ε)).map (fun s => (s.1, s.2.2)) =
        (L.map fun s => (s.1, s.2.2)).find? fun p => decide (p.1 = ε) := fun L => by
    rw [List.find?_map]; rfl
  have e : (B.strandFrom ε).map (fun s => (s.1, s.2.2)) = some (ε, b) := by
    unfold Diagram.strandFrom
    rw [key, h.2.2.2, ← key]
    unfold Diagram.strandFrom at hs
    rw [hs]
    rfl
  cases hB : B.strandFrom ε with
  | none => rw [hB] at e; cases e
  | some s =>
    obtain ⟨a, w', b'⟩ := s
    rw [hB] at e
    cases e
    exact ⟨w', rfl⟩

/-- The ends of the edges off the one that starts at a stem. -/
theorem ends_edgeRest {C : Diagram Bool} (hC : C.HasSkeleton) {s : Strand}
    (hs : C.strandFrom (End.leg v 0) = some s) :
    (edgeRest v C).strands.map (fun t => (t.1, t.2.2)) =
      (C.strands.map fun t => (t.1, t.2.2)).filter fun p => decide (p.1 ≠ End.leg v 0) := by
  have hsm : s ∈ C.strands := List.mem_of_find?_eq_some hs
  have es : s.1 = End.leg v 0 := by simpa using List.find?_some hs
  unfold edgeRest setStrands
  rw [hs]
  simp only [strands_mk]
  rw [erase_eq_filter_of_nodup_map (fun t : Strand => t.1) hC.nodup_starts hsm, es,
    List.filter_map]
  rfl

/-! ### The edge between two vertices -/

section Edge

variable {v' : ℕ}

/-- The rest of a diagram with the ends of one in which an edge can be unzipped is ready for the
gluing. -/
theorem SameEnds.edgeCut (h : SameEnds d B) (hd : d.HasSkeleton)
    (hu : EdgeUnzippable v v' d) : EdgeCut v v' (edgeRest v B) := by
  have hc := EdgeCut.of_edgeUnzippable hd hu
  obtain ⟨-, -, -, -, -, w, hw, -⟩ := hu
  obtain ⟨w', hw'⟩ := h.strandFrom hw
  have e : (edgeRest v B).strands.map (fun t => (t.1, t.2.2)) =
      (edgeRest v d).strands.map fun t => (t.1, t.2.2) := by
    rw [ends_edgeRest (h.hasSkeleton hd) hw', ends_edgeRest hd hw, h.2.2.2]
  refine hc.congr ?_ ?_
  · have := congrArg (List.map Prod.fst) e
    rwa [List.map_map, List.map_map] at this
  · have := congrArg (List.map Prod.snd) e
    rwa [List.map_map, List.map_map] at this

/-- Where the edge can be unzipped, the unzip is the compaction of the doubled edge. -/
theorem edgeUnzipFrom_eq_unzipCopies (hu : EdgeUnzippable v v' B) :
    edgeUnzipFrom v B =
      Diagram.compact (unzipCopies (fun wi wo X => edgeUnzipWith v v' wi wo X) v B) := by
  have hu' := hu
  obtain ⟨-, -, -, -, -, w, hw, -⟩ := hu'
  unfold edgeUnzipFrom unzipCopies
  rw [hw]
  simp only
  rw [if_pos ⟨trivial, hu⟩]

/-- An edge between two vertices can be unzipped in the diagrams with the same ends in which it
has as many wens. -/
theorem SameEnds.edgeUnzippable (h : SameEnds d B) (hu : EdgeUnzippable v v' d)
    {w₀ : List Mark} {b₀ : End}
    (hs₀ : d.strandFrom (End.leg v 0) = some (End.leg v 0, w₀, b₀)) {w : List Mark} {b : End}
    (hs : B.strandFrom (End.leg v 0) = some (End.leg v 0, w, b))
    (hw : wenCount w = wenCount w₀) : EdgeUnzippable v v' B := by
  obtain ⟨hvv, h1, h2, h1', h2', u, hu', hp⟩ := hu
  obtain ⟨u', hB⟩ := h.strandFrom hu'
  rw [hu'] at hs₀
  cases hs₀
  rw [hB] at hs
  cases hs
  exact ⟨hvv, by rwa [h.isOut_eq], by rwa [h.isOut_eq], by rwa [h.strandFrom_isSome],
    by rwa [h.strandFrom_isSome], w, hB, by rw [h.2.1, hw]; exact hp⟩

/-- The unzip of an edge between two vertices is the unzip of a stem. -/
theorem stemUnzip_edge (hd : d.Valid) (hu : EdgeUnzippable v v' d) {w₀ : List Mark}
    (hs₀ : d.strandFrom (End.leg v 0) = some (End.leg v 0, w₀, End.leg v' 0)) :
    StemUnzip d v (wenCount w₀) (fun wi wo X => edgeUnzipWith v v' wi wo X) := by
  have hsome : ∀ B : Diagram Bool, SameEnds d B →
      ∃ w, B.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0) := fun B hB => by
    obtain ⟨-, -, -, -, -, u, hu', -⟩ := hu
    exact hB.strandFrom hu'
  have hglue : ∀ (B : Diagram Bool), SameEnds d B → ∀ ε m wi wo,
      edgeUnzipWith v v' wi wo (insertAt ε m B) =
        edgeGlue v v' wi wo (insertAt ε m (edgeRest v B)) := by
    intro B hB ε m wi wo
    obtain ⟨w, hw⟩ := hsome B hB
    rw [edgeUnzipWith_eq_edgeGlue]
    · rw [insertAt_eq_edit, edgeRest_edit (insertStrand_ends _ _), ← insertAt_eq_edit]
    · rw [(hB.trans (sameEnds_insertAt ε m B)).strandFrom_isSome, ← hB.strandFrom_isSome, hw]
      rfl
  have heq : ∀ (B : Diagram Bool), SameEnds d B → ∀ wi wo,
      edgeUnzipWith v v' wi wo B = edgeGlue v v' wi wo (edgeRest v B) := fun B hB wi wo => by
    obtain ⟨w, hw⟩ := hsome B hB
    exact edgeUnzipWith_eq_edgeGlue (by rw [hw]; rfl) v' wi wo
  refine ⟨fun φ cs happ wi wo B => edgeUnzipWith_reword φ cs happ v v' wi wo B,
    fun B B' s s' hs hs' h wi wo => edgeUnzipWith_congr hs hs' h v' wi wo, ?_, ?_, ?_, ?_, ?_⟩
  · intro B hB m wi wo
    rw [hglue B hB, heq B hB]
    exact same_edgeGlue_insertAt_inner (hB.edgeCut hd.1 hu) m wi wo
  · intro B hB m wi wo
    rw [hglue B hB, heq B hB]
    exact same_edgeGlue_insertAt_outer (hB.edgeCut hd.1 hu) m wi wo
  · intro B hB wi wo x hx
    obtain ⟨w, hw⟩ := hsome B hB
    have := (marks_edgeUnzipWith_perm hw v' wi wo).mem_iff.1 (List.mem_append_left _ hx)
    simpa [List.mem_append, or_assoc] using this
  · exact fun B _ wi wo => chords_edgeUnzipWith v v' wi wo B
  · intro B w b hB hse hs hw
    have := valid_edgeUnzipFrom hB v
    rwa [edgeUnzipFrom_eq_unzipCopies (hse.edgeUnzippable hu hs₀ hs hw)] at this

/-- **An edge between two vertices is cleared up to its first wen before it is unzipped.** -/
theorem exists_cleared_edgeUnzip (hd : d.Valid) (hu : EdgeUnzippable v v' d) {w : List Mark}
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0)) :
    ∃ (d' : Diagram Bool) (w' : List Mark), Relation.ReflTransGen StemMove d d' ∧ SameEnds d d' ∧
      d'.Valid ∧ EdgeUnzippable v v' d' ∧
      d'.strandFrom (End.leg v 0) = some (End.leg v 0, w', End.leg v' 0) ∧
      wenCount w' = wenCount w ∧ (w' = [] ∨ w'.head? = some Mark.wen) ∧
      Recode (edgeUnzipFrom v d) (edgeUnzipFrom v d') := by
  have hv : v < d.vertices.length := lt_of_leg_mem_skeletonEnds (l := 0)
    (hd.1.mem_iff.1 (mem_strandEnds_of_mem_starts
      (strandFrom_isSome_iff.1 (by rw [hs]; rfl))))
  obtain ⟨d', w', hm, hse, hd', hs', hp, hw', hr⟩ := (stemUnzip_edge hd hu hs).exists_cleared hv
    (fun l hl e => hl (leg_inj.1 e).2.symm) d w hd ⟨rfl, rfl, rfl, rfl⟩ hs rfl hu.2.1 hu.2.2.1
  have hu' := hse.edgeUnzippable hu hs hs' hp
  exact ⟨d', w', hm, hse, hd', hu', hs', hp, hw', by
    rwa [edgeUnzipFrom_eq_unzipCopies hu, edgeUnzipFrom_eq_unzipCopies hu']⟩

/-- **An edge without wens between two vertices is cleared before it is unzipped.** -/
theorem exists_bare_edgeUnzip (hd : d.Valid) (hu : EdgeUnzippable v v' d) {w : List Mark}
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0))
    (hw : Mark.wen ∉ w) :
    ∃ d', Relation.ReflTransGen StemMove d d' ∧ SameEnds d d' ∧ d'.Valid ∧
      EdgeUnzippable v v' d' ∧
      d'.strandFrom (End.leg v 0) = some (End.leg v 0, [], End.leg v' 0) ∧
      Recode (edgeUnzipFrom v d) (edgeUnzipFrom v d') := by
  obtain ⟨d', w', hm, hse, hd', hu', hs', hp, hw', hr⟩ := exists_cleared_edgeUnzip hd hu hs
  obtain rfl : w' = [] := hw'.resolve_right fun e => by
    rw [show wenCount w = 0 from List.count_eq_zero.2 hw] at hp
    exact List.count_eq_zero.1 hp (List.mem_of_head? e)
  exact ⟨d', hm, hse, hd', hu', hs', hr⟩

end Edge

/-! ### The capped edge -/

section Disc

variable {c : ℕ}

/-- A capped edge that can be unzipped can be unzipped in the diagrams with the same ends. -/
theorem SameEnds.discUnzippable (h : SameEnds d B) (hu : DiscUnzippable v c d) :
    DiscUnzippable v c B := by
  obtain ⟨h1, h2, w, hw⟩ := hu
  exact ⟨by rwa [h.isOut_eq], by rwa [h.isOut_eq], h.strandFrom hw⟩

/-- Where the capped edge can be unzipped, the unzip is the compaction of the doubled edge. -/
theorem discUnzipFrom_eq_unzipCopies (hu : DiscUnzippable v c B) :
    discUnzipFrom v B =
      Diagram.compact (unzipCopies (fun wi wo X => discUnzipWith v c wi wo X) v B) := by
  have hu' := hu
  obtain ⟨-, -, w, hw⟩ := hu'
  unfold discUnzipFrom unzipCopies
  rw [hw]
  simp only
  rw [if_pos hu]

/-- A mark at the inner or at the outer leg of an unzipped capped edge goes to the start of the
copy. -/
theorem discUnzipWith_insertAt {B : Diagram Bool} (hB : B.HasSkeleton)
    (hu : DiscUnzippable v c B) (m : Mark) (wi wo : List Mark) :
    discUnzipWith v c wi wo (insertAt (End.leg v 1) m B) =
        discUnzipWith v c (m :: wi) wo B ∧
      discUnzipWith v c wi wo (insertAt (End.leg v 2) m B) =
        discUnzipWith v c wi (m :: wo) B := by
  obtain ⟨w, x1, x2, hs, h1, h2⟩ := exists_of_discUnzippable hu
  have hx1 : x1.2.2 = End.leg v 1 := by simpa using List.find?_some h1
  have hx2 : x2.2.2 = End.leg v 2 := by simpa using List.find?_some h2
  have hne : ∀ {l l' : Leg}, l ≠ l' → End.leg v l ≠ End.leg v l' :=
    fun hl e => hl (leg_inj.1 e).2
  have key : ∀ l : Leg, l = 1 ∨ l = 2 →
      ∀ (a b : List Mark), discUnzipWith v c a b (insertAt (End.leg v l) m B) =
        discUnzipWith v c (if l = 1 then m :: a else a) (if l = 1 then b else m :: b) B := by
    intro l hl a b
    set E := insertStrand (End.leg v l) m with hE
    have hout : B.isOut (End.leg v l) = true := by
      rcases hl with rfl | rfl
      · exact hu.1
      · exact hu.2.1
    have hst : End.leg v l ∉ B.starts := fun h => hB.not_mem_stops h (isOut_iff.1 hout)
    have hEs : ∀ s ∈ B.strands, E s = if s.2.2 = End.leg v l then
        (s.1, s.2.1 ++ [m], s.2.2) else s := fun s hsB => by
      rw [hE, insertStrand, if_neg fun e : s.1 = End.leg v l =>
        hst (List.mem_map.2 ⟨s, hsB, e⟩)]
    have hX : (insertAt (End.leg v l) m B).HasSkeleton :=
      (sameEnds_insertAt _ m B).hasSkeleton hB
    have hfrom : ∀ ε, (insertAt (End.leg v l) m B).strandFrom ε = (B.strandFrom ε).map E :=
      fun ε => by rw [insertAt_eq_edit, strandFrom_edit id (insertStrand_ends _ _)]
    have hinto : ∀ ε, (insertAt (End.leg v l) m B).strandInto ε = (B.strandInto ε).map E :=
      fun ε => by rw [insertAt_eq_edit, strandInto_edit id (insertStrand_ends _ _)]
    have hsm : (End.leg v 0, w, End.cap c) ∈ B.strands := List.mem_of_find?_eq_some hs
    have hEw : E (End.leg v 0, w, End.cap c) = (End.leg v 0, w, End.cap c) := by
      rw [hEs _ hsm, if_neg fun e => (leg_ne_cap _ _ _ e.symm).elim]
    rw [discUnzipWith_eq hX (w := w) (x1 := E x1) (x2 := E x2)
        (by rw [hfrom, hs, Option.map_some, hEw]) (by rw [hinto, h1, Option.map_some])
        (by rw [hinto, h2, Option.map_some]) a b,
      discUnzipWith_eq hB hs h1 h2]
    have hx1m : x1 ∈ B.strands := List.mem_of_find?_eq_some h1
    have hx2m : x2 ∈ B.strands := List.mem_of_find?_eq_some h2
    refine discGlue_congr rfl rfl rfl rfl rfl ?_ (insertStrand_ends _ _ x1).1 ?_
      (insertStrand_ends _ _ x2).1 ?_
    · rw [insertAt_eq_edit]
      unfold discRest edit
      simp only [strands_mk]
      rw [List.filter_map]
      have hco : (fun t : Strand => decide (t.1 ≠ End.leg v 0 ∧ t.2.2 ≠ End.leg v 1 ∧
          t.2.2 ≠ End.leg v 2)) ∘ insertStrand (End.leg v l) m =
          fun t : Strand => decide (t.1 ≠ End.leg v 0 ∧ t.2.2 ≠ End.leg v 1 ∧
            t.2.2 ≠ End.leg v 2) := funext fun t => by
        simp only [Function.comp_apply, insertStrand_ends _ _ t]
      rw [hco]
      conv_rhs => rw [← List.map_id' (List.filter _ _)]
      refine List.map_congr_left fun t ht => ?_
      obtain ⟨htB, htp⟩ := List.mem_filter.1 ht
      have htp' := of_decide_eq_true htp
      rw [← hE, hEs t htB, if_neg]
      rcases hl with rfl | rfl
      · exact htp'.2.1
      · exact htp'.2.2
    · rw [hEs _ hx1m, hx1]
      rcases hl with rfl | rfl
      · rw [if_pos rfl, if_pos rfl]
        simp
      · rw [if_neg (hne (by decide)), if_neg (by decide)]
    · rw [hEs _ hx2m, hx2]
      rcases hl with rfl | rfl
      · rw [if_neg (hne (by decide)), if_pos rfl]
      · rw [if_pos rfl, if_neg (by decide)]
        simp
  exact ⟨key 1 (Or.inl rfl) wi wo, key 2 (Or.inr rfl) wi wo⟩

/-- The unzip of a capped edge is the unzip of a stem. -/
theorem stemUnzip_disc (hd : d.Valid) (hu : DiscUnzippable v c d) (p : ℕ) :
    StemUnzip d v p (fun wi wo X => discUnzipWith v c wi wo X) := by
  refine ⟨fun φ cs happ wi wo B => discUnzipWith_reword φ cs happ v c wi wo B,
    fun B B' s s' hs hs' h wi wo => discUnzipWith_congr hs hs' h c wi wo, ?_, ?_, ?_, ?_, ?_⟩
  · intro B hB m wi wo
    exact Same.of_eq
      (discUnzipWith_insertAt (hB.hasSkeleton hd.1) (hB.discUnzippable hu) m wi wo).1
  · intro B hB m wi wo
    exact Same.of_eq
      (discUnzipWith_insertAt (hB.hasSkeleton hd.1) (hB.discUnzippable hu) m wi wo).2
  · intro B hB wi wo x hx
    obtain ⟨-, -, w, hw⟩ := hB.discUnzippable hu
    have := (marks_discUnzipWith_perm hw c wi wo).mem_iff.1 (List.mem_append_left _ hx)
    simpa [List.mem_append, or_assoc] using this
  · exact fun B _ wi wo => chords_discUnzipWith v c wi wo B
  · intro B w b hB hse _ _
    have := valid_discUnzipFrom hB v
    rwa [discUnzipFrom_eq_unzipCopies (hse.discUnzippable hu)] at this

/-- **A capped edge is cleared up to its first wen before it is unzipped.** -/
theorem exists_cleared_discUnzip (hd : d.Valid) (hu : DiscUnzippable v c d) {w : List Mark}
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.cap c)) :
    ∃ (d' : Diagram Bool) (w' : List Mark), Relation.ReflTransGen StemMove d d' ∧ SameEnds d d' ∧
      d'.Valid ∧ DiscUnzippable v c d' ∧
      d'.strandFrom (End.leg v 0) = some (End.leg v 0, w', End.cap c) ∧
      wenCount w' = wenCount w ∧ (w' = [] ∨ w'.head? = some Mark.wen) ∧
      Recode (discUnzipFrom v d) (discUnzipFrom v d') := by
  have hv : v < d.vertices.length := lt_of_leg_mem_skeletonEnds (l := 0)
    (hd.1.mem_iff.1 (mem_strandEnds_of_mem_starts
      (strandFrom_isSome_iff.1 (by rw [hs]; rfl))))
  obtain ⟨d', w', hm, hse, hd', hs', hp, hw', hr⟩ :=
    (stemUnzip_disc hd hu (wenCount w)).exists_cleared hv
      (fun l _ e => leg_ne_cap _ _ _ e.symm) d w hd ⟨rfl, rfl, rfl, rfl⟩ hs rfl hu.1 hu.2.1
  have hu' := hse.discUnzippable hu
  exact ⟨d', w', hm, hse, hd', hu', hs', hp, hw', by
    rwa [discUnzipFrom_eq_unzipCopies hu, discUnzipFrom_eq_unzipCopies hu']⟩

/-- **A capped edge without wens is cleared before it is unzipped.** -/
theorem exists_bare_discUnzip (hd : d.Valid) (hu : DiscUnzippable v c d) {w : List Mark}
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.cap c)) (hw : Mark.wen ∉ w) :
    ∃ d', Relation.ReflTransGen StemMove d d' ∧ SameEnds d d' ∧ d'.Valid ∧
      DiscUnzippable v c d' ∧
      d'.strandFrom (End.leg v 0) = some (End.leg v 0, [], End.cap c) ∧
      Recode (discUnzipFrom v d) (discUnzipFrom v d') := by
  obtain ⟨d', w', hm, hse, hd', hu', hs', hp, hw', hr⟩ := exists_cleared_discUnzip hd hu hs
  obtain rfl : w' = [] := hw'.resolve_right fun e => by
    rw [show wenCount w = 0 from List.count_eq_zero.2 hw] at hp
    exact List.count_eq_zero.1 hp (List.mem_of_head? e)
  exact ⟨d', hm, hse, hd', hu', hs', hr⟩

end Disc

end Diagram

end WFoamB
