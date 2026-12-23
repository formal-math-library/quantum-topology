import Canon.Lemmas.WFoam.RelSpan.EdgeGlue

/-!
# The unzip of an edge between two vertices and the relation CP

The unzip of the edge from the stem of a vertex to the stem of another vertex
(`WFoamB.ArrowOp.edgeTerms`), on formal combinations of arrow diagrams, sends the relation CP
into the linear span of the relations of arrow diagrams on foam skeleta
(`WFoamB.ArrowSpace.opLin_edgeTerms_cp`).

In the diagram of a CP relation the head of an arrow is the mark next to a cap. The cap is not
a leg of a vertex, so the gluing of the two copies of the edge commutes with putting the head
next to the cap: the head is still next to the cap in every unzipped diagram, which is
therefore the diagram of a CP relation.
-/

namespace WFoamB

open Diagram ArrowFlow

namespace Diagram

variable {σ : Type}

/-- The rest of a diagram has its caps. -/
private theorem caps_edgeRest (v : ℕ) (d : Diagram σ) : (edgeRest v d).caps = d.caps := by
  unfold edgeRest
  split <;> rfl

/-- The rest of a diagram has its chords. -/
private theorem chords_edgeRest (v : ℕ) (d : Diagram σ) :
    (edgeRest v d).chords = d.chords := by
  unfold edgeRest
  split <;> rfl

/-- An end other than the stem of the vertex `v` at which an edge starts is the start of an edge
of the rest of the diagram. -/
private theorem mem_starts_edgeRest {d : Diagram σ} {v : ℕ} {e : End} (he : e ∈ d.starts)
    (h : e ≠ End.leg v 0) : e ∈ (edgeRest v d).starts := by
  unfold edgeRest
  cases hs : d.strandFrom (End.leg v 0) with
  | none => exact he
  | some s =>
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
    have e0 : s.1 = End.leg v 0 := by simpa using List.find?_some hs
    exact List.mem_map_of_mem (f := fun s : Strand => s.1)
      ((List.mem_erase_of_ne fun e : t = s => h (e ▸ e0)).2 ht)

/-- An end at which an edge stops, other than the stop of the edge that starts at the stem of
the vertex `v`, is the stop of an edge of the rest of the diagram. -/
private theorem mem_stops_edgeRest {d : Diagram σ} {v : ℕ} {e : End} (he : e ∈ d.stops)
    (h : ∀ s, d.strandFrom (End.leg v 0) = some s → e ≠ s.2.2) :
    e ∈ (edgeRest v d).stops := by
  unfold edgeRest
  cases hs : d.strandFrom (End.leg v 0) with
  | none => exact he
  | some s =>
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
    exact List.mem_map_of_mem (f := fun s : Strand => s.2.2)
      ((List.mem_erase_of_ne fun e : t = s => h s hs (by rw [e])).2 ht)

/-- A mark put next to an end of an edge of a diagram is next to this end. -/
private theorem nextTo_insertAt {D : Diagram σ} {ε : End} (h : ε ∈ D.strandEnds) (m : Mark) :
    NextTo m ε (insertAt ε m D) := by
  obtain ⟨s, hs, hε⟩ := List.mem_flatMap.1 h
  refine ⟨_, List.mem_map_of_mem hs, ?_⟩
  by_cases h1 : s.1 = ε
  · rw [if_pos h1]
    exact Or.inl ⟨h1, rfl⟩
  · have h2 : s.2.2 = ε := by
      rcases List.mem_cons.1 hε with e | e
      · exact absurd e.symm h1
      · exact (List.mem_singleton.1 e).symm
    rw [if_neg h1, if_pos h2]
    exact Or.inr ⟨h2, by simp⟩

end Diagram

namespace ArrowSpace

variable (K : Type*) [Field K] (o : Bool)

/-- The unzip of an edge between two vertices sends the relation CP of a valid diagram in which
the edge can be unzipped into the span of the relations. -/
theorem opLin_edgeTerms_cp (v v' : ℕ) {d : Diagram Unit} {k a : ℕ} (hd : d.Valid)
    (hk : k < d.caps) (ha : a < d.chords.length) (hU : EdgeUnzippable v v' d) :
    opLin K (ArrowOp.edgeTerms v v') (Finsupp.single (ArrowRel.cpTerm d k a) 1) ∈
      Submodule.span K (ArrowRel K o) := by
  have hm : Mark.under a ≠ Mark.wen := under_ne_wen a
  -- the diagram without the head, and the diagram of the relation
  have hd1 : (d.bindMarks (rmF (Mark.under a))).HasSkeleton := by
    unfold HasSkeleton
    rw [strandEnds_bindMarks]
    exact hd.1
  have hp1 : ParityEq d (d.bindMarks (rmF (Mark.under a))) := by
    refine parityEq_of_wenSame (wenSame_bindMarks d _ fun z => ?_) rfl rfl
    unfold rmF
    by_cases hz : z = Mark.wen
    · subst hz
      rw [if_neg (Ne.symm hm), if_pos rfl]
      rfl
    · rw [if_neg hz]
      by_cases h1 : z = Mark.under a
      · rw [if_pos h1]
        rfl
      · rw [if_neg h1]
        simpa [wenCount, List.count_cons] using hz
  have hU1 : EdgeUnzippable v v' (d.bindMarks (rmF (Mark.under a))) :=
    (hp1.edgeUnzippable_iff hd.1 hd1 v v').1 hU
  have hx : (ArrowRel.cpTerm d k a).Valid :=
    valid_insertAt_rmF hd hm (under_mem_marks hd ha) (hd.exists_strand_cap hk)
  have hpx : ParityEq d (ArrowRel.cpTerm d k a) :=
    hp1.trans (parityEq_of_wenSame (wenSame_insertAt _ (End.cap k) _ hm) rfl rfl)
  have hUx : EdgeUnzippable v v' (ArrowRel.cpTerm d k a) :=
    (hpx.edgeUnzippable_iff hd.1 hx.1 v v').1 hU
  obtain ⟨-, -, -, -, -, w1, hs1, -⟩ := id hU1
  have hZ : EdgeCut v v' (edgeRest v (d.bindMarks (rmF (Mark.under a)))) :=
    EdgeCut.of_edgeUnzippable hd1 hU1
  have hε : ∀ l : Leg, End.cap k ≠ End.leg v l ∧ End.cap k ≠ End.leg v' l := fun l =>
    ⟨fun e => leg_ne_cap _ _ _ e.symm, fun e => leg_ne_cap _ _ _ e.symm⟩
  have hrest : edgeRest v (ArrowRel.cpTerm d k a) =
      insertAt (End.cap k) (Mark.under a) (edgeRest v (d.bindMarks (rmF (Mark.under a)))) :=
    (edgeRest_insertAt_of_ne hs1 (hε 0).1 (hε 0).2 (Mark.under a)).1
  -- the cap is an end of an edge of the rest
  have hmem : End.cap k ∈ (edgeRest v (d.bindMarks (rmF (Mark.under a)))).starts ∨
      End.cap k ∈ (edgeRest v (d.bindMarks (rmF (Mark.under a)))).stops := by
    obtain ⟨s, hs, hsk⟩ := hd.exists_strand_cap hk
    have hs' : rmS (Mark.under a) s ∈ (d.bindMarks (rmF (Mark.under a))).strands := by
      rw [strands_bindMarks_rmF]
      exact List.mem_map_of_mem hs
    rcases hsk with e | e
    · exact Or.inl (mem_starts_edgeRest
        (List.mem_map.2 ⟨_, hs', e⟩) (hε 0).1)
    · refine Or.inr (mem_stops_edgeRest (List.mem_map.2 ⟨_, hs', e⟩) fun t ht => ?_)
      rw [hs1] at ht
      rw [← Option.some.inj ht]
      exact (hε 0).2
  rw [opLin_edgeTerms_single K hx hUx]
  refine ArrowOp.splitSum_mem fun p hp => ?_
  have hT := valid_edgeGlue hx hUx (ArrowOp.splitWord_filter_perm hp)
  have hn : NextTo (Mark.under a) (End.cap k)
      (edgeGlue v v' p.1 p.2 (edgeRest v (ArrowRel.cpTerm d k a))) := by
    rw [hrest, edgeGlue_insertAt hZ hε hmem]
    exact nextTo_insertAt (mem_strandEnds_edgeGlue hZ hε hmem p.1 p.2) _
  refine single_mem_span_of_nextTo_cap K o hT ?_ ?_ hn
  · rw [caps_edgeGlue, caps_edgeRest]
    exact hk
  · rw [chords_edgeGlue, chords_edgeRest]
    exact ha

end ArrowSpace

end WFoamB
