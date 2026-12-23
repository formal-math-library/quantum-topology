import Canon.Lemmas.WFoam.SKTG.Skeleton

/-!
# Graphs without crossings and the operations of signed knotted trivalent graphs

A graph is a valid diagram without chords. The operations on graphs do not depend on the order
in which the edges are listed (`WFoamB.SKTG.relisted_graphUnary`,
`WFoamB.SKTG.relisted_glue`), the operations on valid Gauss diagrams keep the chords
(`WFoamB.SKTG.hasChords_gaussUnary`, `WFoamB.SKTG.hasChords_glue`), and Reidemeister moves keep
the skeleton (`WFoamB.SKTG.relisted_skeleton_of_move`).
-/

namespace WFoamB

namespace SKTG

open Diagram

variable {σ : Type}

/-- A graph without crossings: a valid diagram without chords. -/
def IsGraph (g : Diagram Unit) : Prop :=
  g.Valid ∧ g.chords = []

/-- The skeleton of a valid diagram is a graph. -/
theorem isGraph_skeleton {d : Diagram σ} (hd : d.Valid) : IsGraph (d.skeleton) := by
  refine ⟨⟨?_, ?_⟩, rfl⟩
  · have h := hd.1
    simpa [Diagram.strandEnds, Diagram.skeletonEnds, Diagram.skeleton, List.flatMap_map] using h
  · refine List.Perm.of_eq ?_
    rw [show ((d.skeleton : Diagram Unit).chords.length) = 0 from rfl]
    refine List.filter_eq_nil_iff.2 fun x hx => ?_
    rcases List.mem_flatten.1 hx with ⟨w, hw, hxw⟩
    simp only [Diagram.words, Diagram.skeleton, strands_mk, loops_mk, List.map_map,
      List.mem_append, List.mem_map, Function.comp_apply] at hw
    rcases hw with ⟨s, -, rfl⟩ | ⟨u, -, rfl⟩ <;> simpa using (List.mem_filter.1 hxw).2

/-- A diagram has its skeleton exactly when its skeleton has. -/
theorem hasSkeleton_skeleton (d : Diagram σ) :
    (d.skeleton : Diagram Unit).HasSkeleton ↔ d.HasSkeleton := by
  simp [Diagram.HasSkeleton, Diagram.strandEnds, Diagram.skeletonEnds, Diagram.skeleton,
    List.flatMap_map]

/-- Two lists of words that are the same lists of cycles have permuted words, place by
place. -/
theorem perm_of_cycles {L L' : List (List Mark)}
    (h : (L'.map fun w => (w : Cycle Mark)) = L.map fun w => (w : Cycle Mark)) {k : ℕ}
    (hk' : k < L'.length) (hk : k < L.length) : L'[k].Perm L[k] := by
  have h' : L'.map (fun w => (Cycle.ofList w)) = L.map fun w => Cycle.ofList w := by
    simpa [List.map_eq_flatMap, List.flatMap_assoc] using h
  have e : Cycle.ofList L'[k] = Cycle.ofList L[k] := by
    simpa [List.getElem?_map, hk, hk'] using congrArg (fun M : List (Cycle Mark) => M[k]?) h'
  exact (Cycle.coe_eq_coe.1 e).perm

/-- Graphs written differently have the same closed components, in the same order. -/
theorem IsGraph.loops_eq {g g' : Diagram Unit} (hg : IsGraph g) (h : Relisted g g') :
    g'.loops = g.loops := by
  have hw : ∀ w ∈ g.loops, ∀ x ∈ w, x = Mark.wen := fun w hw x hx => by
    by_contra hne
    have hm : x ∈ g.marks.filter fun x => x ≠ Mark.wen :=
      List.mem_filter.2 ⟨List.mem_flatten.2 ⟨w, List.mem_append_right _ hw, hx⟩,
        decide_eq_true hne⟩
    have hp := hg.1.2.subset hm
    rw [hg.2] at hp
    simp at hp
  refine List.ext_getElem (by simpa using congrArg List.length h.2.2.2.2.2) fun k hk hk' => ?_
  have hr : g'.loops[k].Perm g.loops[k] := perm_of_cycles h.2.2.2.2.2 hk hk'
  have hall := hw _ (List.getElem_mem hk')
  rw [List.eq_replicate_of_mem hall, List.eq_replicate_of_mem fun x hx => hall x (hr.subset hx),
    hr.length_eq]

/-- Writing a diagram differently keeps it valid. -/
theorem valid_of_relisted {d d' : Diagram σ} (h : Relisted d d') (hd : d.Valid) : d'.Valid := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, ?_⟩
  · have e : d'.skeletonEnds = d.skeletonEnds := by
      rw [Diagram.skeletonEnds, Diagram.skeletonEnds, h1, h2, h3]
    rw [e]
    exact (List.Perm.flatMap_right _ h5).trans hd.1
  · have hl : d'.loops.flatten.Perm d.loops.flatten := by
      have hlen : d'.loops.length = d.loops.length := by simpa using congrArg List.length h6
      refine List.Perm.flatten_congr (List.forall₂_iff_get.2 ⟨hlen, fun k hk hk' => ?_⟩)
      simpa using perm_of_cycles h6 hk hk'
    refine (hasChords_congr ?_ (by rw [h4])).2 hd.2
    unfold Diagram.marks Diagram.words
    rw [List.flatten_append, List.flatten_append]
    exact ((h5.map _).flatten).append hl

/-- Being written differently is symmetric. -/
theorem relisted_symm' {d d' : Diagram σ} (h : Relisted d d') : Relisted d' d :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.symm⟩

/-- Of the edges of a diagram with its skeleton only one has a given end. -/
theorem eq_of_at {d : Diagram σ} (hd : d.HasSkeleton) {ε : End} {s t : Strand}
    (hs : s ∈ d.strands) (ht : t ∈ d.strands) (hse : s.1 = ε ∨ s.2.2 = ε)
    (hte : t.1 = ε ∨ t.2.2 = ε) : s = t := by
  rcases hse with a | a <;> rcases hte with b | b
  · exact hd.eq_of_start hs ht (a.trans b.symm)
  · exact absurd (List.mem_map.2 ⟨t, ht, b.trans a.symm⟩)
      ((HasSkeleton.not_mem_stops hd) (List.mem_map.2 ⟨s, hs, rfl⟩))
  · exact absurd (List.mem_map.2 ⟨s, hs, a.trans b.symm⟩)
      ((HasSkeleton.not_mem_stops hd) (List.mem_map.2 ⟨t, ht, rfl⟩))
  · exact List.inj_on_of_nodup_map (HasSkeleton.nodup_stops hd) hs ht (a.trans b.symm)

/-- The edges found at an end do not depend on the order of the list. -/
theorem find_eq {d d' : Diagram σ} (hd : d.HasSkeleton) (h : d'.strands.Perm d.strands)
    (ε : End) : d'.strandAt ε = d.strandAt ε ∧ d'.strandFrom ε = d.strandFrom ε ∧
      d'.strandInto ε = d.strandInto ε := by
  have key : ∀ p : Strand → Bool, (∀ a, p a = true → a.1 = ε ∨ a.2.2 = ε) →
      d'.strands.find? p = d.strands.find? p := fun p hp => by
    refine (find?_eq_of_perm h.symm ?_).symm
    intro a ha b hb pa pb
    exact eq_of_at hd ha hb (hp a pa) (hp b pb)
  exact ⟨key _ fun a ha => of_decide_eq_true ha, key _ fun a ha => Or.inl (of_decide_eq_true ha),
    key _ fun a ha => Or.inr (of_decide_eq_true ha)⟩

/-- Joining at an end does not depend on the order of the list of edges. -/
theorem relisted_fuse_of_nodup {d d' : Diagram σ} (h : Relisted d d') (hs : d.starts.Nodup)
    (ht : d.stops.Nodup) (ε : End) : Relisted (fuse ε d) (fuse ε d') := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hI : d'.strandInto ε = d.strandInto ε :=
    (find?_eq_of_perm h5.symm fun a ha b hb pa pb => List.inj_on_of_nodup_map ht ha hb
      ((of_decide_eq_true pa : a.2.2 = ε).trans (of_decide_eq_true pb : b.2.2 = ε).symm)).symm
  have hF : d'.strandFrom ε = d.strandFrom ε :=
    (find?_eq_of_perm h5.symm fun a ha b hb pa pb => List.inj_on_of_nodup_map hs ha hb
      ((of_decide_eq_true pa : a.1 = ε).trans (of_decide_eq_true pb : b.1 = ε).symm)).symm
  cases hx : d.strandInto ε with
  | none =>
    rw [fuse_of_strandInto_eq_none hx, fuse_of_strandInto_eq_none (hI.trans hx)]
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  | some x =>
    cases hy : d.strandFrom ε with
    | none =>
      rw [fuse_of_strandFrom_eq_none hy, fuse_of_strandFrom_eq_none (hF.trans hy)]
      exact ⟨h1, h2, h3, h4, h5, h6⟩
    | some y =>
      by_cases hxy : x = y
      · subst hxy
        rw [fuse_of_eq hx hy, fuse_of_eq (hI.trans hx) (hF.trans hy)]
        exact ⟨h1, h2, h3, h4, h5.erase x, congrArg (List.cons (x.2.1 : Cycle Mark)) h6⟩
      · rw [fuse_of_ne hx hy hxy, fuse_of_ne (hI.trans hx) (hF.trans hy) hxy]
        exact ⟨h1, h2, h3, h4, ((h5.erase x).erase y).cons _, h6⟩

/-- Joining at several ends does not depend on the order of the list of edges. -/
theorem relisted_fuses {d d' : Diagram σ} (h : Relisted d d') (hs : d.starts.Nodup)
    (ht : d.stops.Nodup) (εs : List End) :
    Relisted (εs.foldr fuse d) (εs.foldr fuse d') := by
  induction εs with
  | nil => exact h
  | cons ε εs ih =>
    exact relisted_fuse_of_nodup ih (nodup_foldr_fuse εs hs ht).1 (nodup_foldr_fuse εs hs ht).2 ε

/-- Renaming the ends and setting the signs of the vertices respects writing differently. -/
theorem relisted_setVertices_mapEnds {X Y : Diagram σ} (h : Relisted X Y) (f : End → End)
    (vs : List Bool) : Relisted ((X.mapEnds f).setVertices vs) ((Y.mapEnds f).setVertices vs) :=
  ⟨h.1, rfl, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.map _, h.2.2.2.2.2⟩

/-- Setting the number of tangle ends respects writing differently. -/
theorem relisted_setEnds {X Y : Diagram σ} (h : Relisted X Y) (n : ℕ) :
    Relisted (X.setEnds n) (Y.setEnds n) :=
  ⟨rfl, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- The orientation switch of graphs does not depend on the order of the list of edges. -/
theorem relisted_switchWith {g g' : Diagram Unit} (hg : IsGraph g) (h : Relisted g g')
    (ε : End) : Relisted (switchWith id ε g) (switchWith id ε g') := by
  unfold switchWith
  rw [(find_eq hg.1.1 h.2.2.2.2.1 ε).1]
  cases hs : g.strandAt ε with
  | none => exact h
  | some s =>
    have hs' : g'.strandAt ε = some s := ((find_eq hg.1.1 h.2.2.2.2.1 ε).1).trans hs
    simp only [Diagram.switch, hs, hs', hg.2, h.2.2.2.1.trans hg.2, List.zipIdx_nil,
      List.map_nil]
    exact ⟨h.1, by simp [h.2.1], h.2.2.1, rfl, h.2.2.2.2.1.map _, h.2.2.2.2.2⟩

/-- The orientation switch of a closed component of graphs does not depend on the order of the
list of edges. -/
theorem relisted_switchLoop {g g' : Diagram Unit} (hg : IsGraph g) (h : Relisted g g')
    (k : ℕ) : Relisted (switchLoop id k g) (switchLoop id k g') := by
  unfold switchLoop
  rw [hg.loops_eq h]
  cases g.loops[k]? with
  | none => exact h
  | some w =>
    simp only [hg.2, h.2.2.2.1.trans hg.2, List.zipIdx_nil, List.map_nil]
    exact ⟨h.1, h.2.1, h.2.2.1, rfl, h.2.2.2.2.1, rfl⟩

/-- The unzip of graphs does not depend on the order of the list of edges. -/
theorem relisted_graphUnzipFrom {g g' : Diagram Unit} (hg : IsGraph g) (h : Relisted g g')
    (v : ℕ) : Relisted (graphUnzipFrom v g) (graphUnzipFrom v g') := by
  unfold graphUnzipFrom
  have hk := fun ε => find_eq hg.1.1 h.2.2.2.2.1 ε
  rw [(hk (End.leg v 0)).2.1]
  rcases hs : g.strandFrom (End.leg v 0) with _ | ⟨a, w, i | ⟨v', l⟩ | c⟩
  · exact h
  · exact h
  · dsimp only
    have hu : Unzippable v v' g' ↔ Unzippable v v' g := by
      simp only [Unzippable, Diagram.isOut, h.2.1, (hk _).2.1, (hk _).2.2]
    by_cases hc : l = 0 ∧ Unzippable v v' g
    · rw [if_pos hc, if_pos (show l = 0 ∧ Unzippable v v' g' from ⟨hc.1, hu.2 hc.2⟩)]
      obtain ⟨hl, hvv, -, ho1, ho2, hf1, hf2⟩ := hc
      unfold unzipWith
      rw [(hk (End.leg v 0)).2.1, hs]
      dsimp only
      have h1 : Relisted
          (g.setStrands ((End.leg v 1, w, End.leg v' 2) :: (End.leg v 2, w, End.leg v' 1) ::
            g.strands.erase (a, w, End.leg v' l)))
          (g'.setStrands ((End.leg v 1, w, End.leg v' 2) :: (End.leg v 2, w, End.leg v' 1) ::
            g'.strands.erase (a, w, End.leg v' l))) :=
        ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ((h.2.2.2.2.1.erase _).cons _).cons _, h.2.2.2.2.2⟩
      have hleg : ∀ (u : ℕ) (p q : Leg), p ≠ q → End.leg u p ≠ End.leg u q :=
        fun u p q hpq e => hpq (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj e))).2
      have hS : (g.setStrands ((End.leg v 1, w, End.leg v' 2) :: (End.leg v 2, w, End.leg v' 1) ::
          g.strands.erase (a, w, End.leg v' l))).starts.Nodup := by
        simp only [Diagram.starts, setStrands, strands_mk, List.map_cons, List.nodup_cons,
          List.mem_cons, not_or]
        have hn : ∀ p, g.isOut (End.leg v p) = true →
            End.leg v p ∉ (g.strands.erase (a, w, End.leg v' l)).map fun s => s.1 :=
          fun p hp hm => (HasSkeleton.not_mem_stops hg.1.1)
            ((List.map_subset (fun s : Strand => s.1) List.erase_subset hm)) (isOut_iff.1 hp)
        exact ⟨⟨hleg v 1 2 (by decide), hn 1 ho1⟩, hn 2 ho2,
          ((HasSkeleton.nodup_starts hg.1.1)).sublist ((List.erase_sublist).map _)⟩
      have hT : (g.setStrands ((End.leg v 1, w, End.leg v' 2) :: (End.leg v 2, w, End.leg v' 1) ::
          g.strands.erase (a, w, End.leg v' l))).stops.Nodup := by
        simp only [Diagram.stops, setStrands, strands_mk, List.map_cons, List.nodup_cons,
          List.mem_cons, not_or]
        have hn : ∀ p, (g.strandFrom (End.leg v' p)).isSome →
            End.leg v' p ∉ (g.strands.erase (a, w, End.leg v' l)).map fun s => s.2.2 :=
          fun p hp hm => (HasSkeleton.not_mem_stops hg.1.1) (strandFrom_isSome_iff.1 hp)
            ((List.map_subset (fun s : Strand => s.2.2) List.erase_subset hm))
        exact ⟨⟨hleg v' 2 1 (by decide), hn 2 hf2⟩, hn 1 hf1,
          ((HasSkeleton.nodup_stops hg.1.1)).sublist ((List.erase_sublist).map _)⟩
      have h2 := relisted_fuses h1 hS hT
        [End.leg v' 1, End.leg v 2, End.leg v' 2, End.leg v 1]
      simp only [List.foldr_cons, List.foldr_nil] at h2
      rw [h.2.1]
      exact relisted_setVertices_mapEnds h2 _ _
    · rw [if_neg hc, if_neg fun e => hc ⟨e.1, hu.1 e.2⟩]
      exact h
  · exact h

/-- The operations with one input on graphs do not depend on the order of the list of edges. -/
theorem relisted_graphUnary {g g' : Diagram Unit} (hg : IsGraph g) (h : Relisted g g')
    (i : Op₁) : Relisted (graphUnary i g) (graphUnary i g') := by
  rcases i with (ε | k) | ε
  · exact relisted_switchWith hg h ε
  · exact relisted_switchLoop hg h k
  · show Relisted (graphUnzip ε g) (graphUnzip ε g')
    rcases ε with i | ⟨v, l⟩ | c
    · exact h
    · simp only [graphUnzip]
      split_ifs with hl
      · rw [(find_eq hg.1.1 h.2.2.2.2.1 _).2.1, (find_eq hg.1.1 h.2.2.2.2.1 _).2.2]
        rcases g.strandFrom (End.leg v 0) with _ | s
        · rcases g.strandInto (End.leg v 0) with _ | ⟨j | ⟨v', l'⟩ | c, u, e⟩
          · exact h
          · exact h
          · dsimp only
            split_ifs
            · exact relisted_graphUnzipFrom hg h v'
            · exact h
          · exact h
        · exact relisted_graphUnzipFrom hg h v
      · exact h
    · exact h

/-- An insertable tangle has an edge starting at one of its ends and one stopping at the
other, in a juxtaposition as well. -/
theorem insertable_mem {T S : Diagram σ} (hS : S.HasSkeleton) (hJ : (juxt T S).HasSkeleton)
    (h : Insertable S) :
    End.tangle (T.ends + if S.isOut (End.tangle 0) then 1 else 0) ∉ (juxt T S).stops ∧
      End.tangle (T.ends + (1 - if S.isOut (End.tangle 0) then 1 else 0)) ∉
        (juxt T S).starts := by
  obtain ⟨he, hne⟩ := h
  have stop : ∀ k, S.isOut (End.tangle k) = true →
      End.tangle (T.ends + k) ∈ (juxt T S).stops := fun k hk => by
    obtain ⟨s, hs, hse⟩ := List.mem_map.1 (isOut_iff.1 hk)
    simp only [Diagram.stops, juxt, strands_mk, List.map_append, List.map_map, List.mem_append,
      List.mem_map, Function.comp_apply]
    refine Or.inr ⟨s, hs, ?_⟩
    rw [hse, Nat.add_comm T.ends]
    rfl
  have start : ∀ k < 2, S.isOut (End.tangle k) = false →
      End.tangle (T.ends + k) ∈ (juxt T S).starts := fun k hk hk' => by
    have hm : End.tangle k ∈ S.strandEnds :=
      hS.symm.subset (mem_skeletonEnds_tangle (by rw [he]; exact hk))
    obtain ⟨s, hs, hse⟩ := List.mem_flatMap.1 hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hse
    rcases hse with hse | hse
    · simp only [Diagram.starts, juxt, strands_mk, List.map_append, List.map_map,
        List.mem_append, List.mem_map, Function.comp_apply]
      refine Or.inr ⟨s, hs, ?_⟩
      rw [← hse, Nat.add_comm T.ends]
      rfl
    · rw [isOut_iff.2 (List.mem_map.2 ⟨s, hs, hse.symm⟩)] at hk'
      exact absurd hk' (by decide)
  cases h0 : S.isOut (End.tangle 0) with
  | true =>
    rw [h0] at hne
    have h1 : S.isOut (End.tangle 1) = false := by simpa using hne.symm
    exact ⟨(HasSkeleton.not_mem_stops hJ) (start 1 (by omega) h1), fun e => (HasSkeleton.not_mem_stops hJ) e (stop 0 h0)⟩
  | false =>
    rw [h0] at hne
    have h1 : S.isOut (End.tangle 1) = true := by simpa using hne.symm
    exact ⟨(HasSkeleton.not_mem_stops hJ) (start 0 (by omega) h0), fun e => (HasSkeleton.not_mem_stops hJ) e (stop 1 h1)⟩

/-- The operations with two inputs on graphs do not depend on the order of the lists of
edges. -/
theorem relisted_glue (j : Op₂) {T T' S S' : Diagram Unit} (hT : IsGraph T) (hS : IsGraph S)
    (h : Relisted T T') (h' : Relisted S S') : Relisted (glue j T S) (glue j T' S') := by
  have hJ : Relisted (juxt T S) (juxt T' S') := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [juxt, h.1, h'.1]
    · simp [juxt, h.2.1, h'.2.1]
    · simp [juxt, h.2.2.1, h'.2.2.1]
    · simp [juxt, h.2.2.2.1, h'.2.2.2.1]
    · simp only [juxt, strands_mk, h.1, h.2.1, h.2.2.1, h.2.2.2.1]
      exact h.2.2.2.2.1.append (h'.2.2.2.2.1.map _)
    · simp only [juxt, loops_mk, hT.loops_eq h, hS.loops_eq h', h.2.2.2.1]
  have hJv : (juxt T S).Valid := Valid.juxt hT.1 hS.1
  have hins : Insertable S' ↔ Insertable S := by
    simp only [Insertable, Diagram.isOut, h'.1, (find_eq hS.1.1 h'.2.2.2.2.1 _).2.2]
  have hout : S'.isOut (End.tangle 0) = S.isOut (End.tangle 0) := by
    simp only [Diagram.isOut, (find_eq hS.1.1 h'.2.2.2.2.1 _).2.2]
  rcases j with (ε | k) | u | ⟨ε | k, sg⟩
  · show Relisted (SKTG.insert ε T S) (SKTG.insert ε T' S')
    unfold SKTG.insert
    rw [(find_eq hT.1.1 h.2.2.2.2.1 ε).1]
    cases hs : T.strandAt ε with
    | none => exact h
    | some s =>
      dsimp only
      by_cases hi : Insertable S
      · rw [if_pos hi, if_pos (hins.2 hi), hout, h.1]
        obtain ⟨n1, n2⟩ := insertable_mem hS.1.1 hJv.1 hi
        generalize (if S.isOut (End.tangle 0) = true then 1 else 0) = i at n1 n2 ⊢
        have hm : s ∈ (juxt T S).strands :=
          List.mem_append_left _ (List.mem_of_find?_eq_some hs)
        have hp := List.perm_cons_erase hm
        have h1 : Relisted
            ((juxt T S).setStrands ((s.1, [], End.tangle (T.ends + i)) ::
              (End.tangle (T.ends + (1 - i)), s.2.1, s.2.2) :: (juxt T S).strands.erase s))
            ((juxt T' S').setStrands ((s.1, [], End.tangle (T.ends + i)) ::
              (End.tangle (T.ends + (1 - i)), s.2.1, s.2.2) :: (juxt T' S').strands.erase s)) :=
          ⟨hJ.1, hJ.2.1, hJ.2.2.1, hJ.2.2.2.1, ((hJ.2.2.2.2.1.erase s).cons _).cons _,
            hJ.2.2.2.2.2⟩
        have hst : ((juxt T S).setStrands ((s.1, [], End.tangle (T.ends + i)) ::
            (End.tangle (T.ends + (1 - i)), s.2.1, s.2.2) ::
              (juxt T S).strands.erase s)).starts.Nodup := by
          simp only [Diagram.starts, setStrands, strands_mk, List.map_cons]
          refine (List.Perm.swap (End.tangle (T.ends + (1 - i))) s.1 _).nodup_iff.2 ?_
          exact List.nodup_cons.2 ⟨fun e => n2 ((hp.map fun t : Strand => t.1).symm.subset e),
            (hp.map fun t : Strand => t.1).nodup_iff.1 (HasSkeleton.nodup_starts hJv.1)⟩
        have hsp : ((juxt T S).setStrands ((s.1, [], End.tangle (T.ends + i)) ::
            (End.tangle (T.ends + (1 - i)), s.2.1, s.2.2) ::
              (juxt T S).strands.erase s)).stops.Nodup := by
          simp only [Diagram.stops, setStrands, strands_mk, List.map_cons]
          exact List.nodup_cons.2 ⟨fun e => n1 ((hp.map fun t : Strand => t.2.2).symm.subset e),
            (hp.map fun t : Strand => t.2.2).nodup_iff.1 (HasSkeleton.nodup_stops hJv.1)⟩
        have h2 := relisted_fuses h1 hst hsp
          [End.tangle (T.ends + (1 - i)), End.tangle (T.ends + i)]
        simp only [List.foldr_cons, List.foldr_nil] at h2
        exact relisted_setEnds h2 _
      · rw [if_neg hi, if_neg (mt hins.1 hi)]
        exact h
  · show Relisted (insertLoop k T S) (insertLoop k T' S')
    unfold insertLoop
    rw [hT.loops_eq h]
    cases hs : T.loops[k]? with
    | none => exact h
    | some w =>
      dsimp only
      by_cases hi : Insertable S
      · rw [if_pos hi, if_pos (hins.2 hi), hout, h.1]
        obtain ⟨n1, n2⟩ := insertable_mem hS.1.1 hJv.1 hi
        generalize (if S.isOut (End.tangle 0) = true then 1 else 0) = i at n1 n2 ⊢
        have hL : (juxt T' S').loops = (juxt T S).loops := by
          simp only [juxt, loops_mk, hT.loops_eq h, hS.loops_eq h', h.2.2.2.1]
        rw [hL]
        have h1 : Relisted
            (((juxt T S).setStrands ((End.tangle (T.ends + (1 - i)), w, End.tangle (T.ends + i)) ::
              (juxt T S).strands)).setLoops ((juxt T S).loops.eraseIdx k))
            (((juxt T' S').setStrands ((End.tangle (T.ends + (1 - i)), w,
              End.tangle (T.ends + i)) :: (juxt T' S').strands)).setLoops
                ((juxt T S).loops.eraseIdx k)) :=
          ⟨hJ.1, hJ.2.1, hJ.2.2.1, hJ.2.2.2.1, hJ.2.2.2.2.1.cons _, rfl⟩
        have h2 := relisted_fuses h1
          (List.nodup_cons.2 ⟨n2, (HasSkeleton.nodup_starts hJv.1)⟩) (List.nodup_cons.2 ⟨n1, (HasSkeleton.nodup_stops hJv.1)⟩)
          [End.tangle (T.ends + (1 - i)), End.tangle (T.ends + i)]
        simp only [List.foldr_cons, List.foldr_nil] at h2
        exact relisted_setEnds h2 _
      · rw [if_neg hi, if_neg (mt hins.1 hi)]
        exact h
  · show Relisted (union T S) (union T' S')
    unfold union
    rw [h.1, h'.1]
    split_ifs
    · exact hJ
    · exact h
  · show Relisted (stick ε sg T S) (stick ε sg T' S')
    unfold stick
    rw [(find_eq hT.1.1 h.2.2.2.2.1 ε).1, h.1, h'.1, h.2.1, h'.2.1]
    cases T.strandAt ε with
    | none => exact h
    | some s =>
      dsimp only
      split_ifs
      all_goals first
        | exact h
        | exact ⟨rfl, by simp [hJ.2.1], hJ.2.2.1, hJ.2.2.2.1,
            (((hJ.2.2.2.2.1.map _).erase s).cons _).cons _, hJ.2.2.2.2.2⟩
  · show Relisted (stickLoop k sg T S) (stickLoop k sg T' S')
    unfold stickLoop
    rw [hT.loops_eq h, h.1, h'.1, h.2.1, h'.2.1]
    cases T.loops[k]? with
    | none => exact h
    | some w =>
      dsimp only
      split_ifs
      all_goals first
        | exact h
        | exact ⟨rfl, by simp [hJ.2.1], hJ.2.2.1, hJ.2.2.2.1,
            (hJ.2.2.2.2.1.map _).cons _, by
              simp [juxt, hT.loops_eq h, hS.loops_eq h', h.2.2.2.1]⟩

end SKTG

end WFoamB
