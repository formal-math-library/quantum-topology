import Canon.Lemmas.WFoam.Eval.UnzipStem
import Canon.Lemmas.WFoam.Numbering.Symmetry
import Canon.Lemmas.WFoam.Reversal.Relations

/-!
# The operations on foams and the reversal of all edges

Reversing every edge and every closed component of a foam diagram commutes with the orientation
switches, with the deletions of long strands and, up to the order of the edges, with the unzips of
edges between two vertices.
-/

namespace WFoamB

open WFoamB.Diagram

namespace Diagram

variable {d : Diagram Bool}

/-- The edge at an end of the reversed diagram is the edge of the diagram run backwards. -/
theorem strandAt_reverseAll (d : Diagram Bool) (ε : End) :
    d.reverseAll.strandAt ε = (d.strandAt ε).map revStrand := by
  unfold strandAt
  rw [strands_reverseAll, List.find?_map]
  congr 2
  funext t
  exact decide_eq_decide.2 or_comm

/-- Reversing everything commutes with the orientation switches. -/
theorem reverseAll_switchEdge (ε : End) (d : Diagram Bool) :
    (switchEdge ε d).reverseAll = switchEdge ε d.reverseAll := by
  unfold switchEdge switch
  rw [strandAt_reverseAll]
  cases d.strandAt ε with
  | none => rfl
  | some s =>
    refine ext_of rfl rfl rfl ?_ rfl ?_
    · change (d.strands.map fun t => if t = s then revStrand s else t).map revStrand =
        (d.strands.map revStrand).map fun t =>
          if t = revStrand s then revStrand (revStrand s) else t
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun t _ => ?_
      by_cases h : t = s
      · simp [h]
      · have h' : revStrand t ≠ revStrand s := fun h' => h (revStrand_injective h')
        simp [h, h']
    · change (d.chords.zipIdx.map fun a => if Mark.over a.2 ∈ s.2.1 ↔ Mark.under a.2 ∈ s.2.1
          then a.1 else !a.1) = d.chords.zipIdx.map fun a =>
            if Mark.over a.2 ∈ s.2.1.reverse ↔ Mark.under a.2 ∈ s.2.1.reverse then a.1 else !a.1
      simp only [List.mem_reverse]

/-- Joining the edges at an end commutes with reversing everything. -/
theorem reverseAll_fuse (ε : End) (d : Diagram Bool) :
    (fuse ε d).reverseAll = fuse ε d.reverseAll := by
  have hi := strandInto_reverseAll d ε
  have hf := strandFrom_reverseAll d ε
  cases hx : d.strandInto ε with
  | none =>
    rw [hx] at hf
    rw [fuse_of_strandInto_eq_none hx, fuse_of_strandFrom_eq_none hf]
  | some x =>
    cases hy : d.strandFrom ε with
    | none =>
      rw [hy] at hi
      rw [fuse_of_strandFrom_eq_none hy, fuse_of_strandInto_eq_none hi]
    | some y =>
      rw [hy] at hi
      rw [hx] at hf
      have hinj : ∀ (L : List Strand) (s : Strand),
          (L.map revStrand).erase (revStrand s) = (L.erase s).map revStrand := fun L s =>
        (map_erase_of_forall fun b _ hb => revStrand_injective hb).symm
      by_cases h : x = y
      · subst h
        rw [fuse_of_eq hx hy, fuse_of_eq hi hf, strands_reverseAll, hinj]
        rfl
      · rw [fuse_of_ne hx hy h, fuse_of_ne hi hf fun h' => h (revStrand_injective h').symm,
          strands_reverseAll, hinj, hinj, List.erase_comm]
        refine ext_of rfl rfl rfl ?_ rfl rfl
        change revStrand (x.1, x.2.1 ++ y.2.1, y.2.2) :: _ = (_, _, _) :: _
        simp [revStrand]

/-- Joining the edges at several ends commutes with reversing everything. -/
theorem reverseAll_foldr_fuse (εs : List End) (d : Diagram Bool) :
    (εs.foldr fuse d).reverseAll = εs.foldr fuse d.reverseAll := by
  induction εs with
  | nil => rfl
  | cons ε εs ih => rw [List.foldr_cons, reverseAll_fuse, ih, List.foldr_cons]

/-- The numbers that remain when two numbers are struck out do not depend on the order in which
these two are listed. -/
theorem shiftDown_pair_comm (i j : ℕ) : shiftDown [i, j] = shiftDown [j, i] := by
  funext k
  unfold shiftDown
  rw [((List.Perm.swap j i []).filter _).length_eq]

/-- The removal of chords depends only on which chords are listed. -/
theorem removeChords_congr {cs cs' : List ℕ} (h : ∀ c, c ∈ cs ↔ c ∈ cs') (d : Diagram Bool) :
    d.removeChords cs = d.removeChords cs' := by
  unfold removeChords
  simp only [h]

/-- Reversing everything commutes with the deletion of a long strand. -/
theorem reverseAll_delete (ε : End) (d : Diagram Bool) :
    (Diagram.delete ε d).reverseAll = Diagram.delete ε d.reverseAll := by
  have hs := strandAt_reverseAll d ε
  unfold Diagram.delete
  rw [hs]
  rcases d.strandAt ε with _ | ⟨i | a, w, j | b⟩
  · rfl
  · change (if i < d.ends ∧ j < d.ends ∧ i ≠ j then _ else d).reverseAll =
      if j < d.ends ∧ i < d.ends ∧ j ≠ i then _ else d.reverseAll
    by_cases h : i < d.ends ∧ j < d.ends ∧ i ≠ j
    · have he : d.reverseAll.strands.erase (revStrand (End.tangle i, w, End.tangle j)) =
          (d.strands.erase (End.tangle i, w, End.tangle j)).map revStrand :=
        (map_erase_of_forall fun b _ hb => revStrand_injective hb).symm
      rw [if_pos h, if_pos ⟨h.2.1, h.1, h.2.2.symm⟩, reverseAll_setEnds, reverseAll_mapEnds,
        reverseAll_removeChords, shiftDown_pair_comm i j,
        removeChords_congr (cs' := w.reverse.filterMap Mark.chord) fun c => by
          simp only [List.mem_filterMap, List.mem_reverse]]
      change _ = ((removeChords (w.reverse.filterMap Mark.chord) (d.reverseAll.setStrands
        (d.reverseAll.strands.erase (revStrand (End.tangle i, w, End.tangle j))))).mapEnds
          (End.map (shiftDown [j, i]) id id)).setEnds (d.ends - 2)
      rw [he]
      rfl
    · rw [if_neg h, if_neg fun h' => h ⟨h'.2.1, h'.1, h'.2.2.symm⟩]
  · rfl
  · rfl
  · rfl

/-- The parity of the wens before a mark that a word holds once, for the word read backwards. -/
theorem wenParityTo_reverse {w : List Mark} {z : Mark} (hz : z ≠ Mark.wen) (hm : z ∈ w)
    (hc : w.count z ≤ 1) :
    wenParityTo w.reverse z = (decide (wenCount w % 2 = 1) != wenParityTo w z) := by
  obtain ⟨p, r, rfl⟩ := List.append_of_mem hm
  have hp : z ∉ p := fun h => by
    have := List.count_pos_iff.2 h
    simp only [List.count_append, List.count_cons_self] at hc
    omega
  have hr : z ∉ r := fun h => by
    have := List.count_pos_iff.2 h
    simp only [List.count_append, List.count_cons_self] at hc
    omega
  have key : ∀ u v : List Mark, z ∉ u →
      (u ++ z :: v).takeWhile (fun y => decide (y ≠ z)) = u := fun u v hu => by
    have h1 : ∀ y ∈ u, decide (y ≠ z) = true := fun y hy =>
      decide_eq_true fun h : y = z => hu (h ▸ hy)
    rw [List.takeWhile_append_of_pos h1]
    simp
  unfold wenParityTo
  rw [key p r hp]
  simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.cons_append,
    List.nil_append]
  rw [key _ _ fun h => hr (List.mem_reverse.1 h)]
  unfold wenCount
  rw [List.count_append, List.count_cons_of_ne hz, List.count_reverse]
  rcases Nat.mod_two_eq_zero_or_one (p.count Mark.wen) with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one (r.count Mark.wen) with h2 | h2 <;>
    simp [Nat.add_mod, h1, h2]

/-- The copies of a mark when an edge between two vertices is doubled from its other end: they
stand in the opposite order. -/
theorem unzipMark_reverse (signs : List Bool) {t t' : Bool} {w : List Mark} (o : Bool)
    (ht : t = t' ↔ wenCount w % 2 = 1) (hc : ∀ z ≠ Mark.wen, w.count z ≤ 1) (x : Mark) :
    unzipMark signs t' w.reverse o x = (unzipMark signs t w o x).reverse := by
  have key : ∀ (s : Bool) {z : Mark}, z ≠ Mark.wen → z ∈ w →
      (s == (t' != wenParityTo w.reverse z)) = !(s == (t != wenParityTo w z)) := by
    intro s z hz hzw
    rw [wenParityTo_reverse hz hzw (hc z hz)]
    have h1 : decide (wenCount w % 2 = 1) = (t == t') := by
      rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq]
      exact ht.symm
    rw [h1]
    cases s <;> cases t <;> cases t' <;> cases wenParityTo w z <;> rfl
  rcases x with (k | k) | u
  · change unzipMark _ _ _ _ (Mark.over k) = (unzipMark _ _ _ _ (Mark.over k)).reverse
    rw [unzipMark_over, unzipMark_over]
    simp only [List.mem_reverse]
    by_cases h : Mark.under k ∈ w
    · rw [if_pos h, if_pos h, key _ (under_ne_wen k) h]
      cases signs.getD k true == (t != wenParityTo w (Mark.under k)) <;> rfl
    · rw [if_neg h, if_neg h]
      rfl
  · change unzipMark _ _ _ _ (Mark.under k) = (unzipMark _ _ _ _ (Mark.under k)).reverse
    rw [unzipMark_under, unzipMark_under]
    simp only [List.mem_reverse]
    by_cases h : Mark.over k ∈ w
    · rw [if_pos h, if_pos h, key _ (over_ne_wen k) h]
      cases signs.getD k true == (t != wenParityTo w (Mark.over k)) <;> rfl
    · rw [if_neg h, if_neg h]
      rfl
  · rfl

/-- The copies of an edge between two vertices glued into the reversed diagram. -/
theorem same_reverseAll_edgeGlue {v v' : ℕ} {Z : Diagram Bool} (hZ : EdgeCut v v' Z)
    (wi wo : List Mark) : Same (edgeGlue v v' wi wo Z).reverseAll
      (edgeGlue v' v wi.reverse wo.reverse Z.reverseAll) := by
  have hpre : (edgePre v v' wi wo Z).reverseAll =
      edgePre v' v wi.reverse wo.reverse Z.reverseAll := rfl
  obtain ⟨hs, ht, hn, -⟩ := hZ.pre wi wo
  have hp : (edgeLegs v v').Perm (edgeLegs v' v) :=
    (List.Perm.swap _ _ _).trans (((List.Perm.swap _ _ _).cons _).cons _)
  unfold edgeGlue
  rw [reverseAll_setVertices, reverseAll_mapEnds, reverseAll_foldr_fuse, hpre,
    shiftDown_pair_comm v' v, max_comm v' v, min_comm v' v]
  refine Same.setVertices _ (Same.mapEnds _ (same_foldr_fuse_of_perm ?_ ?_ hn hp))
  · rw [← hpre, starts_reverseAll]
    exact ht
  · rw [← hpre, stops_reverseAll]
    exact hs

/-- An edge between two vertices can be unzipped in the reversed diagram, starting from its other
end. -/
theorem EdgeUnzippable.reverseAll (hd : d.Valid) {v v' : ℕ} (hu : EdgeUnzippable v v' d) :
    EdgeUnzippable v' v d.reverseAll := by
  obtain ⟨hvv, h1, h2, h1', h2', w, hw, hp⟩ := hu
  have hsm := List.mem_of_find?_eq_some hw
  refine ⟨hvv.symm, ?_, ?_, ?_, ?_, w.reverse, ?_, ?_⟩
  · rw [isOut_iff, stops_reverseAll]
    exact strandFrom_isSome_iff.1 h1'
  · rw [isOut_iff, stops_reverseAll]
    exact strandFrom_isSome_iff.1 h2'
  · rw [strandFrom_isSome_iff, starts_reverseAll]
    exact isOut_iff.1 h1
  · rw [strandFrom_isSome_iff, starts_reverseAll]
    exact isOut_iff.1 h2
  · rw [strandFrom_reverseAll, ArrowFlow.strandInto_eq_some (ArrowFlow.sep2_of_valid hd) hsm rfl]
    rfl
  · unfold wenCount at hp ⊢
    rw [List.count_reverse, ← hp]
    exact eq_comm

/-- The rest of a diagram without the edge between the stems of two vertices, reversed. -/
theorem reverseAll_edgeRest {v v' : ℕ} {D : Diagram Bool} (hD : D.HasSkeleton) {w : List Mark}
    (hs : D.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0)) :
    (edgeRest v D).reverseAll = edgeRest v' D.reverseAll := by
  have hsm := List.mem_of_find?_eq_some hs
  have h' : D.reverseAll.strandFrom (End.leg v' 0) =
      some (revStrand (End.leg v 0, w, End.leg v' 0)) := by
    rw [strandFrom_reverseAll, strandInto_of_mem_of_nodup hD.nodup_stops hsm]
    rfl
  have he : D.reverseAll.strands.erase (revStrand (End.leg v 0, w, End.leg v' 0)) =
      (D.strands.erase (End.leg v 0, w, End.leg v' 0)).map revStrand :=
    (map_erase_of_forall fun b _ hb => revStrand_injective hb).symm
  unfold edgeRest
  rw [hs, h']
  simp only
  rw [he]
  rfl

/-- The diagram and the words for the doubling of an edge between two vertices from its other end:
they are reversed. -/
theorem doubled_reverseAll (hd : d.Valid) {v v' : ℕ} {w : List Mark}
    (hw : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0))
    (hp : d.vertices.getD v true = d.vertices.getD v' true ↔ wenCount w % 2 = 1) :
    doubled v' w.reverse d.reverseAll =
      ((doubled v w d).1.reverseAll, (doubled v w d).2.1.reverse, (doubled v w d).2.2.reverse) := by
  have hsm : w ∈ d.words :=
    List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_of_find?_eq_some hw, rfl⟩)
  have hc : ∀ z ≠ Mark.wen, w.count z ≤ 1 := fun z hz => by
    by_cases hzw : z ∈ w
    · exact ((List.sublist_flatten_of_mem hsm).count_le z).trans
        (ArrowFlow.count_marks_of_valid hd hz (List.mem_flatten.2 ⟨w, hsm, hzw⟩)).le
    · rw [List.count_eq_zero_of_not_mem hzw]
      exact Nat.zero_le 1
  have h : ∀ o x, unzipMark d.chords (d.vertices.getD v' true) w.reverse o x =
      (unzipMark d.chords (d.vertices.getD v true) w o x).reverse :=
    fun o x => unzipMark_reverse d.chords o hp hc x
  unfold doubled
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change (d.reverseAll.bindMarks (unzipMark d.chords (d.vertices.getD v' true) w.reverse
      false)).setChords (d.chords ++ d.chords ++ d.chords ++ d.chords) = _
    rw [funext (h false), ← reverseAll_bindMarks]
    rfl
  · change w.reverse.flatMap (unzipMark d.chords (d.vertices.getD v' true) w.reverse false) = _
    rw [funext (h false)]
    exact List.reverse_flatMap.symm
  · change w.reverse.flatMap (unzipMark d.chords (d.vertices.getD v' true) w.reverse true) = _
    rw [funext (h true)]
    exact List.reverse_flatMap.symm

/-- **Reversing everything commutes with the unzip of an edge between two vertices**, up to the
order of the edges. -/
theorem same_reverseAll_edgeUnzipFrom (hd : d.Valid) {v v' : ℕ} (hu : EdgeUnzippable v v' d) :
    Same (edgeUnzipFrom v d).reverseAll (edgeUnzipFrom v' d.reverseAll) := by
  have hur := hu.reverseAll hd
  obtain ⟨w, hw, hp⟩ := id hu.2.2.2.2.2
  have hw' : d.reverseAll.strandFrom (End.leg v' 0) =
      some (End.leg v' 0, w.reverse, End.leg v 0) := by
    rw [strandFrom_reverseAll, strandInto_of_mem_of_nodup (HasSkeleton.nodup_stops hd.1)
      (List.mem_of_find?_eq_some hw)]
    rfl
  have hse : SameEnds d (doubled v w d).1 := sameEnds_reword _ _ d
  obtain ⟨u, hu'⟩ := hse.strandFrom hw
  unfold edgeUnzipFrom
  rw [hw, hw']
  simp only
  rw [if_pos ⟨trivial, hu⟩, if_pos ⟨trivial, hur⟩, doubled_reverseAll hd hw hp, reverseAll_compact,
    edgeUnzipWith_eq_edgeGlue (by rw [hu']; rfl), edgeUnzipWith_eq_edgeGlue]
  · rw [← reverseAll_edgeRest (hse.hasSkeleton hd.1) hu']
    exact (same_reverseAll_edgeGlue (hse.edgeCut hd.1 hu) _ _).compact_congr
  · rw [strandFrom_reverseAll, strandInto_of_mem_of_nodup (hse.hasSkeleton hd.1).nodup_stops
      (List.mem_of_find?_eq_some hu')]
    rfl

end Diagram

end WFoamB
