import Canon.Lemmas.WFoam.ChordRel.Join

/-!
# The unzip and the relations of chord diagrams

The unzip of an edge of a chord diagram, the sum over the ways to distribute the chord ends
of the edge between its two copies, sends relations to relations
(`WFoamB.ChordRel.respects_chordUnzip`). A 4T relation becomes a sum of 4T relations, one for
every distribution of the other chord ends of the edge, since the terms in which the two chord
ends that are next to each other lie on different copies cancel. A VI relation at another
vertex becomes a sum of VI relations, and one at an end of the edge becomes zero.
-/

namespace WFoamB.ChordRel

open Diagram SKTG ArrowFlow ArrowOp ChordSpace

variable {K : Type*} [Field K] {M : Type*} [AddCommMonoid M] {σ : Type}

/-! ### Sums over distributions and changes of the marks -/

/-- The sum of zeros over the distributions of a word. -/
theorem splitSum_zero (w : List Mark) : splitSum (fun _ _ => (0 : M)) w = 0 := by
  simp [splitSum]

/-- The sum over the distributions of a word without wens whose marks are renamed to chord
ends. -/
theorem splitSum_map_of_ne_wen (g : Mark → Mark) {w : List Mark} (hw : Mark.wen ∉ w)
    (hg : ∀ z ∈ w, g z ≠ Mark.wen) (F : List Mark → List Mark → M) :
    splitSum F (w.map g) = splitSum (fun a b => F (a.map g) (b.map g)) w := by
  induction w generalizing F with
  | nil => simp [splitSum_nil]
  | cons z t ih =>
    rw [List.mem_cons, not_or] at hw
    have hg' : ∀ x ∈ t, g x ≠ Mark.wen := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    rw [List.map_cons, splitSum_cons (hg z List.mem_cons_self), splitSum_cons (Ne.symm hw.1),
      ih hw.2 hg', ih hw.2 hg']
    rfl

/-- Changing the marks twice. -/
theorem bindMarks_bindMarks (f g : Mark → List Mark) (d : Diagram σ) :
    (d.bindMarks f).bindMarks g = d.bindMarks fun x => (f x).flatMap g := by
  rw [bindMarks_eq_reword, bindMarks_eq_reword, bindMarks_eq_reword, reword_reword]
  exact reword_congr (fun w _ => List.flatMap_assoc) _

/-- Moving a mark twice is moving it the second time. -/
theorem bindMarks_reF_reF {m z z' : Mark} (hz : z ≠ m) (hz' : z' ≠ m) (b b' : Bool)
    (d : Diagram σ) :
    (d.bindMarks (reF m z' b')).bindMarks (reF m z b) = d.bindMarks (reF m z b) := by
  rw [bindMarks_bindMarks]
  congr 1
  funext x
  by_cases hx : x = m
  · subst hx
    simp [reF_self]
  · by_cases hx' : x = z'
    · subst hx'
      rw [reF_right hx]
      cases b' <;> simp [reF_self]
    · rw [reF_of_ne hx hx' b']
      simp

/-- Removing a mark forgets that it was put next to an end. -/
theorem bindMarks_rmF_insertAt_self (ε : End) (m : Mark) (d : Diagram σ) :
    (Diagram.insertAt ε m d).bindMarks (rmF m) = d.bindMarks (rmF m) := by
  unfold Diagram.insertAt Diagram.bindMarks
  simp only [setStrands, strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, chords_mk,
    List.map_map]
  refine congrArg (fun L => Diagram.mk _ _ _ L _ _) (List.map_congr_left fun s _ => ?_)
  simp only [Function.comp_apply]
  split_ifs <;> simp [rmF_self]

/-- Removing a mark twice is removing it once. -/
theorem bindMarks_rmF_rmF (m : Mark) (d : Diagram σ) :
    (d.bindMarks (rmF m)).bindMarks (rmF m) = d.bindMarks (rmF m) := by
  rw [bindMarks_bindMarks]
  congr 1
  funext x
  by_cases hx : x = m
  · subst hx
    simp [rmF_self]
  · simp [rmF_of_ne hx]

/-! ### The unzip as a closing step -/

/-- The edge from the leg `0` of `v` to the leg `0` of `v'` can be unzipped. -/
def UnzipAt (v v' : ℕ) (d : Diagram σ) : Prop :=
  Unzippable v v' d ∧
    (End.leg v 0, End.leg v' 0) ∈ d.strands.map fun s => (s.1, s.2.2)

/-- Whether an edge can be unzipped depends on the shape only. -/
theorem UnzipAt.congr {v v' : ℕ} {d d' : Diagram σ} (h : UnzipAt v v' d)
    (hs : SameShape d d') : UnzipAt v v' d' := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩ := h
  have hst : ∀ e, e ∈ d'.starts ↔ e ∈ d.starts := fun e => by
    have := hs.2.2.1.map fun p : End × End => p.1
    simp only [List.map_map, Function.comp_def] at this
    exact this.mem_iff
  have hsp : ∀ e, d'.isOut e = d.isOut e := fun e => by
    have := hs.2.2.1.map fun p : End × End => p.2
    simp only [List.map_map, Function.comp_def] at this
    rw [Bool.eq_iff_iff, isOut_iff, isOut_iff]
    exact this.mem_iff
  refine ⟨⟨h1, by rw [hs.2.1]; exact h2, by rw [hsp]; exact h3, by rw [hsp]; exact h4, ?_, ?_⟩,
    hs.2.2.1.mem_iff.2 h7⟩
  · exact strandFrom_isSome_iff.2 ((hst _).2 (strandFrom_isSome_iff.1 h5))
  · exact strandFrom_isSome_iff.2 ((hst _).2 (strandFrom_isSome_iff.1 h6))

/-- The diagram `Z` with the two copies of an unzipped edge from `v` to `v'`, with the words
`a` and `b`. -/
def unzipPre (v v' : ℕ) (a b : List Mark) (Z : Diagram σ) : Diagram σ :=
  Z.setStrands ((End.leg v 1, a, End.leg v' 2) :: (End.leg v 2, b, End.leg v' 1) :: Z.strands)

/-- The closing step of an unzip of the edge from `v` to `v'`. -/
def unzipClosing (v v' ne : ℕ) (vs : List Bool) : Closing where
  fused := [End.leg v' 1, End.leg v 2, End.leg v' 2, End.leg v 1]
  ren := End.map id (shiftDown [v, v']) id
  ends := ne
  vertices := (vs.eraseIdx (max v v')).eraseIdx (min v v')

/-- The chords of the rest of a diagram. -/
theorem chords_edgeRest (v : ℕ) (d : Diagram σ) : (edgeRest v d).chords = d.chords := by
  unfold edgeRest
  split <;> rfl

/-- The rest of a diagram with its marks changed. -/
theorem edgeRest_bindMarks (f : Mark → List Mark) (v : ℕ) (d : Diagram σ) :
    edgeRest v (d.bindMarks f) = (edgeRest v d).bindMarks f := by
  rw [bindMarks_eq_reword, bindMarks_eq_reword, edgeRest_reword, chords_edgeRest]

/-- The word of the edge of a diagram with its marks changed. -/
theorem edgeWord_bindMarks (f : Mark → List Mark) (v : ℕ) (d : Diagram σ) :
    edgeWord v (d.bindMarks f) = (edgeWord v d).flatMap f := by
  rw [bindMarks_eq_reword, edgeWord_reword rfl]

/-- The unzip as a closing step. -/
theorem unzipWith_eq {d : Diagram σ} {v : ℕ} (h : (d.strandFrom (End.leg v 0)).isSome)
    (v' : ℕ) (a b : List Mark) :
    unzipWith v v' a b d =
      (unzipClosing v v' d.ends d.vertices).finish (unzipPre v v' a b (edgeRest v d)) := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 h
  have key : ∀ (X : Diagram σ) (g : End → End) (vs : List Bool),
      ((X.mapEnds g).setVertices vs).setEnds X.ends = (X.mapEnds g).setVertices vs :=
    fun _ _ _ => rfl
  unfold unzipWith Closing.finish unzipPre edgeRest
  rw [hs]
  show _ = ((_ : Diagram σ).setVertices _).setEnds d.ends
  rw [← show ([End.leg v' 1, End.leg v 2, End.leg v' 2, End.leg v 1].foldr Diagram.fuse
      (d.setStrands ((End.leg v 1, a, End.leg v' 2) :: (End.leg v 2, b, End.leg v' 1) ::
        d.strands.erase s))).ends = d.ends from (counts_foldr_fuse _ _).1]
  rw [unzipClosing]
  exact (key _ _ _).symm

/-- The unzip commutes with changes of the marks. -/
theorem unzipWith_bindMarks {d : Diagram σ} {v : ℕ}
    (h : (d.strandFrom (End.leg v 0)).isSome) (v' : ℕ) (a b : List Mark)
    (f : Mark → List Mark) :
    unzipWith v v' (a.flatMap f) (b.flatMap f) (d.bindMarks f) =
      (unzipWith v v' a b d).bindMarks f := by
  have h' : ((d.bindMarks f).strandFrom (End.leg v 0)).isSome := by
    rw [bindMarks_eq_reword, strandFrom_reword, Option.isSome_map]
    exact h
  rw [unzipWith_eq h, unzipWith_eq h', ← Closing.finish_bindMarks, edgeRest_bindMarks]
  rfl

variable {v v' : ℕ} {d : Diagram σ}

/-- The edge that is unzipped. -/
theorem UnzipAt.exists_word (h : UnzipAt v v' d) (hd : d.HasSkeleton) :
    ∃ w, d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0) ∧
      edgeWord v d = w := by
  obtain ⟨s, hs, e⟩ := List.mem_map.1 h.2
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  cases hf : d.strandFrom (End.leg v 0) with
  | none =>
    have := List.find?_eq_none.1 hf s hs
    simp [e1] at this
  | some t =>
    have ht : t.1 = End.leg v 0 := of_decide_eq_true (List.find?_some (p := fun u : Strand =>
      decide (u.1 = End.leg v 0)) hf)
    have : t = s := List.inj_on_of_nodup_map hd.nodup_starts (List.mem_of_find?_eq_some hf) hs
      (ht.trans e1.symm)
    subst this
    refine ⟨t.2.1, by rw [← e1, ← e2], ?_⟩
    unfold edgeWord
    rw [hf]

/-- The start of the edge that is unzipped is a start of an edge. -/
theorem UnzipAt.isSome (h : UnzipAt v v' d) : (d.strandFrom (End.leg v 0)).isSome :=
  strandFrom_isSome_iff.2 (by
    obtain ⟨s, hs, e⟩ := List.mem_map.1 h.2
    exact List.mem_map.2 ⟨s, hs, (Prod.mk.inj e).1⟩)

/-- The rest of a diagram with chord ends only is ready for gluing. -/
theorem UnzipAt.edgeCut (h : UnzipAt v v' d) (hd : d.HasSkeleton)
    (hw : Mark.wen ∉ edgeWord v d) : EdgeCut v v' (edgeRest v d) := by
  obtain ⟨w, hs, e⟩ := h.exists_word hd
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.1
  refine EdgeCut.of_edgeUnzippable hd ⟨h1, h3, h4, h5, h6, w, hs, iff_of_false h2 ?_⟩
  rw [← e]
  have : wenCount (edgeWord v d) = 0 := by
    unfold wenCount
    exact List.count_eq_zero.2 hw
  omega

/-- The word of an edge of a chord diagram has no wen. -/
theorem wen_not_mem_edgeWord {d : Diagram Unit} (hd : IsChordDiagram d) (v : ℕ) :
    Mark.wen ∉ edgeWord v d := by
  intro h
  unfold edgeWord at h
  cases hs : d.strandFrom (End.leg v 0) with
  | none => rw [hs] at h; simp at h
  | some s =>
    rw [hs] at h
    exact hd.2.2.1 (Diagram.mem_marks.2 (Or.inl ⟨s, List.mem_of_find?_eq_some hs, h⟩))

/-- The two copies of the edge in a rest that is ready for gluing are ready for closing. -/
theorem ready_unzipPre {Z : Diagram σ} (hZ : EdgeCut v v' Z) (ne : ℕ) (vs : List Bool)
    (a b : List Mark) : (unzipClosing v v' ne vs).Ready (unzipPre v v' a b Z) := by
  obtain ⟨hs, ht, -, hm⟩ := hZ.pre a b
  have hT : (unzipPre v v' a b Z).stops.Perm (edgePre v v' a b Z).stops := List.Perm.swap _ _ _
  refine ⟨hs, hT.nodup_iff.2 ht, ?_, fun e he => ?_⟩
  · simp [unzipClosing, leg_inj, hZ.1, Ne.symm hZ.1]
  · have : e ∈ edgeLegs v v' := by
      simp only [unzipClosing, List.mem_cons, List.not_mem_nil, or_false] at he
      rw [edgeLegs_eq]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      tauto
    exact ⟨(hm e this).1, hT.mem_iff.2 (hm e this).2⟩

/-- An end that is no leg of the two vertices stays and is not both a start and a stop. -/
theorem stays_unzipPre {Z : Diagram σ} (hZ : EdgeCut v v' Z) {ε : End}
    (hε : ∀ l : Leg, ε ≠ End.leg v l ∧ ε ≠ End.leg v' l) (ne : ℕ) (vs : List Bool)
    (a b : List Mark) :
    (unzipClosing v v' ne vs).Stays ε (unzipPre v v' a b Z) ∧
      (ε ∈ (unzipPre v v' a b Z).starts → ε ∉ (unzipPre v v' a b Z).stops) := by
  refine ⟨⟨?_, fun e he hef h => map_shiftDown_pair_inj hZ.1 (hZ.ne_leg ?_ ?_) hε h⟩, ?_⟩
  · simp [unzipClosing, (hε 1).1, (hε 1).2, (hε 2).1, (hε 2).2]
  · simp only [unzipClosing, List.mem_cons, List.not_mem_nil, or_false, not_or] at hef
    simp only [unzipPre, Diagram.starts, Diagram.stops, setStrands, strands_mk, List.map_cons,
      List.mem_append, List.mem_cons] at he
    rcases he with (he | he | he) | (he | he | he)
    · exact absurd he hef.2.2.2
    · exact absurd he hef.2.1
    · exact Or.inl he
    · exact absurd he hef.2.2.1
    · exact absurd he hef.1
    · exact Or.inr he
  · simp only [unzipClosing, List.mem_cons, List.not_mem_nil, or_false, not_or] at hef
    rw [edgeLegs_eq]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    tauto
  · intro hs ht
    simp only [unzipPre, Diagram.starts, Diagram.stops, setStrands, strands_mk, List.map_cons,
      List.mem_cons] at hs ht
    rcases hs with hs | hs | hs
    · exact (hε 1).1 hs
    · exact (hε 2).1 hs
    · rcases ht with ht | ht | ht
      · exact (hε 2).2 ht
      · exact (hε 1).2 ht
      · exact hZ.2.2.2.1 ε hs ht

/-- The renaming of the vertices after an unzip, on legs. -/
theorem map_legsOf_shiftDown (V L : List ℕ) :
    (legsOf V).map (End.map id (shiftDown L) id) = legsOf (V.map (shiftDown L)) := by
  simp [legsOf, List.map_flatMap, List.flatMap_map, End.map]

/-- The diagrams of an unzip have their skeleton. -/
theorem hasSkeleton_unzipWith (h : UnzipAt v v' d) (hd : d.HasSkeleton) (hc : d.caps = 0)
    (hw : Mark.wen ∉ edgeWord v d) (a b : List Mark) :
    (unzipWith v v' a b d).HasSkeleton := by
  have hZ := h.edgeCut hd hw
  obtain ⟨w, hs, -⟩ := h.exists_word hd
  have hsm : (End.leg v 0, w, End.leg v' 0) ∈ d.strands := List.mem_of_find?_eq_some hs
  have hv : v < d.vertices.length := lt_of_leg_mem_skeletonEnds (hd.mem_iff.1
    (mem_strandEnds_of_mem_starts (List.mem_map.2 ⟨_, hsm, rfl⟩)))
  have hv' : v' < d.vertices.length := lt_of_leg_mem_skeletonEnds (hd.mem_iff.1
    (mem_strandEnds_of_mem_stops (List.mem_map.2 ⟨_, hsm, rfl⟩)))
  rw [unzipWith_eq h.isSome]
  refine Closing.hasSkeleton_finish (ready_unzipPre hZ _ _ a b)
    (R := (List.range d.ends).map End.tangle ++
      legsOf (((List.range d.vertices.length).erase v).erase v')) ?_ ?_
  · have hV : (List.range d.vertices.length).Perm
        (v :: v' :: ((List.range d.vertices.length).erase v).erase v') :=
      (List.perm_cons_erase (List.mem_range.2 hv)).trans
        ((List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm h.1.1)).2
          (List.mem_range.2 hv'))).cons _)
    have hE : (End.leg v 0 :: End.leg v' 0 :: (edgeRest v d).strandEnds).Perm
        ((List.range d.ends).map End.tangle ++
          legsOf (v :: v' :: ((List.range d.vertices.length).erase v).erase v')) := by
      have e : (edgeRest v d).strandEnds =
          (d.strands.erase (End.leg v 0, w, End.leg v' 0)).flatMap fun s => [s.1, s.2.2] := by
        unfold edgeRest
        rw [hs]
        rfl
      have hk : d.strandEnds.Perm d.skeletonEnds := hd
      rw [skeletonEnds_eq, hc, skelEnds_eq_legsOf] at hk
      rw [e]
      exact (((List.perm_cons_erase hsm).flatMap_right fun s : Strand => [s.1, s.2.2]).symm.trans hk).trans
        ((hV.flatMap_right _).append_left _)
    rw [List.perm_iff_count]
    intro x
    have hx := hE.count_eq x
    have e1 : (unzipPre v v' a b (edgeRest v d)).strandEnds =
        End.leg v 1 :: End.leg v' 2 :: End.leg v 2 :: End.leg v' 1 ::
          (edgeRest v d).strandEnds := rfl
    rw [e1]
    simp only [unzipClosing, legsOf, List.flatMap_cons, List.count_cons, List.count_append,
      List.cons_append, List.nil_append] at hx ⊢
    omega
  · have hc' : (unzipPre v v' a b (edgeRest v d)).caps = 0 := by
      show (edgeRest v d).caps = 0
      unfold edgeRest
      rw [hs]
      exact hc
    rw [hc', List.map_append, skelEnds_eq_legsOf]
    refine List.Perm.append (List.Perm.of_eq ?_) ?_
    · simp [unzipClosing, End.map, List.map_map, Function.comp_def]
    · show ((legsOf _).map (End.map id (shiftDown [v, v']) id)).Perm _
      rw [map_legsOf_shiftDown]
      refine List.Perm.flatMap_right _ ((map_shiftDown_pair_perm hv hv' h.1.1).trans
        (List.Perm.of_eq (congrArg List.range ?_)))
      simp only [unzipClosing, List.length_eraseIdx]
      have := h.1.1
      split_ifs <;> omega

variable {d : Diagram Unit}

/-- The terms of an unzip of a chord diagram are chord diagrams. -/
theorem isChordDiagram_unzipWith (h : UnzipAt v v' d) (hd : IsChordDiagram d)
    {a b : List Mark} (hab : (a ++ b).Perm (edgeWord v d)) :
    IsChordDiagram (unzipWith v v' a b d) := by
  have hS := hasSkeleton_unzipWith h hd.1.1 hd.2.1 (wen_not_mem_edgeWord hd v) a b
  obtain ⟨w, hs, hw⟩ := h.exists_word hd.1.1
  have hsm : (End.leg v 0, w, End.leg v' 0) ∈ d.strands := List.mem_of_find?_eq_some hs
  have hm : (unzipWith v v' a b d).marks.Perm d.marks := by
    rw [unzipWith_eq h.isSome]
    refine (Closing.marks_finish_perm _ _).trans ?_
    have e : (unzipPre v v' a b (edgeRest v d)).marks =
        a ++ (b ++ marksOf (d.strands.erase (End.leg v 0, w, End.leg v' 0)) d.loops) := by
      unfold edgeRest
      rw [hs]
      rfl
    rw [e, ← List.append_assoc]
    exact ((hw ▸ hab).append_right _).trans (marksOf_perm (List.perm_cons_erase hsm) d.loops).symm
  refine ⟨⟨hS, (hasChords_congr hm ?_).2 hd.1.2⟩, ?_, fun hh => hd.2.2.1 (hm.subset hh), ?_⟩
  · rw [unzipWith_eq h.isSome, Closing.chords_finish]
    exact congrArg List.length (chords_edgeRest v d)
  · rw [unzipWith_eq h.isSome, Closing.caps_finish]
    show (edgeRest v d).caps = 0
    unfold edgeRest
    rw [hs]
    exact hd.2.1
  · rw [unzipWith_eq h.isSome]
    exact hd.2.2.2

/-- The distributions of a word of chord ends have its marks. -/
theorem perm_of_mem_splitWord {w : List Mark} (hw : Mark.wen ∉ w) {p : List Mark × List Mark}
    (hp : p ∈ splitWord w) : (p.1 ++ p.2).Perm w := by
  have hf : ∀ u : List Mark, (∀ x ∈ u, x ∈ w) → u.filter (fun x => x ≠ Mark.wen) = u :=
    fun u hu => List.filter_eq_self.2 fun x hx => decide_eq_true fun e => hw (e ▸ hu x hx)
  have h := splitWord_filter_perm hp
  rwa [hf _ fun x hx => (mem_of_mem_splitWord hp x).1 (List.mem_append.1 hx),
    hf _ fun x hx => hx] at h

/-! ### The relations -/

/-- The unzip of the edge from `v` to `v'`, on classes. -/
noncomputable def unzipCls (K : Type*) [Field K] (v v' : ℕ) (d : Diagram Unit) : Classes K :=
  splitSum (fun a b => cls K (unzipWith v v' a b d)) (edgeWord v d)

/-- The unzip takes equal values on two writings of one chord diagram. -/
theorem unzipCls_rewrite {d' : Diagram Unit} (h : UnzipAt v v' d) (hd : IsChordDiagram d)
    (hd' : IsChordDiagram d') (hr : Rewritten d d') : unzipCls K v v' d = unzipCls K v v' d' := by
  have h' := h.congr hr.sameShape
  have hmap : ∀ g : Mark → Mark, d' = d.mapMarks g →
      (∀ D, IsChordDiagram D → IsChordDiagram (D.mapMarks g) →
        cls K D = cls K (D.mapMarks g)) → unzipCls K v v' d = unzipCls K v v' d' := by
    intro g e hg
    subst e
    rw [mapMarks_eq_bindMarks] at h' hd' ⊢
    have hfm : ∀ w : List Mark, w.flatMap (fun z => [g z]) = w.map g := fun w => by
      induction w with
      | nil => rfl
      | cons z t ih => rw [List.flatMap_cons, List.map_cons, ih]; rfl
    have hw := wen_not_mem_edgeWord hd v
    have hgw : ∀ z ∈ edgeWord v d, g z ≠ Mark.wen := fun z hz e => by
      have := wen_not_mem_edgeWord hd' v
      rw [edgeWord_bindMarks, hfm] at this
      exact this (List.mem_map.2 ⟨z, hz, e⟩)
    unfold unzipCls
    rw [edgeWord_bindMarks, hfm, splitSum_map_of_ne_wen g hw hgw]
    refine splitSum_congr fun p hp => ?_
    have hD := isChordDiagram_unzipWith h hd (perm_of_mem_splitWord hw hp)
    rw [← hfm, ← hfm, unzipWith_bindMarks h.isSome, ← mapMarks_eq_bindMarks]
    refine hg _ hD ?_
    rw [mapMarks_eq_bindMarks, ← unzipWith_bindMarks h.isSome]
    refine isChordDiagram_unzipWith h' hd' ?_
    rw [← List.flatMap_append, edgeWord_bindMarks]
    exact (perm_of_mem_splitWord hw hp).flatMap_right _
  rcases hr with hr | ⟨σ, e⟩ | ⟨c, e⟩
  · have hnd := HasSkeleton.nodup_starts hd.1.1
    have hf : d'.strandFrom (End.leg v 0) = d.strandFrom (End.leg v 0) :=
      (find?_eq_of_perm hr.2.2.2.2.1.symm fun x hx y hy px py =>
        List.inj_on_of_nodup_map hnd hx hy
          ((of_decide_eq_true px : x.1 = End.leg v 0).trans (of_decide_eq_true py).symm)).symm
    have hZ : Relisted (edgeRest v d) (edgeRest v d') := by
      unfold edgeRest
      rw [hf]
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 h.isSome
      rw [hs]
      exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1.erase s, hr.2.2.2.2.2⟩
    have hw' : edgeWord v d' = edgeWord v d := by
      unfold edgeWord
      rw [hf]
    unfold unzipCls
    rw [hw']
    refine splitSum_congr fun p _ => ?_
    rw [unzipWith_eq h.isSome, unzipWith_eq h'.isSome, hr.1, hr.2.1]
    refine cls_relisted (Closing.relisted_finish _ ?_ (ready_unzipPre
      (h.edgeCut hd.1.1 (wen_not_mem_edgeWord hd v)) _ _ _ _))
    exact ⟨hZ.1, hZ.2.1, hZ.2.2.1, hZ.2.2.2.1, (hZ.2.2.2.2.1.cons _).cons _, hZ.2.2.2.2.2⟩
  · exact hmap _ e fun D hD hD' =>
      (respects_cls K).rewrite _ _ trivial hD hD' (Or.inr (Or.inl ⟨σ, rfl⟩))
  · exact hmap _ e fun D hD hD' =>
      (respects_cls K).rewrite _ _ trivial hD hD' (Or.inr (Or.inr ⟨c, rfl⟩))

/-- The unzip takes a 4T relation to a sum of 4T relations. -/
theorem unzipCls_fourT (h : UnzipAt v v' d) (hd : IsChordDiagram d) {a c : ℕ}
    (ha : a < d.chords.length) (hc : c < d.chords.length) (hac : a ≠ c) :
    evalTerms K (unzipCls K v v') (ArrowRel.fourTTerms d a c) = 0 := by
  set m := Mark.under a with hm
  set w := edgeWord v d with hwdef
  have h1 : Mark.over c ≠ m := over_ne_under c a
  have h2 : Mark.under c ≠ m := fun e => hac (Sum.inr.inj (Sum.inl.inj e)).symm
  have hmw : m ≠ Mark.wen := under_ne_wen a
  have hww : Mark.wen ∉ w := wen_not_mem_edgeWord hd v
  obtain ⟨sw, hs, hswe⟩ := h.exists_word hd.1.1
  rw [← hwdef] at hswe
  subst hswe
  have hsm : (End.leg v 0, w, End.leg v' 0) ∈ d.strands := List.mem_of_find?_eq_some hs
  let H : Mark → Bool → List Mark → List Mark → Classes K := fun z β p q =>
    cls K (unzipWith v v' p q (d.bindMarks (reF m z β)))
  have key : ∀ z, z ≠ m → z ≠ Mark.wen → z ∈ d.marks →
      unzipCls K v v' (ArrowRel.reattach d m z true) -
          unzipCls K v v' (ArrowRel.reattach d m z false) =
        splitSum (fun p q => H z true (p.flatMap (reF m z true)) (q.flatMap (reF m z true)) -
          H z false (p.flatMap (reF m z false)) (q.flatMap (reF m z false)))
          (w.flatMap (rmF m)) := by
    intro z hz hzw hzm
    have hcnt := count_marks_of_valid hd.1 hzw hzm
    have hp : d.marks.Perm (w ++ marksOf (d.strands.erase (End.leg v 0, w, End.leg v' 0)) d.loops) :=
      marksOf_perm (List.perm_cons_erase hsm) d.loops
    rw [hp.count_eq, List.count_append] at hcnt
    rw [← splitSum_reF_sub hmw hzw hz.symm (H z) (by omega) ?_]
    · unfold unzipCls
      rw [reattach_eq, reattach_eq, edgeWord_bindMarks, edgeWord_bindMarks]
    · intro hzword p q
      have hpos : 0 < w.count z := List.count_pos_iff.2 hzword
      have hnot : z ∉ marksOf (d.strands.erase (End.leg v 0, w, End.leg v' 0)) d.loops :=
        fun hh => by
          have := List.count_pos_iff.2 hh
          omega
      have hsome : ∀ β, ((d.bindMarks (reF m z β)).strandFrom (End.leg v 0)).isSome := fun β =>
        (h.congr (sameShape_bindMarks _ d)).isSome
      simp only [H]
      rw [unzipWith_eq (hsome true), unzipWith_eq (hsome false), edgeRest_bindMarks,
        edgeRest_bindMarks]
      refine congrArg (fun Z => cls K ((unzipClosing v v' d.ends d.vertices).finish
        (unzipPre v v' p q Z))) ?_
      rw [bindMarks_eq_reword, bindMarks_eq_reword]
      refine reword_congr (fun u hu => flatMap_reF_congr (fun hh => hnot ?_) true false) _
      have e : (edgeRest v d).marks =
          marksOf (d.strands.erase (End.leg v 0, w, End.leg v' 0)) d.loops := by
        unfold edgeRest
        rw [hs]
        rfl
      exact e ▸ List.mem_flatten.2 ⟨u, hu, hh⟩
  rw [evalTerms_fourTTerms, key _ h1 (over_ne_wen c) (over_mem_marks hd.1 hc),
    key _ h2 (under_ne_wen c) (under_mem_marks hd.1 hc), ← splitSum_add,
    ← splitSum_zero (M := Classes K) (w.flatMap (rmF m))]
  refine splitSum_congr fun p hp => ?_
  let Q := (unzipWith v v' p.1 p.2 d).bindMarks (reF m (Mark.over c) true)
  have hR : IsChordDiagram (ArrowRel.reattach d m (Mark.over c) true) :=
    hd.reattach h1.symm (under_mem_marks hd.1 ha) (over_mem_marks hd.1 hc) true
  have hQ : IsChordDiagram Q := by
    show IsChordDiagram ((unzipWith v v' p.1 p.2 d).bindMarks _)
    rw [← unzipWith_bindMarks h.isSome]
    rw [reattach_eq] at hR
    refine isChordDiagram_unzipWith (h.congr (sameShape_bindMarks _ d)) hR ?_
    rw [edgeWord_bindMarks, ← List.flatMap_append]
    have hw' : Mark.wen ∉ w.flatMap (rmF m) := fun hh =>
      hww ((mem_flatMap_rmF_iff hmw.symm w).1 hh)
    refine ((perm_of_mem_splitWord hw' hp).flatMap_right _).trans (List.Perm.of_eq ?_)
    rw [List.flatMap_assoc]
    refine List.flatMap_congr fun x _ => ?_
    by_cases hx : x = m
    · subst hx
      simp [rmF_self, reF_self]
    · simp [rmF_of_ne hx]
  have hlen : Q.chords.length = d.chords.length := by
    show (unzipWith v v' p.1 p.2 d).chords.length = _
    rw [unzipWith_eq h.isSome, Closing.chords_finish]
    exact congrArg List.length (chords_edgeRest v d)
  have hval : ∀ z, z ≠ m → ∀ β, H z β (p.1.flatMap (reF m z β)) (p.2.flatMap (reF m z β)) =
      cls K (ArrowRel.reattach Q m z β) := fun z hz β => by
    simp only [H]
    rw [unzipWith_bindMarks h.isSome, reattach_eq, bindMarks_reF_reF hz h1]
  rw [hval _ h1, hval _ h1, hval _ h2, hval _ h2, ← evalTerms_fourTTerms (K := K)]
  exact (respects_cls K).fourT Q a c trivial hQ (by omega) (by omega) hac

/-- Two copies of the edge with a mark next to an end that is none of their ends. -/
theorem unzipPre_insertAt {ε : End} (h : ε ∉ (unzipClosing v v' 0 []).fused) (m : Mark)
    (a b : List Mark) (Z : Diagram σ) :
    unzipPre v v' a b (Diagram.insertAt ε m Z) = Diagram.insertAt ε m (unzipPre v v' a b Z) := by
  simp only [unzipClosing, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  simp [unzipPre, Diagram.insertAt, setStrands, Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2.1,
    Ne.symm h.2.2.2]

/-- A mark next to a leg at which the first copy starts goes first on it, one next to the leg
at which the second one starts goes first on that, and the same at the stops, last. -/
theorem relisted_unzip_slide {Z : Diagram σ} (hZ : EdgeCut v v' Z) (ne : ℕ) (vs : List Bool)
    (m : Mark) (a b : List Mark) :
    let F := fun X : Diagram σ => (unzipClosing v v' ne vs).finish X
    Relisted (F (unzipPre v v' a b (Diagram.insertAt (End.leg v 1) m Z)))
        (F (unzipPre v v' (m :: a) b Z)) ∧
      Relisted (F (unzipPre v v' a b (Diagram.insertAt (End.leg v 2) m Z)))
        (F (unzipPre v v' a (m :: b) Z)) ∧
      Relisted (F (unzipPre v v' a b (Diagram.insertAt (End.leg v' 1) m Z)))
        (F (unzipPre v v' a (b ++ [m]) Z)) ∧
      Relisted (F (unzipPre v v' a b (Diagram.insertAt (End.leg v' 2) m Z)))
        (F (unzipPre v v' (a ++ [m]) b Z)) := by
  intro F
  obtain ⟨hvv, -, -, hst, a1, a2, b1, b2, -, -, -, -⟩ := id hZ
  have hR := ready_unzipPre hZ ne vs a b
  have hne : ∀ (x y : ℕ) (l l' : Leg), (x ≠ y ∨ l ≠ l') → End.leg x l ≠ End.leg y l' :=
    fun x y l l' hh e => hh.elim (· (leg_inj.1 e).1) (· (leg_inj.1 e).2)
  have hfix : ∀ ε, ε ∈ (unzipClosing v v' ne vs).fused →
      Relisted (F (appendAt ε m (unzipPre v v' a b Z))) (F (prependAt ε m (unzipPre v v' a b Z))) :=
    fun ε hε => Closing.relisted_finish_appendAt_prependAt hR hε m
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hn : End.leg v 1 ∉ Z.starts := fun hh => hst _ hh a1
    have e1 : unzipPre v v' a b (Diagram.insertAt (End.leg v 1) m Z) =
        appendAt (End.leg v 1) m (unzipPre v v' a b Z) := by
      rw [insertAt_eq_appendAt hn]
      simp [unzipPre, appendAt, setStrands, hne v' v _ _ (Or.inl (Ne.symm hvv))]
    have e2 : prependAt (End.leg v 1) m (unzipPre v v' a b Z) = unzipPre v v' (m :: a) b Z := by
      unfold unzipPre prependAt
      simp only [setStrands, strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk, chords_mk,
        List.map_cons]
      rw [if_true, if_neg (hne v v 2 1 (Or.inr (by decide))), map_if_start_eq_self hn]
    rw [e1, ← e2]
    exact hfix _ (by simp [unzipClosing])
  · have hn : End.leg v 2 ∉ Z.starts := fun hh => hst _ hh a2
    have e1 : unzipPre v v' a b (Diagram.insertAt (End.leg v 2) m Z) =
        appendAt (End.leg v 2) m (unzipPre v v' a b Z) := by
      rw [insertAt_eq_appendAt hn]
      simp [unzipPre, appendAt, setStrands, hne v' v _ _ (Or.inl (Ne.symm hvv))]
    have e2 : prependAt (End.leg v 2) m (unzipPre v v' a b Z) = unzipPre v v' a (m :: b) Z := by
      unfold unzipPre prependAt
      simp only [setStrands, strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk, chords_mk,
        List.map_cons]
      rw [if_true, if_neg (hne v v 1 2 (Or.inr (by decide))), map_if_start_eq_self hn]
    rw [e1, ← e2]
    exact hfix _ (by simp [unzipClosing])
  · have hn : End.leg v' 1 ∉ Z.stops := hst _ b1
    have e1 : unzipPre v v' a b (Diagram.insertAt (End.leg v' 1) m Z) =
        prependAt (End.leg v' 1) m (unzipPre v v' a b Z) := by
      rw [insertAt_eq_prependAt hn]
      simp [unzipPre, prependAt, setStrands, hne v v' _ _ (Or.inl hvv)]
    have e2 : appendAt (End.leg v' 1) m (unzipPre v v' a b Z) =
        unzipPre v v' a (b ++ [m]) Z := by
      unfold unzipPre appendAt
      simp only [setStrands, strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk, chords_mk,
        List.map_cons]
      rw [if_true, if_neg (hne v' v' 2 1 (Or.inr (by decide))), map_if_stop_eq_self hn]
    rw [e1, ← e2]
    exact relisted_symm (hfix _ (by simp [unzipClosing]))
  · have hn : End.leg v' 2 ∉ Z.stops := hst _ b2
    have e1 : unzipPre v v' a b (Diagram.insertAt (End.leg v' 2) m Z) =
        prependAt (End.leg v' 2) m (unzipPre v v' a b Z) := by
      rw [insertAt_eq_prependAt hn]
      simp [unzipPre, prependAt, setStrands, hne v v' _ _ (Or.inl hvv)]
    have e2 : appendAt (End.leg v' 2) m (unzipPre v v' a b Z) =
        unzipPre v v' (a ++ [m]) b Z := by
      unfold unzipPre appendAt
      simp only [setStrands, strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk, chords_mk,
        List.map_cons]
      rw [if_true, if_neg (hne v' v' 1 2 (Or.inr (by decide))), map_if_stop_eq_self hn]
    rw [e1, ← e2]
    exact relisted_symm (hfix _ (by simp [unzipClosing]))

/-- The unzip takes a VI relation to a sum of VI relations or to zero. -/
theorem unzipCls_vi (h : UnzipAt v v' d) (hd : IsChordDiagram d) {u : ℕ} {m : Mark}
    (hu : u < d.vertices.length) (hm : m ∈ d.marks) :
    evalTerms K (unzipCls K v v') (ArrowRel.viTerms d u m) = 0 := by
  set X := d.bindMarks (rmF m) with hXdef
  have hmw := hd.ne_wen hm
  have hXS : X.HasSkeleton := by
    show X.strandEnds.Perm _
    rw [hXdef, strandEnds_bindMarks]
    exact hd.1.1
  have hX : UnzipAt v v' X := h.congr (sameShape_bindMarks _ d)
  obtain ⟨w, hs, hwe⟩ := hX.exists_word hXS
  have hww : Mark.wen ∉ w := by
    rw [← hwe, hXdef, edgeWord_bindMarks]
    exact fun hh => wen_not_mem_edgeWord hd v ((mem_flatMap_rmF_iff hmw.symm _).1 hh)
  have hmnw : m ∉ w := by
    rw [← hwe, hXdef, edgeWord_bindMarks]
    exact not_mem_flatMap_rmF m _
  have hZ : EdgeCut v v' (edgeRest v X) := hX.edgeCut hXS (hwe ▸ hww)
  have hsm : (End.leg v 0, w, End.leg v' 0) ∈ X.strands := List.mem_of_find?_eq_some hs
  have h0 : End.leg v 0 ∈ X.starts := List.mem_map.2 ⟨_, hsm, rfl⟩
  have h0' : End.leg v' 0 ∈ X.stops := List.mem_map.2 ⟨_, hsm, rfl⟩
  set P := unzipClosing v v' X.ends X.vertices with hP
  let F : List Mark → List Mark → Diagram Unit → Classes K := fun a b Z =>
    cls K (P.finish (unzipPre v v' a b Z))
  have hval : ∀ ε, unzipCls K v v' (Diagram.insertAt ε m X) =
      splitSum (fun a b => F a b (edgeRest v (Diagram.insertAt ε m X)))
        (edgeWord v (Diagram.insertAt ε m X)) := fun ε => by
    unfold unzipCls
    refine splitSum_congr fun p _ => ?_
    rw [unzipWith_eq (hX.congr (sameShape_insertAt ε m X)).isSome]
    rfl
  have hother : ∀ ε, ε ≠ End.leg v 0 → ε ≠ End.leg v' 0 →
      unzipCls K v v' (Diagram.insertAt ε m X) =
        splitSum (fun a b => F a b (Diagram.insertAt ε m (edgeRest v X))) w := fun ε e e' => by
    obtain ⟨r1, r2⟩ := edgeRest_insertAt_of_ne hs e e' m
    rw [hval, r1, r2, hwe]
  have hout : ∀ e, d.isOut e = X.isOut e := fun e => by
    rw [hXdef, bindMarks_eq_reword, isOut_reword]
  have hin : ∀ e, e ∈ X.starts → X.isOut e = false := fun e he => by
    rw [Bool.eq_false_iff]
    exact fun hh => hXS.not_mem_stops he (isOut_iff.1 hh)
  rw [evalTerms_viTerms]
  by_cases huv : u = v
  · subst huv
    obtain ⟨r1, r2⟩ := edgeRest_insertAt_stem hXS hs m
    have e0 : unzipCls K u v' (Diagram.insertAt (End.leg u 0) m X) =
        splitSum (fun a b => F (m :: a) b (edgeRest u X)) w +
          splitSum (fun a b => F a (m :: b) (edgeRest u X)) w := by
      rw [hval, r1, r2, hwe, splitSum_cons hmw]
    have e1 : unzipCls K u v' (Diagram.insertAt (End.leg u 1) m X) =
        splitSum (fun a b => F (m :: a) b (edgeRest u X)) w := by
      rw [hother _ (fun e => absurd (leg_inj.1 e).2 (by decide))
        fun e => hZ.1 (leg_inj.1 e).1]
      exact splitSum_congr fun p _ => cls_relisted (relisted_unzip_slide hZ _ _ m p.1 p.2).1
    have e2 : unzipCls K u v' (Diagram.insertAt (End.leg u 2) m X) =
        splitSum (fun a b => F a (m :: b) (edgeRest u X)) w := by
      rw [hother _ (fun e => absurd (leg_inj.1 e).2 (by decide))
        fun e => hZ.1 (leg_inj.1 e).1]
      exact splitSum_congr fun p _ => cls_relisted (relisted_unzip_slide hZ _ _ m p.1 p.2).2.1
    rw [Fin.sum_univ_three, e0, e1, e2, hout, hout, hout, hin _ h0, hX.1.2.2.1, hX.1.2.2.2.1]
    simp only [if_true, Bool.false_eq_true, if_false, Int.cast_one, one_smul, Int.cast_neg,
      neg_smul]
    abel
  by_cases huv' : u = v'
  · subst huv'
    obtain ⟨r1, r2⟩ := edgeRest_insertAt_stem' hXS hs m
    have e0 : unzipCls K v u (Diagram.insertAt (End.leg u 0) m X) =
        splitSum (fun a b => F (a ++ [m]) b (edgeRest v X)) w +
          splitSum (fun a b => F a (b ++ [m]) (edgeRest v X)) w := by
      rw [hval, r1, r2, hwe, splitSum_append, ← splitSum_add]
      refine splitSum_congr fun p _ => ?_
      rw [splitSum_cons hmw, splitSum_nil, splitSum_nil, List.append_nil, List.append_nil]
    have e1 : unzipCls K v u (Diagram.insertAt (End.leg u 1) m X) =
        splitSum (fun a b => F a (b ++ [m]) (edgeRest v X)) w := by
      rw [hother _ (fun e => absurd (leg_inj.1 e).2 (by decide))
        fun e => absurd (leg_inj.1 e).2 (by decide)]
      exact splitSum_congr fun p _ => cls_relisted (relisted_unzip_slide hZ _ _ m p.1 p.2).2.2.1
    have e2 : unzipCls K v u (Diagram.insertAt (End.leg u 2) m X) =
        splitSum (fun a b => F (a ++ [m]) b (edgeRest v X)) w := by
      rw [hother _ (fun e => absurd (leg_inj.1 e).2 (by decide))
        fun e => absurd (leg_inj.1 e).2 (by decide)]
      exact splitSum_congr fun p _ => cls_relisted (relisted_unzip_slide hZ _ _ m p.1 p.2).2.2.2
    rw [Fin.sum_univ_three, e0, e1, e2, hout, hout, hout, isOut_iff.2 h0',
      hin _ (strandFrom_isSome_iff.1 hX.1.2.2.2.2.1),
      hin _ (strandFrom_isSome_iff.1 hX.1.2.2.2.2.2)]
    simp only [if_true, Bool.false_eq_true, if_false, Int.cast_one, one_smul, Int.cast_neg,
      neg_smul]
    abel
  have hne : ∀ l l' : Leg, End.leg u l ≠ End.leg v l' ∧ End.leg u l ≠ End.leg v' l' :=
    fun _ _ => ⟨fun e => huv (leg_inj.1 e).1, fun e => huv' (leg_inj.1 e).1⟩
  have hvn : v < d.vertices.length := lt_of_leg_mem_skeletonEnds (hXS.mem_iff.1
    (mem_strandEnds_of_mem_starts h0))
  have hvn' : v' < d.vertices.length := lt_of_leg_mem_skeletonEnds (hXS.mem_iff.1
    (mem_strandEnds_of_mem_stops h0'))
  rw [Finset.sum_congr rfl fun l _ => by
      rw [hother _ (hne l 0).1 (hne l 0).2, hout (End.leg u l), smul_splitSum],
    Fin.sum_univ_three, ← splitSum_add, ← splitSum_add,
    ← splitSum_zero (M := Classes K) w]
  refine splitSum_congr fun p hp => ?_
  set C₀ := unzipPre v v' p.1 p.2 (edgeRest v X) with hC₀
  have hR := ready_unzipPre hZ X.ends X.vertices p.1 p.2
  have hstay := fun l => stays_unzipPre hZ (fun l' => hne l l') X.ends X.vertices p.1 p.2
  have hins : ∀ l, unzipPre v v' p.1 p.2 (Diagram.insertAt (End.leg u l) m (edgeRest v X)) =
      Diagram.insertAt (End.leg u l) m C₀ := fun l =>
    unzipPre_insertAt (by simp [unzipClosing, (hne l 1).1, (hne l 1).2, (hne l 2).1, (hne l 2).2])
      m _ _ _
  set v₀ := shiftDown [v, v'] u with hv₀
  set Q := Diagram.insertAt (End.leg v₀ 0) m (P.finish C₀) with hQdef
  have hQeq : Q = P.finish (Diagram.insertAt (End.leg u 0) m C₀) :=
    (Closing.finish_insertAt hR (hstay 0).1 (hstay 0).2 m).symm
  have hdT : IsChordDiagram (Diagram.insertAt (End.leg u 0) m X) := hd.insertAt hu hm 0
  have hQ : IsChordDiagram Q := by
    obtain ⟨r1, r2⟩ := edgeRest_insertAt_of_ne hs (hne 0 0).1 (hne 0 0).2 m
    have hT := hX.congr (sameShape_insertAt (End.leg u 0) m X)
    have := isChordDiagram_unzipWith hT hdT (a := p.1) (b := p.2) (by
      rw [r2, hwe]
      exact perm_of_mem_splitWord hww hp)
    rw [unzipWith_eq hT.isSome, r1, hins] at this
    rw [hQeq]
    exact this
  have hfix : ∀ q : List Mark, (∀ z ∈ q, z ∈ w) → q.flatMap (rmF m) = q := fun q hq => by
    rw [flatMap_rmF]
    exact List.filter_eq_self.2 fun z hz => decide_eq_true fun e => hmnw (e ▸ hq z hz)
  have hQC : Q.bindMarks (rmF m) = P.finish C₀ := by
    rw [hQdef, bindMarks_rmF_insertAt_self, ← Closing.finish_bindMarks]
    refine congrArg P.finish ?_
    show unzipPre v v' (p.1.flatMap (rmF m)) (p.2.flatMap (rmF m))
      ((edgeRest v X).bindMarks (rmF m)) = _
    rw [hfix _ fun z hz => (mem_of_mem_splitWord hp z).1 (Or.inl hz),
      hfix _ fun z hz => (mem_of_mem_splitWord hp z).1 (Or.inr hz), ← edgeRest_bindMarks,
      hXdef, bindMarks_rmF_rmF]
  have hins₀ : ∀ {ε : End} {Y : Diagram Unit}, (Diagram.insertAt ε m Y).chords = Y.chords ∧
      (Diagram.insertAt ε m Y).vertices = Y.vertices := ⟨rfl, rfl⟩
  have hlen : Q.chords.length = d.chords.length := by
    have e : C₀.chords = (edgeRest v X).chords := rfl
    rw [hQdef, hins₀.1, Closing.chords_finish, e, chords_edgeRest, hXdef, bindMarks_eq_reword]
    rfl
  have hv₀Q : v₀ < Q.vertices.length := by
    have e : ∀ (R : Closing) (Y : Diagram Unit), (R.finish Y).vertices = R.vertices :=
      fun _ _ => rfl
    have eX : X.vertices = d.vertices := rfl
    rw [hQdef, hins₀.2, e, hP]
    show v₀ < ((X.vertices.eraseIdx (max v v')).eraseIdx (min v v')).length
    rw [eX]
    rw [hv₀, shiftDown_pair, List.length_eraseIdx, List.length_eraseIdx]
    have := h.1.1
    split_ifs <;> omega
  have hsum := Closing.sum_vertex (K := K) (cls K) hR hQC (fun l => End.leg u l) (fun _ => rfl)
    (fun l => (hstay l).1) (fun l => (hstay l).2) <| by
      rw [← evalTerms_viTerms (K := K)]
      exact (respects_cls K).vi Q _ m trivial hQ hv₀Q (mem_marks_of_valid hd.1 hQ.1 hlen hm hmw)
  have hCout : ∀ l, C₀.isOut (End.leg u l) = X.isOut (End.leg u l) := fun l => by
    rw [Bool.eq_iff_iff, isOut_iff, isOut_iff]
    have e : (edgeRest v X).stops = (X.strands.erase (End.leg v 0, w, End.leg v' 0)).map
        fun t => t.2.2 := by
      unfold edgeRest
      rw [hs]
      rfl
    show End.leg u l ∈ End.leg v' 2 :: End.leg v' 1 :: (edgeRest v X).stops ↔ _
    rw [List.mem_cons, List.mem_cons, e, (mem_erase_ends hXS hsm _).2]
    simp [(hne l 2).2, (hne l 1).2, (hne l 0).2]
  rw [Fin.sum_univ_three] at hsum
  simp only [show ∀ l, (unzipPre v v' p.1 p.2 (edgeRest v X)).isOut (End.leg u l) =
    X.isOut (End.leg u l) from hCout] at hsum
  simp only [F]
  rw [hins, hins, hins]
  exact hsum

/-- The unzip respects the relations between diagrams in which the edge can be unzipped. -/
theorem respectsOn_unzipCls (v v' : ℕ) : RespectsOn K (UnzipAt v v') (unzipCls K v v') :=
  ⟨fun _ _ h hd hd' hr => unzipCls_rewrite h hd hd' hr,
    fun _ _ _ h hd ha hc hac => unzipCls_fourT h hd ha hc hac,
    fun _ _ _ h hd hu hm => unzipCls_vi h hd hu hm⟩

/-! ### The operation -/

/-- The ends of the edge that starts at an end depend on the shape only. -/
theorem SameShape.strandFrom_ends {d' : Diagram Unit} (h : SameShape d d') (hd : d.HasSkeleton)
    (ε : End) : (d'.strandFrom ε).map (fun s => (s.1, s.2.2)) =
      (d.strandFrom ε).map fun s => (s.1, s.2.2) := by
  have e : ∀ X : Diagram Unit, (X.strandFrom ε).map (fun s => (s.1, s.2.2)) =
      (X.strands.map fun s => (s.1, s.2.2)).find? fun p => decide (p.1 = ε) := fun X => by
    rw [List.find?_map]
    rfl
  rw [e, e]
  refine (find?_eq_of_perm h.2.2.1.symm fun p hp q hq ep eq => ?_).symm
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hp
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
  rw [List.inj_on_of_nodup_map hd.nodup_starts hs ht
    ((of_decide_eq_true ep : s.1 = ε).trans (of_decide_eq_true eq).symm)]

/-- The ends of the edge that stops at an end depend on the shape only. -/
theorem SameShape.strandInto_ends {d' : Diagram Unit} (h : SameShape d d') (hd : d.HasSkeleton)
    (ε : End) : (d'.strandInto ε).map (fun s => (s.1, s.2.2)) =
      (d.strandInto ε).map fun s => (s.1, s.2.2) := by
  have e : ∀ X : Diagram Unit, (X.strandInto ε).map (fun s => (s.1, s.2.2)) =
      (X.strands.map fun s => (s.1, s.2.2)).find? fun p => decide (p.2 = ε) := fun X => by
    rw [List.find?_map]
    rfl
  rw [e, e]
  refine (find?_eq_of_perm h.2.2.1.symm fun p hp q hq ep eq => ?_).symm
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hp
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
  rw [List.inj_on_of_nodup_map hd.nodup_stops hs ht
    ((of_decide_eq_true ep : s.2.2 = ε).trans (of_decide_eq_true eq).symm)]

/-- Where the edge can be unzipped, the terms are the distributions. -/
theorem chordUnzipFrom_of_unzipAt (h : UnzipAt v v' d) (hd : d.HasSkeleton) :
    chordUnzipFrom v d =
      (splitWord (edgeWord v d)).map fun p => (1, unzipWith v v' p.1 p.2 d) := by
  obtain ⟨w, hs, hw⟩ := h.exists_word hd
  unfold chordUnzipFrom
  rw [hs, hw]
  exact if_pos ⟨rfl, h.1⟩

/-- Where no edge can be unzipped, the diagram is the only term. -/
theorem chordUnzipFrom_of_not (h : ∀ v', ¬UnzipAt v v' d) : chordUnzipFrom v d = [(1, d)] := by
  unfold chordUnzipFrom
  split
  · rename_i x w v' l hs
    rw [if_neg]
    rintro ⟨rfl, hu⟩
    refine h v' ⟨hu, List.mem_map.2 ⟨_, List.mem_of_find?_eq_some hs, ?_⟩⟩
    have := of_decide_eq_true (List.find?_some (p := fun u : Strand =>
      decide (u.1 = End.leg v 0)) hs)
    exact Prod.ext this rfl
  · rfl

/-- The unzip of the edge that starts at a vertex respects the relations. -/
theorem respects_chordUnzipFrom (v : ℕ) :
    Respects K fun d => evalTerms K (cls K) (chordUnzipFrom v d) := by
  refine respects_of_shape fun d₀ _ => ?_
  by_cases h : ∃ v', UnzipAt v v' d₀
  · obtain ⟨v', hv'⟩ := h
    refine ⟨unzipCls K v v', ⟨fun d d' hP => (respectsOn_unzipCls v v').rewrite d d' (hv'.congr hP),
      fun d a b hP => (respectsOn_unzipCls v v').fourT d a b (hv'.congr hP),
      fun d u m hP => (respectsOn_unzipCls v v').vi d u m (hv'.congr hP)⟩, fun d hd hP => ?_⟩
    rw [chordUnzipFrom_of_unzipAt (hv'.congr hP) hd.1.1]
    unfold evalTerms unzipCls splitSum
    rw [List.map_map]
    simp [Function.comp_def]
  · refine ⟨cls K, respectsOn_cls _, fun d hd hP => ?_⟩
    rw [chordUnzipFrom_of_not fun v' hv' => h ⟨v', hv'.congr hP.symm⟩]
    simp

/-- The unzip at an end is one of two unzips, given the shape. -/
theorem chordUnzip_cases (ε : End) {d₀ : Diagram Unit} (hd₀ : d₀.HasSkeleton) :
    (∀ d, SameShape d₀ d → chordUnzip ε d = [(1, d)]) ∨
      ∃ u, ∀ d, SameShape d₀ d → chordUnzip ε d = chordUnzipFrom u d := by
  rcases ε with i | ⟨v, l⟩ | c
  · exact Or.inl fun d _ => rfl
  · by_cases hl : l = 0
    swap
    · exact Or.inl fun d _ => if_neg hl
    subst hl
    have hF := fun d (h : SameShape d₀ d) => h.strandFrom_ends hd₀ (End.leg v 0)
    have hI := fun d (h : SameShape d₀ d) => h.strandInto_ends hd₀ (End.leg v 0)
    cases hs : d₀.strandFrom (End.leg v 0) with
    | some s =>
      refine Or.inr ⟨v, fun d h => ?_⟩
      have := hF d h
      rw [hs] at this
      obtain ⟨t, ht, -⟩ := Option.map_eq_some_iff.1 this
      show chordUnzip (End.leg v 0) d = _
      simp [chordUnzip, ht]
    | none =>
      have hF' : ∀ d, SameShape d₀ d → d.strandFrom (End.leg v 0) = none := fun d h => by
        have := hF d h
        rw [hs] at this
        simpa using this
      cases hi : d₀.strandInto (End.leg v 0) with
      | none =>
        refine Or.inl fun d h => ?_
        have := hI d h
        rw [hi] at this
        show chordUnzip (End.leg v 0) d = _
        simp only [Option.map_none, Option.map_eq_none_iff] at this
        simp [chordUnzip, hF' d h, this]
      | some s =>
        obtain ⟨x, w, y⟩ := s
        have hT : ∀ d, SameShape d₀ d →
            ∃ w', d.strandInto (End.leg v 0) = some (x, w', y) := fun d h => by
          have := hI d h
          rw [hi] at this
          obtain ⟨⟨x', w', y'⟩, ht, e⟩ := Option.map_eq_some_iff.1 this
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
          exact ⟨w', ht⟩
        rcases x with k | ⟨v', l'⟩ | c
        · refine Or.inl fun d h => ?_
          obtain ⟨w', ht⟩ := hT d h
          show chordUnzip (End.leg v 0) d = _
          simp [chordUnzip, hF' d h, ht]
        · by_cases hl' : l' = 0
          · refine Or.inr ⟨v', fun d h => ?_⟩
            obtain ⟨w', ht⟩ := hT d h
            show chordUnzip (End.leg v 0) d = _
            simp [chordUnzip, hF' d h, ht, hl']
          · refine Or.inl fun d h => ?_
            obtain ⟨w', ht⟩ := hT d h
            show chordUnzip (End.leg v 0) d = _
            simp [chordUnzip, hF' d h, ht, hl']
        · refine Or.inl fun d h => ?_
          obtain ⟨w', ht⟩ := hT d h
          show chordUnzip (End.leg v 0) d = _
          simp [chordUnzip, hF' d h, ht]
  · exact Or.inl fun d _ => rfl

/-- The unzip at an end sends relations to relations. -/
theorem respects_chordUnzip (ε : End) :
    Respects K fun d => evalTerms K (cls K) (chordUnzip ε d) := by
  refine respects_of_shape fun d₀ hd₀ => ?_
  rcases chordUnzip_cases ε hd₀.1.1 with h | ⟨u, h⟩
  · exact ⟨cls K, respectsOn_cls _, fun d _ hP => by rw [h d hP]; simp⟩
  · have hu := respects_chordUnzipFrom (K := K) u
    exact ⟨fun d => evalTerms K (cls K) (chordUnzipFrom u d),
      ⟨fun d d' _ => hu.rewrite d d' trivial, fun d a b _ => hu.fourT d a b trivial,
        fun d v m _ => hu.vi d v m trivial⟩, fun d _ hP => by rw [h d hP]⟩

/-- The terms of an unzip of a chord diagram are chord diagrams. -/
theorem isChordDiagram_of_mem_chordUnzip (hd : IsChordDiagram d) (ε : End)
    {t : ℤ × Diagram Unit} (ht : t ∈ chordUnzip ε d) : IsChordDiagram t.2 := by
  rcases chordUnzip_cases ε hd.1.1 with h | ⟨u, h⟩ <;> rw [h d (SameShape.refl d)] at ht
  · rw [List.mem_singleton] at ht
    exact ht ▸ hd
  · by_cases hv : ∃ v', UnzipAt u v' d
    · obtain ⟨v', hv'⟩ := hv
      rw [chordUnzipFrom_of_unzipAt hv' hd.1.1] at ht
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
      exact isChordDiagram_unzipWith hv' hd
        (perm_of_mem_splitWord (wen_not_mem_edgeWord hd u) hp)
    · rw [chordUnzipFrom_of_not fun v' h' => hv ⟨v', h'⟩, List.mem_singleton] at ht
      exact ht ▸ hd

end WFoamB.ChordRel
