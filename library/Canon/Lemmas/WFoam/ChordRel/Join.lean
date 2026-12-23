import Canon.Lemmas.WFoam.ChordRel.Natural

/-!
# The closing steps of the operations with two inputs

An insertion, a disjoint union or a stick-on cuts the first input, puts it next to the second
one and closes up. This file shows that these closing steps give chord diagrams
(`WFoamB.ChordRel.JoinsAt`), and that in the resulting diagrams a chord end of the first input
slides across the second input (`WFoamB.ChordRel.cls_slide_insert`,
`WFoamB.ChordRel.cls_slide_stick`).

## Main definitions

* `WFoamB.ChordRel.IsCut x y T A`: `A` is the diagram `T` with one edge or closed component cut
  open, the piece that reaches the cut stopping at `x` and the other starting at `y`.
* `WFoamB.ChordRel.JoinsAt P A b`: the closing step `P` closes `A` next to `b`.
-/

namespace WFoamB.ChordRel

open Diagram SKTG ArrowFlow

variable {K : Type*} [Field K]

/-- The legs of the listed vertices. -/
def legsOf (V : List ℕ) : List End :=
  V.flatMap fun v => [End.leg v 0, End.leg v 1, End.leg v 2]

/-- The ends of a skeleton without caps. -/
theorem skelEnds_eq_legsOf (n v : ℕ) :
    skelEnds n v 0 = (List.range n).map End.tangle ++ legsOf (List.range v) := by
  simp [skelEnds, legsOf]

/-- The legs of the listed vertices, shifted. -/
theorem map_legsOf (n k c : ℕ) (V : List ℕ) :
    (legsOf V).map (End.map (· + n) (· + k) (· + c)) = legsOf (V.map (· + k)) := by
  simp [legsOf, List.map_flatMap, List.flatMap_map, End.map]

/-- The vertices of a skeleton, split. -/
theorem legsOf_range_add (v w : ℕ) :
    legsOf (List.range (v + w)) = legsOf (List.range v) ++ legsOf ((List.range w).map (· + v)) := by
  rw [List.range_add, legsOf, List.flatMap_append]
  simp [legsOf, List.flatMap_map, Nat.add_comm]

/-- The legs among the legs of the listed vertices. -/
theorem leg_mem_legsOf {V : List ℕ} {v : ℕ} {l : Leg} : End.leg v l ∈ legsOf V ↔ v ∈ V := by
  simp only [legsOf, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, leg_inj]
  constructor
  · rintro ⟨u, hu, h⟩
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact hu
  · intro hv
    refine ⟨v, hv, ?_⟩
    fin_cases l <;> simp

/-- A tangle end is named by its number. -/
theorem tangle_inj {i j : ℕ} : End.tangle i = End.tangle j ↔ i = j :=
  ⟨fun h => Sum.inl.inj h, congrArg _⟩

/-! ### Cuts -/

/-- `A` is `T` with one edge or closed component cut open: it has the same ends, vertices,
chords and marks, and one further start `y` and one further stop `x`. -/
structure IsCut (x y : End) (T A : Diagram Unit) : Prop where
  /-- The tangle ends are kept. -/
  ends : A.ends = T.ends
  /-- The vertices are kept. -/
  vertices : A.vertices = T.vertices
  /-- The caps are kept. -/
  caps : A.caps = T.caps
  /-- The chords are kept. -/
  chords : A.chords = T.chords
  /-- The marks are kept. -/
  marks : A.marks.Perm T.marks
  /-- The edges start where they did, and at `y`. -/
  starts : A.starts.Perm (y :: T.starts)
  /-- The edges stop where they did, and at `x`. -/
  stops : A.stops.Perm (x :: T.stops)

/-- The ends of a cut diagram. -/
theorem IsCut.strandEnds {x y : End} {T A : Diagram Unit} (h : IsCut x y T A) :
    A.strandEnds.Perm (x :: y :: T.strandEnds) := by
  rw [List.perm_iff_count]
  intro e
  rw [count_strandEnds, h.starts.count_eq, h.stops.count_eq]
  simp only [List.count_cons, count_strandEnds]
  omega

/-! ### Closing next to the second input -/

/-- The closing step `P` closes the diagram `A` next to `b`: what is juxtaposed is ready for it,
the result is a diagram with its skeleton, and the legs of the vertices of the two keep their
names and stay, each at the start or at the stop of one edge. -/
structure JoinsAt (P : Closing) (A b : Diagram Unit) : Prop where
  /-- The juxtaposition is ready. -/
  ready : P.Ready (juxt A b)
  /-- The result has its skeleton. -/
  skeleton : (P.finish (juxt A b)).HasSkeleton
  /-- The vertices of the two inputs are vertices of the result. -/
  length_vertices : A.vertices.length + b.vertices.length ≤ P.vertices.length
  /-- Their legs keep their names and stay. -/
  leg : ∀ v l, v < A.vertices.length + b.vertices.length →
    P.ren (End.leg v l) = End.leg v l ∧ P.Stays (End.leg v l) (juxt A b) ∧
      (End.leg v l ∈ (juxt A b).starts → End.leg v l ∉ (juxt A b).stops)

/-- A way to show that a closing step closes two diagrams. -/
theorem joinsAt_of {P : Closing} {A b : Diagram Unit} {R : List End} (hf : P.fused.Nodup)
    (hm : ∀ e ∈ P.fused, e ∈ (juxt A b).starts ∧ e ∈ (juxt A b).stops)
    (hfix : ∀ e ∈ P.fused, e ∉ R)
    (hE : (juxt A b).strandEnds.Perm (P.fused ++ P.fused ++ R))
    (hR : (R.map P.ren).Perm (skelEnds P.ends P.vertices.length (juxt A b).caps))
    (hv : A.vertices.length + b.vertices.length ≤ P.vertices.length)
    (hleg : ∀ v l, v < A.vertices.length + b.vertices.length →
      P.ren (End.leg v l) = End.leg v l ∧ End.leg v l ∈ R) : JoinsAt P A b := by
  have hRm : (R.map P.ren).Nodup := by
    refine hR.nodup_iff.2 ?_
    exact nodup_skeletonEnds (mk P.ends P.vertices (juxt A b).caps [] [] ([] : List Unit))
  have hRn : R.Nodup := hRm.of_map _
  have hc : ∀ e, (juxt A b).starts.count e + (juxt A b).stops.count e =
      P.fused.count e + P.fused.count e + R.count e := fun e => by
    rw [← count_strandEnds, hE.count_eq, List.count_append, List.count_append]
  have hbound : ∀ e, (juxt A b).starts.count e ≤ 1 ∧ (juxt A b).stops.count e ≤ 1 := fun e => by
    have h := hc e
    by_cases he : e ∈ P.fused
    · have h1 := List.count_pos_iff.2 (hm e he).1
      have h2 := List.count_pos_iff.2 (hm e he).2
      rw [List.count_eq_zero.2 (hfix e he), hf.count, if_pos he] at h
      omega
    · rw [hf.count, if_neg he, hRn.count] at h
      split_ifs at h <;> omega
  have hready : P.Ready (juxt A b) :=
    ⟨List.nodup_iff_count_le_one.2 fun e => (hbound e).1,
      List.nodup_iff_count_le_one.2 fun e => (hbound e).2, hf, hm⟩
  refine ⟨hready, Closing.hasSkeleton_finish hready hE hR, hv, fun v l hvl => ?_⟩
  obtain ⟨h1, h2⟩ := hleg v l hvl
  have hnf : End.leg v l ∉ P.fused := fun h => hfix _ h h2
  refine ⟨h1, ⟨hnf, fun e he hef hee => ?_⟩, fun hs ht => ?_⟩
  · have he' : 0 < (juxt A b).starts.count e + (juxt A b).stops.count e := by
      rcases List.mem_append.1 he with h | h <;> have := List.count_pos_iff.2 h <;> omega
    rw [hc e, List.count_eq_zero.2 hef, Nat.zero_add] at he'
    exact List.inj_on_of_nodup_map hRm (List.count_pos_iff.1 he') h2 hee
  · have h := hc (End.leg v l)
    rw [List.count_eq_zero.2 hnf, hRn.count, if_pos h2] at h
    have h3 := List.count_pos_iff.2 hs
    have h4 := List.count_pos_iff.2 ht
    omega

/-- The value of a closing step on two chord diagrams is a chord diagram. -/
theorem JoinsAt.isChordDiagram {P : Closing} {T A b : Diagram Unit} (h : JoinsAt P A b)
    (hT : IsChordDiagram T) (hm : A.marks.Perm T.marks) (hc : A.chords = T.chords)
    (hcaps : A.caps = T.caps) (hb : IsChordDiagram b) (he : P.ends = 1 ∨ P.ends = 2) :
    IsChordDiagram (P.finish (juxt A b)) := by
  have hm' : (P.finish (juxt A b)).marks.Perm (juxt T b).marks := by
    refine (P.marks_finish_perm _).trans ?_
    refine (marks_juxt_perm A b).trans ?_
    rw [hc]
    exact (hm.append_right _).trans (marks_juxt_perm T b).symm
  refine ⟨⟨h.skeleton, (hasChords_congr hm' ?_).2 (hT.1.juxt hb.1).2⟩, ?_, ?_, he⟩
  · rw [Closing.chords_finish]
    simp [juxt, hc]
  · rw [Closing.caps_finish]
    show A.caps + b.caps = 0
    rw [hcaps, hT.2.1, hb.2.1]
  · intro hw
    rcases List.mem_append.1 ((marks_juxt_perm T b).subset (hm'.subset hw)) with h' | h'
    · exact hT.2.2.1 h'
    · obtain ⟨z, hz, hze⟩ := List.mem_map.1 h'
      exact hb.2.2.1 ((Mark.map_eq_wen _ z).1 hze ▸ hz)

/-- The starts of a juxtaposition. -/
theorem starts_juxt (A b : Diagram Unit) : (juxt A b).starts =
    A.starts ++ b.starts.map (End.map (· + A.ends) (· + A.vertices.length) (· + A.caps)) := by
  simp [Diagram.starts, juxt, Function.comp_def]

/-- The stops of a juxtaposition. -/
theorem stops_juxt (A b : Diagram Unit) : (juxt A b).stops =
    A.stops ++ b.stops.map (End.map (· + A.ends) (· + A.vertices.length) (· + A.caps)) := by
  simp [Diagram.stops, juxt, Function.comp_def]

/-- The ends of two diagrams with their skeleta, juxtaposed after a cut of the first. -/
theorem strandEnds_juxt_cut {x y : End} {T A b : Diagram Unit} (hcut : IsCut x y T A)
    (hT : T.HasSkeleton) (hTc : T.caps = 0) (hb : b.HasSkeleton) (hbc : b.caps = 0) :
    (juxt A b).strandEnds.Perm ((x :: y :: ((List.range T.ends).map End.tangle ++
        legsOf (List.range T.vertices.length))) ++
      (((List.range b.ends).map fun i => End.tangle (i + T.ends)) ++
        legsOf ((List.range b.vertices.length).map (· + T.vertices.length)))) := by
  rw [strandEnds_juxt, hcut.ends, hcut.vertices]
  refine List.Perm.append (hcut.strandEnds.trans ((List.Perm.cons y ?_).cons x)) ?_
  · refine (hT.trans (List.Perm.of_eq ?_))
    rw [skeletonEnds_eq, hTc, skelEnds_eq_legsOf]
  · refine ((List.Perm.map _ hb).trans (List.Perm.of_eq ?_))
    rw [skeletonEnds_eq, hbc, skelEnds_eq_legsOf, List.map_append, map_legsOf, List.map_map]
    rfl

/-- The closing step of an insertion into a diagram with `ne` tangle ends and the vertices
`vs`, of a tangle whose edge starts at its end `i` and stops at its end `j`. -/
def insertClosing (ne : ℕ) (vs : List Bool) (i j : ℕ) : Closing :=
  ⟨[End.tangle (ne + j), End.tangle (ne + i)], id, ne, vs⟩

/-- The closing step of an insertion closes. -/
theorem joinsAt_insert {T A b : Diagram Unit} {i j : ℕ}
    (hcut : IsCut (End.tangle (T.ends + i)) (End.tangle (T.ends + j)) T A)
    (hT : T.HasSkeleton) (hTc : T.caps = 0) (hb : b.HasSkeleton) (hbc : b.caps = 0)
    (hbe : b.ends = 2) (hij : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0) (hi : End.tangle i ∈ b.starts)
    (hj : End.tangle j ∈ b.stops) :
    JoinsAt (insertClosing T.ends (T.vertices ++ b.vertices) i j) A b := by
  have hne : i ≠ j := by omega
  refine joinsAt_of (R := (List.range T.ends).map End.tangle ++
      (legsOf (List.range T.vertices.length) ++
        legsOf ((List.range b.vertices.length).map (· + T.vertices.length)))) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [insertClosing, tangle_inj, Ne.symm hne]
  · intro e he
    rw [starts_juxt, stops_juxt, hcut.ends, hcut.vertices, List.mem_append, List.mem_append]
    simp only [insertClosing, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨Or.inl (hcut.starts.mem_iff.2 List.mem_cons_self),
        Or.inr (List.mem_map.2 ⟨_, hj, by rw [Nat.add_comm T.ends]; rfl⟩)⟩
    · exact ⟨Or.inr (List.mem_map.2 ⟨_, hi, by rw [Nat.add_comm T.ends]; rfl⟩),
        Or.inl (hcut.stops.mem_iff.2 List.mem_cons_self)⟩
  · intro e he
    simp only [insertClosing, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;>
      (simp only [List.mem_append, List.mem_map, List.mem_range, tangle_inj, legsOf,
          List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
       rintro (⟨k, hk, e⟩ | ⟨v, -, e | e | e⟩ | ⟨v, -, e | e | e⟩) <;>
          first | omega | exact (leg_ne_tangle _ _ _ e.symm).elim)
  · refine (strandEnds_juxt_cut hcut hT hTc hb hbc).trans ?_
    rw [List.perm_iff_count]
    intro e
    rw [hbe]
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (simp [insertClosing, List.range_succ, List.count_cons, List.count_append, Nat.add_comm]
       omega)
  · simp only [insertClosing, List.map_id, List.length_append]
    rw [show (juxt A b).caps = 0 from by show A.caps + b.caps = 0; rw [hcut.caps, hTc, hbc],
      skelEnds_eq_legsOf, legsOf_range_add]
  · simp [insertClosing, hcut.vertices]
  · intro v l hv
    rw [hcut.vertices] at hv
    refine ⟨rfl, List.mem_append_right _ ?_⟩
    rw [List.mem_append, leg_mem_legsOf, leg_mem_legsOf, List.mem_range, List.mem_map]
    by_cases h : v < T.vertices.length
    · exact Or.inl h
    · exact Or.inr ⟨v - T.vertices.length, List.mem_range.2 (by omega), by omega⟩

/-- The closing step of a disjoint union of two diagrams with one end each. -/
def unionClosing (ne : ℕ) (vs : List Bool) : Closing :=
  ⟨[], id, ne, vs⟩

/-- The closing step of a disjoint union closes. -/
theorem joinsAt_union {T b : Diagram Unit} (hT : T.HasSkeleton) (hTc : T.caps = 0)
    (hb : b.HasSkeleton) (hbc : b.caps = 0) :
    JoinsAt (unionClosing (T.ends + b.ends) (T.vertices ++ b.vertices)) T b := by
  refine joinsAt_of (R := (juxt T b).skeletonEnds) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [unionClosing]
  · simp [unionClosing]
  · simp [unionClosing]
  · simp only [unionClosing, List.nil_append]
    exact (hasSkeleton_juxt_iff_right hT b).2 hb
  · simp [unionClosing, skeletonEnds_eq, juxt, hTc, hbc]
  · simp [unionClosing]
  · intro v l hv
    exact ⟨rfl, mem_skeletonEnds_leg (by simpa [juxt] using hv) l⟩

/-- The closing step of a stick-on onto a diagram with `ne` tangle ends: the end `ne` of the
juxtaposition becomes the leg `lS` of the new vertex `nv`. -/
def stickClosing (ne nv : ℕ) (lS : Leg) (vs : List Bool) : Closing :=
  ⟨[], fun z => if z = End.tangle ne then End.leg nv lS else z, ne, vs⟩

/-- The closing step of a stick-on closes. -/
theorem joinsAt_stick {T A b : Diagram Unit} {sg : Bool} {la lb lS : Leg}
    (hcut : IsCut (End.leg (T.vertices.length + b.vertices.length) la)
      (End.leg (T.vertices.length + b.vertices.length) lb) T A)
    (hT : T.HasSkeleton) (hTc : T.caps = 0) (hb : b.HasSkeleton) (hbc : b.caps = 0)
    (hbe : b.ends = 1) (hlegs : [la, lb, lS].Perm [0, 1, 2]) :
    JoinsAt (stickClosing T.ends (T.vertices.length + b.vertices.length) lS
      (T.vertices ++ b.vertices ++ [sg])) A b := by
  set N := T.vertices.length + b.vertices.length with hN
  set R := (End.leg N la :: End.leg N lb :: End.tangle T.ends ::
      ((List.range T.ends).map End.tangle ++ (legsOf (List.range T.vertices.length) ++
        legsOf ((List.range b.vertices.length).map (· + T.vertices.length)))) : List End) with hR
  have hfix : ∀ e, e ≠ End.tangle T.ends →
      (stickClosing T.ends N lS (T.vertices ++ b.vertices ++ [sg])).ren e = e :=
    fun e he => if_neg he
  refine joinsAt_of (R := R) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [stickClosing]
  · simp [stickClosing]
  · simp [stickClosing]
  · simp only [stickClosing, List.nil_append]
    refine (strandEnds_juxt_cut hcut hT hTc hb hbc).trans ?_
    rw [List.perm_iff_count]
    intro e
    simp [hR, hbe, List.range_succ, List.count_cons, List.count_append]
    omega
  · have e1 : (R.map (stickClosing T.ends N lS (T.vertices ++ b.vertices ++ [sg])).ren) =
        End.leg N la :: End.leg N lb :: End.leg N lS ::
          ((List.range T.ends).map End.tangle ++ (legsOf (List.range T.vertices.length) ++
            legsOf ((List.range b.vertices.length).map (· + T.vertices.length)))) := by
      simp only [hR, List.map_cons]
      rw [hfix _ (leg_ne_tangle _ _ _), hfix _ (leg_ne_tangle _ _ _),
        show (stickClosing T.ends N lS (T.vertices ++ b.vertices ++ [sg])).ren
          (End.tangle T.ends) = End.leg N lS from if_pos rfl]
      congr 3
      refine (List.map_congr_left fun e he => hfix e ?_).trans (List.map_id' _)
      rcases List.mem_append.1 he with he | he
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 he
        exact fun h => (List.mem_range.1 hk).ne (tangle_inj.1 h)
      · rcases List.mem_append.1 he with he | he <;>
          (obtain ⟨v, -, hv⟩ := List.mem_flatMap.1 he
           simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
           rcases hv with rfl | rfl | rfl <;> exact leg_ne_tangle _ _ _)
    rw [e1, show (juxt A b).caps = 0 from by show A.caps + b.caps = 0; rw [hcut.caps, hTc, hbc]]
    simp only [stickClosing, List.length_append, List.length_singleton]
    rw [skelEnds_eq_legsOf, legsOf_range_add, legsOf_range_add]
    have hp := hlegs.map (End.leg N)
    rw [List.perm_iff_count] at hp ⊢
    intro e
    have := hp e
    simp [legsOf, hN, List.range_succ, List.count_cons, List.count_append] at this ⊢
    omega
  · simp [stickClosing, hcut.vertices]
  · intro v l hv
    rw [hcut.vertices] at hv
    refine ⟨hfix _ (leg_ne_tangle _ _ _), ?_⟩
    simp only [hR, List.mem_cons, List.mem_append, leg_mem_legsOf, List.mem_range, List.mem_map]
    by_cases h : v < T.vertices.length
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨v - T.vertices.length, by omega, by omega⟩))))

/-! ### Sliding across the second input -/

/-- The boundary of the second input, in the diagram obtained by closing it next to the cut
first one with the mark `m` removed, for a value `φ` that does not see the way a diagram is
written, gives zero on the two ends of each chord of the second input and on the vertices: the
values of `m` at the tangle ends of the second input add up to zero. -/
theorem boundary {M : Type*} [AddCommGroup M] [Module K M] (φ : Diagram Unit → M)
    (hφ : ∀ X Y, Relisted X Y → φ X = φ Y) {P : Closing} {A b Q : Diagram Unit}
    (hJ : JoinsAt P A b) (hb : b.Valid) (hbc : b.caps = 0) (hbw : Mark.wen ∉ b.marks)
    (hQ : Q.Valid) {m : Mark}
    (hQC : Q.bindMarks (rmF m) = P.finish (juxt A b))
    (hpair : ∀ c < b.chords.length,
      Mark.over (c + A.chords.length) ∈ (juxt A b).marks →
      Mark.under (c + A.chords.length) ∈ (juxt A b).marks →
      c + A.chords.length < Q.chords.length →
      (φ (ArrowRel.reattach Q m (Mark.over (c + A.chords.length)) true) -
          φ (ArrowRel.reattach Q m (Mark.over (c + A.chords.length)) false)) +
        (φ (ArrowRel.reattach Q m (Mark.under (c + A.chords.length)) true) -
          φ (ArrowRel.reattach Q m (Mark.under (c + A.chords.length)) false)) = 0)
    (hvi : ∀ v < Q.vertices.length, ∑ l : Leg,
      ((if Q.isOut (End.leg v l) then 1 else -1 : ℤ) : K) •
        φ (Diagram.insertAt (End.leg v l) m (Q.bindMarks (rmF m))) = 0) :
    (((List.range b.ends).map fun i => End.tangle (i + A.ends)).map
      (atEnd (fun X => φ (P.finish X))
        (b.strands.map fun s => (End.map (· + A.ends) (· + A.vertices.length) (· + A.caps) s.1,
          s.2.1.map (Mark.map (· + A.chords.length)),
          End.map (· + A.ends) (· + A.vertices.length) (· + A.caps) s.2.2)) m (juxt A b))).sum =
      0 := by
  set C := juxt A b with hC
  set L := b.strands.map fun s => (End.map (· + A.ends) (· + A.vertices.length) (· + A.caps) s.1,
    s.2.1.map (Mark.map (· + A.chords.length)),
    End.map (· + A.ends) (· + A.vertices.length) (· + A.caps) s.2.2) with hLdef
  have hCm : C.marks.Perm (Q.marks.filter fun z => z ≠ m) := by
    refine (P.marks_finish_perm C).symm.trans (List.Perm.of_eq ?_)
    rw [← hQC, marks_bindMarks, flatMap_rmF]
  have hCn : ∀ z ∈ b.marks, C.marks.count (Mark.map (· + A.chords.length) z) ≤ 1 := fun z hz => by
    rw [hCm.count_eq]
    refine (List.filter_sublist.count_le _).trans ?_
    by_cases h : Mark.map (· + A.chords.length) z ∈ Q.marks
    · rw [count_marks_of_valid hQ (fun e => ne_of_mem_of_not_mem hz hbw ((Mark.map_eq_wen _ z).1 e)) h]
    · rw [List.count_eq_zero.2 h]
      exact Nat.zero_le 1
  have hmC : m ∉ C.marks := fun h => by simpa using (List.mem_filter.1 (hCm.subset h)).2
  have hLsub : ∀ s ∈ L, s ∈ C.strands := fun s hs => List.mem_append_right _ hs
  have hLnd : (endsOf L).Nodup := by
    rw [hLdef, endsOf_map]
    exact (HasSkeleton.nodup_strandEnds hb.1).map (shift_injective _ _ _)
  have hLE : (endsOf L).Perm
      (legsOf ((List.range b.vertices.length).map (· + A.vertices.length)) ++
        (List.range b.ends).map fun i => End.tangle (i + A.ends)) := by
    rw [hLdef, endsOf_map]
    refine (List.Perm.map _ hb.1).trans (List.Perm.trans (List.Perm.of_eq ?_)
      List.perm_append_comm)
    rw [skeletonEnds_eq, hbc, skelEnds_eq_legsOf, List.map_append, map_legsOf, List.map_map]
    rfl
  have hchords : Q.chords.length = A.chords.length + b.chords.length := by
    have e := congrArg (fun d : Diagram Unit => d.chords.length) hQC
    simp only [Closing.chords_finish] at e
    refine e.trans ?_
    simp [hC, juxt]
  refine sum_boundary hJ.ready.1 hJ.ready.2.1 hmC (fun X => φ (P.finish X))
    ?_ L hLsub (b.loops.map (List.map (Mark.map (· + A.chords.length))))
    (fun w hw => List.mem_append_right _ hw) ?_ hLnd
    ((List.range b.chords.length).map (· + A.chords.length)) ?_ ?_ hLE ?_
  · intro X Y hX hXY
    exact hφ _ _ (P.relisted_finish hXY (hJ.ready.congr (by rw [hX])))
  · intro z hz
    rw [show (L.map fun s => s.2.1).flatten ++
        (b.loops.map (List.map (Mark.map (· + A.chords.length)))).flatten =
        b.marks.map (Mark.map (· + A.chords.length)) by
      simp [hLdef, Diagram.marks, Diagram.words, List.map_flatten, Function.comp_def]] at hz
    obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hz
    exact hCn z' hz'
  · have e : (L.map fun s => s.2.1).flatten ++
        (b.loops.map (List.map (Mark.map (· + A.chords.length)))).flatten =
        b.marks.map (Mark.map (· + A.chords.length)) := by
      simp [hLdef, Diagram.marks, Diagram.words, List.map_flatten, Function.comp_def]
    rw [e]
    have hbm : b.marks.filter (fun z => z ≠ Mark.wen) = b.marks :=
      List.filter_eq_self.2 fun z hz => by simpa using ne_of_mem_of_not_mem hz hbw
    refine ((hbm ▸ hb.2).map _).trans (List.Perm.of_eq ?_)
    rw [List.map_flatMap, List.flatMap_map]
    exact List.flatMap_congr fun c _ => rfl
  · intro c hc
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
    have hlt := List.mem_range.1 hc'
    have hin : ∀ z ∈ b.marks, Mark.map (· + A.chords.length) z ∈ C.marks := fun z hz =>
      (marks_juxt_perm A b).mem_iff.2 (List.mem_append_right _ (List.mem_map_of_mem hz))
    have h1 := hin _ (over_mem_marks hb hlt)
    have h2 := hin _ (under_mem_marks hb hlt)
    have h1' : Mark.over (c' + A.chords.length) ≠ m := fun e => hmC (e ▸ h1)
    have h2' : Mark.under (c' + A.chords.length) ≠ m := fun e => hmC (e ▸ h2)
    rw [P.finish_bindMarks, P.finish_bindMarks, P.finish_bindMarks, P.finish_bindMarks, ← hQC,
      bindMarks_reF_rmF h1', bindMarks_reF_rmF h1', bindMarks_reF_rmF h2', bindMarks_reF_rmF h2']
    exact hpair c' hlt h1 h2 (by omega)
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    have hlt := List.mem_range.1 hu
    have hlegs := fun l => hJ.leg (u + A.vertices.length) l (by omega)
    have hQv : u + A.vertices.length < Q.vertices.length := by
      have e := congrArg (fun d : Diagram Unit => d.vertices.length) hQC
      have := hJ.length_vertices
      rw [show (P.finish C).vertices = P.vertices from rfl] at e
      have e' : (Q.bindMarks (rmF m)).vertices = Q.vertices := rfl
      rw [e'] at e
      omega
    have hsum := Closing.sum_vertex (K := K) φ hJ.ready hQC
      (fun l => End.leg (u + A.vertices.length) l) (fun l => (hlegs l).1)
      (fun l => (hlegs l).2.1) (fun l => (hlegs l).2.2) (hvi _ hQv)
    have key : ∀ l, atEnd (fun X => φ (P.finish X)) L m C
        (End.leg (u + A.vertices.length) l) =
        -((((if C.isOut (End.leg (u + A.vertices.length) l) then 1 else -1 : ℤ) : K)) •
          φ (P.finish (Diagram.insertAt (End.leg (u + A.vertices.length) l) m C))) := by
      intro l
      have hmem : End.leg (u + A.vertices.length) l ∈ endsOf L :=
        hLE.symm.subset (List.mem_append_left _
          (leg_mem_legsOf.2 (List.mem_map.2 ⟨u, hu, rfl⟩)))
      unfold atEnd
      by_cases hs : End.leg (u + A.vertices.length) l ∈ L.map fun s => s.1
      · obtain ⟨s, hsL, hse⟩ := List.mem_map.1 hs
        have hsC : End.leg (u + A.vertices.length) l ∈ C.starts :=
          List.mem_map.2 ⟨s, hLsub s hsL, hse⟩
        have hnt := (hlegs l).2.2 hsC
        have hf : C.isOut (End.leg (u + A.vertices.length) l) = false := by
          rw [Bool.eq_false_iff]
          exact fun h => hnt (isOut_iff.1 h)
        rw [if_pos hs, insertAt_eq_prependAt hnt, hf]
        simp [hC]
      · have hst : End.leg (u + A.vertices.length) l ∈ C.stops := by
          obtain ⟨t, htL, hte⟩ := List.mem_flatMap.1 hmem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hte
          rcases hte with hte | hte
          · exact absurd (List.mem_map.2 ⟨t, htL, hte.symm⟩) hs
          · exact List.mem_map.2 ⟨t, hLsub t htL, hte.symm⟩
        have hns : End.leg (u + A.vertices.length) l ∉ C.starts :=
          fun h => (hlegs l).2.2 h hst
        rw [if_neg hs, insertAt_eq_appendAt hns, isOut_iff.2 hst]
        simp [hC]
    rw [key, key, key, ← neg_add, ← neg_add, ← add_assoc, neg_eq_zero]
    exact (Fin.sum_univ_three _).symm.trans hsum

/-- The boundary of the second input for the classes of chord diagrams. -/
theorem cls_boundary {P : Closing} {A b Q : Diagram Unit} (hJ : JoinsAt P A b)
    (hb : IsChordDiagram b) (hQ : IsChordDiagram Q) {m : Mark} (hm : m ∈ Q.marks)
    (hmb : ∀ z ∈ b.marks, Mark.map (· + A.chords.length) z ≠ m)
    (hQC : Q.bindMarks (rmF m) = P.finish (juxt A b)) :
    (((List.range b.ends).map fun i => End.tangle (i + A.ends)).map
      (atEnd (fun X => cls K (P.finish X))
        (b.strands.map fun s => (End.map (· + A.ends) (· + A.vertices.length) (· + A.caps) s.1,
          s.2.1.map (Mark.map (· + A.chords.length)),
          End.map (· + A.ends) (· + A.vertices.length) (· + A.caps) s.2.2)) m (juxt A b))).sum =
      0 :=
  boundary (cls K) (fun _ _ => cls_relisted) hJ hb.1 hb.2.1 hb.2.2.1 hQ.1 hQC
    (fun _ hc _ _ hlt => cls_fourT_any hQ hm hlt
      (hmb _ (over_mem_marks hb.1 hc)).symm (hmb _ (under_mem_marks hb.1 hc)).symm)
    fun v hv => by
      rw [← evalTerms_viTerms (K := K)]
      exact (respects_cls K).vi Q v m trivial hQ hv hm

/-- A mark of the first input of an insertion slides across the inserted tangle, for a value
that does not see the way a diagram is written and gives zero on the boundary of that tangle. -/
theorem slide_insert {M : Type*} [AddCommGroup M] (φ : Diagram Unit → M)
    (hφ : ∀ X Y, Relisted X Y → φ X = φ Y) {T A b : Diagram Unit} {vs : List Bool} {i j : ℕ}
    (hJ : JoinsAt (insertClosing T.ends vs i j) A b) (hA : A.ends = T.ends)
    (hb : b.HasSkeleton) (hbe : b.ends = 2) (hij : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0)
    (hi : End.tangle i ∈ b.starts) (hj : End.tangle j ∈ b.stops) {m : Mark}
    (h : (((List.range b.ends).map fun i => End.tangle (i + A.ends)).map
      (atEnd (fun X => φ ((insertClosing T.ends vs i j).finish X))
        (b.strands.map fun s => (End.map (· + A.ends) (· + A.vertices.length) (· + A.caps) s.1,
          s.2.1.map (Mark.map (· + A.chords.length)),
          End.map (· + A.ends) (· + A.vertices.length) (· + A.caps) s.2.2)) m (juxt A b))).sum =
      0) :
    φ ((insertClosing T.ends vs i j).finish
        (prependAt (End.tangle (T.ends + j)) m (juxt A b))) =
      φ ((insertClosing T.ends vs i j).finish
        (appendAt (End.tangle (T.ends + i)) m (juxt A b))) := by
  set P := insertClosing T.ends vs i j
  set C := juxt A b
  have hx : φ (P.finish (appendAt (End.tangle (T.ends + i)) m C)) =
      φ (P.finish (prependAt (End.tangle (T.ends + i)) m C)) :=
    hφ _ _ (Closing.relisted_finish_appendAt_prependAt hJ.ready (by simp [P, insertClosing]) m)
  have hy : φ (P.finish (appendAt (End.tangle (T.ends + j)) m C)) =
      φ (P.finish (prependAt (End.tangle (T.ends + j)) m C)) :=
    hφ _ _ (Closing.relisted_finish_appendAt_prependAt hJ.ready (by simp [P, insertClosing]) m)
  set L := b.strands.map fun s => (End.map (· + A.ends) (· + A.vertices.length) (· + A.caps) s.1,
    s.2.1.map (Mark.map (· + A.chords.length)),
    End.map (· + A.ends) (· + A.vertices.length) (· + A.caps) s.2.2) with hLdef
  have hsL : End.tangle (T.ends + i) ∈ L.map fun s => s.1 := by
    obtain ⟨s, hs, hse⟩ := List.mem_map.1 hi
    refine List.mem_map.2 ⟨_, List.mem_map_of_mem hs, ?_⟩
    show End.map _ _ _ s.1 = _
    rw [hse, hA, Nat.add_comm T.ends]
    rfl
  have hsL' : End.tangle (T.ends + j) ∉ L.map fun s => s.1 := by
    intro h'
    obtain ⟨s, hs, hse⟩ := List.mem_map.1 h'
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
    have e : t.1 = End.tangle j := shift_injective A.ends A.vertices.length A.caps (by
      show End.map _ _ _ t.1 = _
      rw [show End.map (· + A.ends) (· + A.vertices.length) (· + A.caps) t.1 = _ from hse, hA,
        Nat.add_comm T.ends]
      rfl)
    exact HasSkeleton.not_mem_stops hb (List.mem_map.2 ⟨t, ht, e⟩) hj
  have vx : atEnd (fun X => φ (P.finish X)) L m C (End.tangle (T.ends + i)) =
      φ (P.finish (prependAt (End.tangle (T.ends + i)) m C)) := if_pos hsL
  have vy : atEnd (fun X => φ (P.finish X)) L m C (End.tangle (T.ends + j)) =
      -φ (P.finish (appendAt (End.tangle (T.ends + j)) m C)) := if_neg hsL'
  rw [hbe] at h
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero, hA, Nat.add_comm _ T.ends] at h
  have hsum : atEnd (fun X => φ (P.finish X)) L m C (End.tangle (T.ends + i)) +
      atEnd (fun X => φ (P.finish X)) L m C (End.tangle (T.ends + j)) = 0 := by
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · rw [add_comm]
      exact h
  rw [vx, vy, hy, ← sub_eq_add_neg, sub_eq_zero] at hsum
  rw [hx]
  exact hsum.symm

/-- A chord end of the first input of an insertion slides across the inserted tangle. -/
theorem cls_slide_insert {T A b Q : Diagram Unit} {vs : List Bool} {i j : ℕ}
    (hJ : JoinsAt (insertClosing T.ends vs i j) A b) (hA : A.ends = T.ends)
    (hb : IsChordDiagram b) (hbe : b.ends = 2) (hij : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0)
    (hi : End.tangle i ∈ b.starts) (hj : End.tangle j ∈ b.stops)
    (hQ : IsChordDiagram Q) {m : Mark} (hm : m ∈ Q.marks)
    (hmb : ∀ z ∈ b.marks, Mark.map (· + A.chords.length) z ≠ m)
    (hQC : Q.bindMarks (rmF m) = (insertClosing T.ends vs i j).finish (juxt A b)) :
    cls K ((insertClosing T.ends vs i j).finish
        (prependAt (End.tangle (T.ends + j)) m (juxt A b))) =
      cls K ((insertClosing T.ends vs i j).finish
        (appendAt (End.tangle (T.ends + i)) m (juxt A b))) :=
  slide_insert (cls K) (fun _ _ => cls_relisted) hJ hA hb.1.1 hbe hij hi hj
    (cls_boundary hJ hb hQ hm hmb hQC)

/-- A mark of the first input of a stick-on slides across the new vertex, for a value that
vanishes on VI at that vertex and gives zero on the boundary of the tangle that is stuck on. -/
theorem slide_stick {M : Type*} [AddCommGroup M] [Module K M] (φ : Diagram Unit → M)
    {T A b Q : Diagram Unit} {vs : List Bool} {la lb lS : Leg}
    (hcut : IsCut (End.leg (T.vertices.length + b.vertices.length) la)
      (End.leg (T.vertices.length + b.vertices.length) lb) T A)
    (hJ : JoinsAt (stickClosing T.ends (T.vertices.length + b.vertices.length) lS vs) A b)
    (hvs : T.vertices.length + b.vertices.length < vs.length)
    (hb : b.HasSkeleton) (hbe : b.ends = 1) (hlegs : [la, lb, lS].Perm [0, 1, 2])
    (hT : T.HasSkeleton) {m : Mark}
    (hQC : Q.bindMarks (rmF m) =
      (stickClosing T.ends (T.vertices.length + b.vertices.length) lS vs).finish (juxt A b))
    (hvi : ∀ v < Q.vertices.length, ∑ l : Leg,
      ((if Q.isOut (End.leg v l) then 1 else -1 : ℤ) : K) •
        φ (Diagram.insertAt (End.leg v l) m (Q.bindMarks (rmF m))) = 0)
    (h : (((List.range b.ends).map fun i => End.tangle (i + A.ends)).map
      (atEnd (fun X => φ ((stickClosing T.ends (T.vertices.length + b.vertices.length) lS
          vs).finish X))
        (b.strands.map fun s => (End.map (· + A.ends) (· + A.vertices.length) (· + A.caps) s.1,
          s.2.1.map (Mark.map (· + A.chords.length)),
          End.map (· + A.ends) (· + A.vertices.length) (· + A.caps) s.2.2)) m (juxt A b))).sum =
      0) :
    φ ((stickClosing T.ends (T.vertices.length + b.vertices.length) lS vs).finish
        (prependAt (End.leg (T.vertices.length + b.vertices.length) lb) m (juxt A b))) =
      φ ((stickClosing T.ends (T.vertices.length + b.vertices.length) lS vs).finish
        (appendAt (End.leg (T.vertices.length + b.vertices.length) la) m (juxt A b))) := by
  set N := T.vertices.length + b.vertices.length with hN
  set P := stickClosing T.ends N lS vs with hP
  set C := juxt A b with hC
  rw [hbe, hcut.ends] at h
  simp only [List.range_one, List.map_cons, List.map_nil, List.sum_singleton, Nat.zero_add] at h
  have hd := hJ.ready
  have hnla : la ≠ lb ∧ la ≠ lS ∧ lb ≠ lS := by
    have := hlegs.nodup_iff.2 (by decide)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at this
    exact ⟨this.1.1, this.1.2, this.2.1⟩
  let e : Leg → End := fun l => if l = lS then End.tangle T.ends else End.leg N l
  have he : ∀ l, P.ren (e l) = End.leg N l := fun l => by
    by_cases hl : l = lS
    · simp [e, hl, hP, stickClosing]
    · simp [e, hl, hP, stickClosing, leg_ne_tangle]
  have hTm : ∀ z ∈ T.starts ++ T.stops, (∃ i < T.ends, z = End.tangle i) ∨
      (∃ v l, v < T.vertices.length ∧ z = End.leg v l) ∨ ∃ c, z = End.cap c := by
    intro z hz
    have h1 : z ∈ T.skeletonEnds := by
      refine hT.subset ?_
      rcases List.mem_append.1 hz with hz | hz
      · exact mem_strandEnds_of_mem_starts hz
      · exact mem_strandEnds_of_mem_stops hz
    rcases z with k | ⟨v, l⟩ | c
    · exact Or.inl ⟨k, tangle_lt_of_mem h1, rfl⟩
    · exact Or.inr (Or.inl ⟨v, l, lt_of_leg_mem_skeletonEnds h1, rfl⟩)
    · exact Or.inr (Or.inr ⟨c, rfl⟩)
  have hmem : ∀ z ∈ C.starts ++ C.stops, P.ren z = End.leg N lS → z = End.tangle T.ends ∨
      z = End.leg N lS := fun z _ hz => by
    by_cases hzt : z = End.tangle T.ends
    · exact Or.inl hzt
    · exact Or.inr ((if_neg hzt : P.ren z = z).symm.trans hz)
  have hnoN : End.leg N lS ∉ C.starts ++ C.stops := by
    intro hh
    have hbN : ∀ L : List End, L ⊆ b.strandEnds →
        End.leg N lS ∉ L.map (End.map (· + A.ends) (· + A.vertices.length) (· + A.caps)) := by
      intro L hL hz
      obtain ⟨z, hz, hze⟩ := List.mem_map.1 hz
      have h1 := hb.subset (hL hz)
      rcases z with k | ⟨v, l⟩ | c
      · exact leg_ne_tangle _ _ _ hze.symm
      · have := lt_of_leg_mem_skeletonEnds h1
        have h2 : v + A.vertices.length = N := (leg_inj.1 hze).1
        rw [hcut.vertices] at h2
        omega
      · exact leg_ne_cap _ _ _ hze.symm
    have hAN : ∀ (z : End) (L : List End), L ⊆ T.starts ++ T.stops → z ≠ End.leg N lS →
        End.leg N lS ∉ z :: L := by
      intro z L hL hz hh
      rcases List.mem_cons.1 hh with hh | hh
      · exact hz hh.symm
      · rcases hTm _ (hL hh) with ⟨i, -, hi⟩ | ⟨v, l, hv, hvl⟩ | ⟨c, hc⟩
        · exact leg_ne_tangle _ _ _ hi
        · have := (leg_inj.1 hvl).1
          omega
        · exact leg_ne_cap _ _ _ hc
    rcases List.mem_append.1 hh with hh | hh
    · rw [hC, starts_juxt, List.mem_append] at hh
      rcases hh with hh | hh
      · exact hAN _ _ (List.subset_append_left _ _)
          (fun e => hnla.2.2 (leg_inj.1 e).2) (hcut.starts.subset hh)
      · exact hbN _ (fun z hz => mem_strandEnds_of_mem_starts hz) hh
    · rw [hC, stops_juxt, List.mem_append] at hh
      rcases hh with hh | hh
      · exact hAN _ _ (List.subset_append_right _ _)
          (fun e => hnla.2.1 (leg_inj.1 e).2) (hcut.stops.subset hh)
      · exact hbN _ (fun z hz => mem_strandEnds_of_mem_stops hz) hh
  have hstay : ∀ l, P.Stays (e l) C := fun l => by
    refine ⟨by simp [hP, stickClosing], fun z hz _ hze => ?_⟩
    rw [he] at hze
    by_cases hl : l = lS
    · subst hl
      simp only [e, if_true]
      exact (hmem z hz hze).resolve_right fun h' => hnoN (h' ▸ hz)
    · simp only [e, if_neg hl]
      by_cases hzt : z = End.tangle T.ends
      · exfalso
        rw [hzt, show P.ren (End.tangle T.ends) = End.leg N lS from if_pos rfl] at hze
        exact hl (leg_inj.1 hze).2.symm
      · exact (if_neg hzt : P.ren z = z).symm.trans hze
  have hcount : ∀ z, C.starts.count z + C.stops.count z ≤ 1 := by
    intro z
    have h1 := count_starts_add_stops hJ.skeleton (P.ren z)
    have h2 : (P.finish C).skeletonEnds.count (P.ren z) ≤ 1 :=
      List.nodup_iff_count_le_one.1 (nodup_skeletonEnds _) _
    have h3 : (P.finish C).starts = C.starts.map P.ren := starts_mapEnds _ _
    have h4 : (P.finish C).stops = C.stops.map P.ren := stops_mapEnds _ _
    rw [show P.finish (juxt A b) = P.finish C from rfl, h3, h4] at h1
    have a1 := List.count_le_count_map (f := P.ren) (l := C.starts) (x := z)
    have a2 := List.count_le_count_map (f := P.ren) (l := C.stops) (x := z)
    omega
  have h1 : ∀ z, z ∈ C.starts → z ∉ C.stops := fun z hs ht => by
    have := hcount z
    have := List.count_pos_iff.2 hs
    have := List.count_pos_iff.2 ht
    omega
  have hNQ : N < Q.vertices.length := by
    have e' := congrArg (fun d : Diagram Unit => d.vertices.length) hQC
    have e'' : (Q.bindMarks (rmF m)).vertices = Q.vertices := rfl
    simp only [e''] at e'
    rw [e']
    exact hvs
  have hsum := Closing.sum_vertex (K := K) φ hd hQC e he hstay (fun l => h1 (e l)) (hvi N hNQ)
  have hys : End.leg N lb ∈ C.starts := by
    rw [hC, starts_juxt]
    exact List.mem_append_left _ (hcut.starts.mem_iff.2 List.mem_cons_self)
  have hxs : End.leg N la ∈ C.stops := by
    rw [hC, stops_juxt]
    exact List.mem_append_left _ (hcut.stops.mem_iff.2 List.mem_cons_self)
  have hyo : C.isOut (End.leg N lb) = false := by
    rw [Bool.eq_false_iff]
    exact fun h => h1 _ hys (isOut_iff.1 h)
  have hxo : C.isOut (End.leg N la) = true := isOut_iff.2 hxs
  have he0 : (((if C.isOut (End.tangle T.ends) then 1 else -1 : ℤ) : K)) •
      φ (P.finish (Diagram.insertAt (End.tangle T.ends) m C)) = 0 := by
    refine Eq.trans ?_ (neg_eq_zero.2 h)
    unfold atEnd
    by_cases hs : End.tangle T.ends ∈ (b.strands.map fun s =>
        (End.map (· + T.ends) (· + A.vertices.length) (· + A.caps) s.1,
          s.2.1.map (Mark.map (· + A.chords.length)),
          End.map (· + T.ends) (· + A.vertices.length) (· + A.caps) s.2.2)).map fun s => s.1
    · rw [if_pos hs]
      obtain ⟨s, hsL, hse⟩ := List.mem_map.1 hs
      have hsC : End.tangle T.ends ∈ C.starts :=
        List.mem_map.2 ⟨s, List.mem_append_right _ (by rw [hcut.ends]; exact hsL), hse⟩
      rw [insertAt_eq_prependAt (h1 _ hsC), show C.isOut (End.tangle T.ends) = false from
        Bool.eq_false_iff.2 fun h' => h1 _ hsC (isOut_iff.1 h')]
      simp [hC]
    · rw [if_neg hs]
      have hb0 : End.tangle 0 ∈ b.strandEnds :=
        hb.symm.subset (mem_skeletonEnds_tangle (by omega))
      have hst : End.tangle T.ends ∈ C.stops := by
        obtain ⟨t, htL, hte⟩ := ArrowFlow.mem_strandEnds.1 hb0
        rcases hte with hte | hte
        · refine absurd (List.mem_map.2 ⟨_, List.mem_map_of_mem htL, ?_⟩) hs
          show End.map _ _ _ t.1 = _
          rw [hte]
          show End.tangle (0 + T.ends) = _
          rw [Nat.zero_add]
        · refine List.mem_map.2 ⟨_, List.mem_append_right _ (List.mem_map_of_mem htL), ?_⟩
          show End.map _ _ _ t.2.2 = _
          rw [hte]
          show End.tangle (0 + A.ends) = _
          rw [Nat.zero_add, hcut.ends]
      rw [insertAt_eq_appendAt fun h' => h1 _ h' hst, isOut_iff.2 hst]
      simp [hC]
  have hsum' : (((if C.isOut (e la) then 1 else -1 : ℤ) : K)) •
      φ (P.finish (Diagram.insertAt (e la) m C)) +
    ((((if C.isOut (e lb) then 1 else -1 : ℤ) : K)) •
      φ (P.finish (Diagram.insertAt (e lb) m C)) +
    (((if C.isOut (e lS) then 1 else -1 : ℤ) : K)) •
      φ (P.finish (Diagram.insertAt (e lS) m C))) = 0 := by
    rw [Fin.sum_univ_three] at hsum
    have hp := (hlegs.map fun l => (((if C.isOut (e l) then 1 else -1 : ℤ) : K)) •
      φ (P.finish (Diagram.insertAt (e l) m C))).sum_eq
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hp
    rw [hp, ← add_assoc]
    exact hsum
  have ea : e la = End.leg N la := if_neg hnla.2.1
  have eb : e lb = End.leg N lb := if_neg hnla.2.2
  have eS : e lS = End.tangle T.ends := if_pos rfl
  rw [ea, eb, eS, hxo, hyo, he0, insertAt_eq_appendAt fun h' => h1 _ h' hxs,
    insertAt_eq_prependAt (h1 _ hys)] at hsum'
  simp only [if_true, Bool.false_eq_true, if_false, Int.cast_one, one_smul, Int.cast_neg,
    neg_smul, add_zero] at hsum'
  exact (add_neg_eq_zero.1 hsum').symm

/-- A chord end of the first input of a stick-on slides across the new vertex. -/
theorem cls_slide_stick {T A b Q : Diagram Unit} {vs : List Bool} {la lb lS : Leg}
    (hcut : IsCut (End.leg (T.vertices.length + b.vertices.length) la)
      (End.leg (T.vertices.length + b.vertices.length) lb) T A)
    (hJ : JoinsAt (stickClosing T.ends (T.vertices.length + b.vertices.length) lS vs) A b)
    (hvs : T.vertices.length + b.vertices.length < vs.length)
    (hb : IsChordDiagram b) (hbe : b.ends = 1) (hlegs : [la, lb, lS].Perm [0, 1, 2])
    (hT : T.HasSkeleton) (hQ : IsChordDiagram Q) {m : Mark} (hm : m ∈ Q.marks)
    (hmb : ∀ z ∈ b.marks, Mark.map (· + A.chords.length) z ≠ m)
    (hQC : Q.bindMarks (rmF m) =
      (stickClosing T.ends (T.vertices.length + b.vertices.length) lS vs).finish (juxt A b)) :
    cls K ((stickClosing T.ends (T.vertices.length + b.vertices.length) lS vs).finish
        (prependAt (End.leg (T.vertices.length + b.vertices.length) lb) m (juxt A b))) =
      cls K ((stickClosing T.ends (T.vertices.length + b.vertices.length) lS vs).finish
        (appendAt (End.leg (T.vertices.length + b.vertices.length) la) m (juxt A b))) :=
  slide_stick (cls K) hcut hJ hvs hb.1.1 hbe hlegs hT hQC
    (fun v hv => by
      rw [← evalTerms_viTerms (K := K)]
      exact (respects_cls K).vi Q v m trivial hQ hv hm)
    (cls_boundary hJ hb hQ hm hmb hQC)

end WFoamB.ChordRel
