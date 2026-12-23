import Canon.Lemmas.WFoam.ChordRel.Glue

/-!
# The operations with two inputs and the relations of chord diagrams

The insertion, the disjoint union and the stick-on of chord diagrams send relations in each
argument to relations (`WFoamB.ChordRel.respects_chordBinary_left`,
`WFoamB.ChordRel.respects_chordBinary_right`), and their values are chord diagrams
(`WFoamB.ChordRel.isChordDiagram_glue`).
-/

namespace WFoamB.ChordRel

open Diagram SKTG ArrowFlow ArrowOp ChordSpace

variable {K : Type*} [Field K]

/-! ### Shapes -/

/-- The starts of the edges depend on the shape only. -/
theorem SameShape.starts {d d' : Diagram Unit} (h : SameShape d d') :
    d'.starts.Perm d.starts := by
  simpa [Diagram.starts, List.map_map, Function.comp_def] using
    h.2.2.1.map fun p : End × End => p.1

/-- The stops of the edges depend on the shape only. -/
theorem SameShape.stops {d d' : Diagram Unit} (h : SameShape d d') :
    d'.stops.Perm d.stops := by
  simpa [Diagram.stops, List.map_map, Function.comp_def] using
    h.2.2.1.map fun p : End × End => p.2

/-- The directions of the ends depend on the shape only. -/
theorem SameShape.isOut {d d' : Diagram Unit} (h : SameShape d d') (e : End) :
    d'.isOut e = d.isOut e := by
  rw [Bool.eq_iff_iff, isOut_iff, isOut_iff, h.stops.mem_iff]

/-- Whether an edge has a given end depends on the shape only. -/
theorem SameShape.isSome_strandAt {d d' : Diagram Unit} (h : SameShape d d') (ε : End) :
    (d'.strandAt ε).isSome = (d.strandAt ε).isSome := by
  have key : ∀ x : Diagram Unit, (x.strandAt ε).isSome ↔ ε ∈ x.starts ∨ ε ∈ x.stops := fun x => by
    unfold Diagram.strandAt Diagram.starts Diagram.stops
    rw [List.find?_isSome]
    simp only [decide_eq_true_eq, List.mem_map]
    constructor
    · rintro ⟨s, hs, h | h⟩
      · exact Or.inl ⟨s, hs, h⟩
      · exact Or.inr ⟨s, hs, h⟩
    · rintro (⟨s, hs, h⟩ | ⟨s, hs, h⟩)
      · exact ⟨s, hs, Or.inl h⟩
      · exact ⟨s, hs, Or.inr h⟩
  rw [Bool.eq_iff_iff, key, key, h.starts.mem_iff, h.stops.mem_iff]

/-- Whether a tangle can be inserted depends on the shape only. -/
theorem SameShape.insertable {b b' : Diagram Unit} (h : SameShape b b') :
    Insertable b' ↔ Insertable b := by
  unfold Insertable
  rw [h.1, h.isOut, h.isOut]

/-- Whether two diagrams fit an operation depends on their shapes only. -/
theorem fits_congr (j : Op₂) {T T' b b' : Diagram Unit} (h : SameShape T T')
    (h' : SameShape b b') : Fits j T' b' ↔ Fits j T b := by
  rcases j with (ε | k) | _ | ⟨ε | k, sg⟩
  · exact and_congr (by rw [h.isSome_strandAt]) h'.insertable
  · exact and_congr (by rw [h.2.2.2]) h'.insertable
  · exact and_congr (by rw [h.1]) (by rw [h'.1])
  · exact and_congr (by rw [h.isSome_strandAt]) (by rw [h'.1])
  · exact and_congr (by rw [h.2.2.2]) (by rw [h'.1])

/-! ### Sites -/

/-- A site at which a diagram with `ne` tangle ends and `nv` vertices is cut, at `x` and `y`,
and closed next to `b` by `P`: every cut closes, chord ends slide, and the names `x` and `y`
are new. -/
structure Site (K : Type*) [Field K] (P : Closing) (x y : End) (ne : ℕ) (vs : List Bool)
    (b : Diagram Unit) : Prop where
  /-- The result has one or two tangle ends. -/
  ends : ne = 1 ∨ ne = 2 → P.ends = 1 ∨ P.ends = 2
  /-- Every cut closes. -/
  joins : ∀ T A, T.HasSkeleton → T.caps = 0 → T.ends = ne → T.vertices = vs →
    IsCut x y T A → JoinsAt P A b
  /-- Chord ends slide. -/
  slide : ∀ T A Q m, T.HasSkeleton → T.caps = 0 → T.ends = ne → T.vertices = vs →
    IsCut x y T A → IsChordDiagram Q → m ∈ Q.marks →
    (∀ z ∈ b.marks, Mark.map (· + A.chords.length) z ≠ m) →
    Q.bindMarks (rmF m) = P.finish (juxt A b) →
      cls K (P.finish (prependAt y m (juxt A b))) = cls K (P.finish (appendAt x m (juxt A b)))
  /-- The new names are no ends of the first diagram. -/
  fresh : ∀ T : Diagram Unit, T.HasSkeleton → T.caps = 0 → T.ends = ne → T.vertices = vs →
    x ∉ T.strandEnds ∧ y ∉ T.strandEnds
  /-- The new names are no legs of the two diagrams. -/
  not_leg : ∀ v l, v < vs.length + b.vertices.length → x ≠ End.leg v l ∧ y ≠ End.leg v l
  /-- No edge of the second diagram starts at `y`. -/
  not_start : y ∉ b.starts.map (End.map (· + ne) (· + vs.length) (· + 0))
  /-- No edge of the second diagram stops at `x`. -/
  not_stop : x ∉ b.stops.map (End.map (· + ne) (· + vs.length) (· + 0))

/-- The end at which an edge of an insertable tangle starts, and the one at which one stops. -/
theorem insertable_ends {b : Diagram Unit} (hb : b.HasSkeleton) (h : Insertable b) :
    End.tangle (if b.isOut (End.tangle 0) then 1 else 0) ∈ b.starts ∧
      End.tangle (1 - if b.isOut (End.tangle 0) then 1 else 0) ∈ b.stops := by
  have hmem : ∀ k < 2, b.isOut (End.tangle k) = false → End.tangle k ∈ b.starts := fun k hk ho => by
    have hs : End.tangle k ∈ b.strandEnds :=
      hb.symm.subset (mem_skeletonEnds_tangle (by rw [h.1]; exact hk))
    rcases List.mem_append.1 ((show b.strandEnds.Perm (b.starts ++ b.stops) from by
      rw [List.perm_iff_count]
      intro e
      rw [count_strandEnds, List.count_append]).subset hs) with h' | h'
    · exact h'
    · rw [isOut_iff.2 h'] at ho
      exact absurd ho (by simp)
  obtain ⟨-, h2⟩ := h
  cases h0 : b.isOut (End.tangle 0) with
  | false =>
    rw [h0] at h2
    refine ⟨hmem 0 (by omega) h0, ?_⟩
    cases h1 : b.isOut (End.tangle 1) with
    | false => exact absurd h1.symm h2
    | true => exact isOut_iff.1 h1
  | true =>
    rw [h0] at h2
    cases h1 : b.isOut (End.tangle 1) with
    | false => exact ⟨hmem 1 (by omega) h1, isOut_iff.1 h0⟩
    | true => exact absurd h1.symm h2

/-- The site of an insertion. -/
theorem site_insert {b : Diagram Unit} (hb : IsChordDiagram b) (h : Insertable b) (ne : ℕ)
    (vs : List Bool) {i : ℕ} (hi : i = if b.isOut (End.tangle 0) then 1 else 0) :
    Site K (insertClosing ne (vs ++ b.vertices) i (1 - i)) (End.tangle (ne + i))
      (End.tangle (ne + (1 - i))) ne vs b := by
  obtain ⟨h1, h2⟩ := insertable_ends hb.1.1 h
  rw [← hi] at h1 h2
  have hij : i = 0 ∧ 1 - i = 1 ∨ i = 1 ∧ 1 - i = 0 := by
    rw [hi]
    split_ifs <;> simp
  refine ⟨id, ?_, ?_, ?_, fun v l _ => ⟨(leg_ne_tangle _ _ _).symm, (leg_ne_tangle _ _ _).symm⟩,
    ?_, ?_⟩
  · rintro T A hT hTc rfl rfl hcut
    exact joinsAt_insert hcut hT hTc hb.1.1 hb.2.1 h.1 hij h1 h2
  · rintro T A Q m hT hTc rfl rfl hcut hQ hm hmb hQC
    exact cls_slide_insert (joinsAt_insert hcut hT hTc hb.1.1 hb.2.1 h.1 hij h1 h2) hcut.ends hb
      h.1 hij h1 h2 hQ hm hmb hQC
  · rintro T hT hTc rfl rfl
    constructor <;> intro hx <;>
      · have := tangle_lt_of_mem (hT.subset hx)
        omega
  · intro hy
    obtain ⟨z, hz, hze⟩ := List.mem_map.1 hy
    rcases z with k | ⟨u, l⟩ | c
    · have e : k + ne = ne + (1 - i) := tangle_inj.1 hze
      have : k = 1 - i := by omega
      subst this
      exact HasSkeleton.not_mem_stops hb.1.1 hz h2
    · exact leg_ne_tangle _ _ _ hze
    · exact Sum.inr_ne_inl hze
  · intro hx
    obtain ⟨z, hz, hze⟩ := List.mem_map.1 hx
    rcases z with k | ⟨u, l⟩ | c
    · have e : k + ne = ne + i := tangle_inj.1 hze
      have : k = i := by omega
      subst this
      exact HasSkeleton.not_mem_stops hb.1.1 h1 hz
    · exact leg_ne_tangle _ _ _ hze
    · exact Sum.inr_ne_inl hze

/-- The site of a stick-on. -/
theorem site_stick {b : Diagram Unit} (hb : IsChordDiagram b) (hbe : b.ends = 1) (ne : ℕ)
    (vs : List Bool) (sg : Bool) {la lb lS : Leg} (hl : [la, lb, lS].Perm [0, 1, 2]) :
    Site K (stickClosing ne (vs.length + b.vertices.length) lS (vs ++ b.vertices ++ [sg]))
      (End.leg (vs.length + b.vertices.length) la) (End.leg (vs.length + b.vertices.length) lb)
      ne vs b := by
  refine ⟨id, ?_, ?_, ?_, fun v l hv => ⟨fun h => by have := (leg_inj.1 h).1; omega,
    fun h => by have := (leg_inj.1 h).1; omega⟩, ?_, ?_⟩
  · rintro T A hT hTc rfl rfl hcut
    exact joinsAt_stick hcut hT hTc hb.1.1 hb.2.1 hbe hl
  · rintro T A Q m hT hTc rfl rfl hcut hQ hm hmb hQC
    exact cls_slide_stick hcut (joinsAt_stick hcut hT hTc hb.1.1 hb.2.1 hbe hl) (by simp) hb hbe
      hl hT hQ hm hmb hQC
  · rintro T hT hTc rfl rfl
    constructor <;> intro hx <;>
      · have := lt_of_leg_mem_skeletonEnds (hT.subset hx)
        omega
  all_goals
    intro hy
    obtain ⟨z, hz, hze⟩ := List.mem_map.1 hy
    rcases z with k | ⟨u, l⟩ | c
    · exact leg_ne_tangle _ _ _ hze.symm
    · have hu := lt_of_leg_mem_skeletonEnds (hb.1.1.subset (by
        first | exact mem_strandEnds_of_mem_starts hz | exact mem_strandEnds_of_mem_stops hz))
      have e : u + vs.length = vs.length + b.vertices.length := (leg_inj.1 hze).1
      omega
    · exact leg_ne_cap _ _ _ hze.symm

/-! ### Relations in the first argument -/

variable {P : Closing} {x y : End} {b d₀ : Diagram Unit}

/-- What the cut of a diagram gives to the closing theorem. -/
theorem respectsOn_cut (hd₀ : IsChordDiagram d₀) (hb : IsChordDiagram b)
    (hS : Site K P x y d₀.ends d₀.vertices b) (cut : Diagram Unit → Diagram Unit)
    (hcut : ∀ T, SameShape d₀ T → IsCut x y T (cut T))
    (hbind : ∀ T f, cut (T.bindMarks f) = (cut T).bindMarks f)
    (hins : ∀ T, SameShape d₀ T → T.HasSkeleton → ∀ e, e ≠ x → e ≠ y → ∀ m,
      cut (Diagram.insertAt e m T) = Diagram.insertAt e m (cut T) ∨
        (cut (Diagram.insertAt e m T) = prependAt y m (cut T) ∧
          Diagram.insertAt e m (cut T) = appendAt x m (cut T)))
    (hrel : ∀ T T', SameShape d₀ T → IsChordDiagram T → IsChordDiagram T' → Relisted T T' →
      cls K (P.finish (juxt (cut T) b)) = cls K (P.finish (juxt (cut T') b))) :
    RespectsOn K (SameShape d₀) fun d => cls K (P.finish (juxt (cut d) b)) := by
  have hcaps : ∀ T, SameShape d₀ T → T.HasSkeleton → (cut T).vertices.length = d₀.vertices.length :=
    fun T hT _ => by rw [(hcut T hT).vertices, hT.2.1]
  refine respectsOn_closeLeft hb (hS.ends hd₀.2.2.2) (fun d d' h h' => h.trans h')
    (fun T hT hs hc => hS.joins T _ hs hc hT.1 hT.2.1 (hcut T hT))
    (fun T hT _ => (hcut T hT).marks)
    (fun T hT _ => ⟨(hcut T hT).chords, (hcut T hT).caps, (hcut T hT).vertices⟩)
    (fun T hT _ v l hv => (hcut T hT).isOut_leg (hS.not_leg v l (by
      rw [← hT.2.1]; omega)).1)
    (fun T _ _ f => hbind T f) hrel ?_
  intro T hT hTd m hm v l hv
  set T₀ := T.bindMarks (rmF m) with hT₀def
  have hT₀ : SameShape d₀ T₀ := hT.trans (sameShape_bindMarks _ T)
  have hs₀ : T₀.HasSkeleton := by
    show T₀.strandEnds.Perm _
    rw [hT₀def, strandEnds_bindMarks]
    exact hTd.1.1
  have hc₀ : T₀.caps = 0 := hTd.2.1
  have hA := hcut T₀ hT₀
  have hv' : v < d₀.vertices.length := by rw [← hT.2.1]; exact hv
  obtain ⟨hlx, hly⟩ := hS.not_leg v l (by omega)
  have hvA : v < (cut T₀).vertices.length := by rw [hA.vertices]; exact hv
  rcases hins T₀ hT₀ hs₀ _ hlx.symm hly.symm m with e | ⟨e1, e2⟩
  · rw [e, juxt_insertAt_leg hvA]
  · have hJ := hS.joins T (cut T) hTd.1.1 hTd.2.1 hT.1 hT.2.1 (hcut T hT)
    have hQ := hJ.isChordDiagram hTd (hcut T hT).marks (hcut T hT).chords (hcut T hT).caps hb
      (hS.ends hd₀.2.2.2)
    have hmQ : m ∈ (P.finish (juxt (cut T) b)).marks :=
      (P.marks_finish_perm _).symm.subset ((marks_juxt_perm _ _).symm.subset
        (List.mem_append_left _ ((hcut T hT).marks.symm.subset hm)))
    have hlen : (cut T₀).chords.length = T.chords.length := by rw [hA.chords]; rfl
    have hmb : ∀ z ∈ b.marks, Mark.map (· + (cut T₀).chords.length) z ≠ m := by
      intro z hz e
      rw [← e] at hm
      rcases mark_cases z with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
      · have := hTd.1.chord_lt hm (c := c + (cut T₀).chords.length) rfl
        omega
      · have := hTd.1.chord_lt hm (c := c + (cut T₀).chords.length) rfl
        omega
      · exact absurd rfl (hb.ne_wen hz)
    have hQC : (P.finish (juxt (cut T) b)).bindMarks (rmF m) = P.finish (juxt (cut T₀) b) := by
      rw [← Closing.finish_bindMarks, hT₀def, hbind]
      refine congrArg P.finish ?_
      refine (juxt_bindMarks (cut T) b (rmF m) (rmF m) (fun z => [z]) (fun _ _ => rfl)
        fun z hz => ?_).symm.trans (congrArg (juxt _) ?_)
      · refine rmF_of_ne ?_
        have := hmb z hz
        rw [hA.chords] at this
        rw [(hcut T hT).chords]
        exact this
      · rw [bindMarks_eq_reword, reword_congr (ψ := id) fun w _ => List.flatMap_singleton' w]
        simp [reword]
    have hsl := hS.slide T₀ (cut T₀) _ m hs₀ hc₀ hT₀.1 hT₀.2.1 hA hQ hmQ hmb hQC
    have hy' : y ∉ b.starts.map (End.map (· + (cut T₀).ends) (· + (cut T₀).vertices.length)
        (· + (cut T₀).caps)) := by
      rw [hA.ends, hA.vertices, hA.caps, hT₀.1, hT₀.2.1, hc₀]
      exact hS.not_start
    have hx' : x ∉ b.stops.map (End.map (· + (cut T₀).ends) (· + (cut T₀).vertices.length)
        (· + (cut T₀).caps)) := by
      rw [hA.ends, hA.vertices, hA.caps, hT₀.1, hT₀.2.1, hc₀]
      exact hS.not_stop
    rw [e1, juxt_prependAt hy', ← juxt_insertAt_leg hvA, e2, juxt_appendAt hx']
    exact hsl

/-- An operation at an edge sends relations in the first argument to relations. -/
theorem respectsOn_edge (hd₀ : IsChordDiagram d₀) (hb : IsChordDiagram b)
    (hS : Site K P x y d₀.ends d₀.vertices b) {ε : End} (hε : (d₀.strandAt ε).isSome) :
    RespectsOn K (SameShape d₀) fun d => cls K (P.finish (juxt (cutEdge x y ε d) b)) := by
  have hsome : ∀ T, SameShape d₀ T → (T.strandAt ε).isSome := fun T hT => by
    rw [hT.isSome_strandAt]; exact hε
  refine respectsOn_cut hd₀ hb hS _ (fun T hT => isCut_cutEdge (hsome T hT) x y)
    (fun T f => cutEdge_bindMarks x y ε T f) ?_ ?_
  · intro T hT hs e hex hey m
    obtain ⟨h1, h2⟩ : x ∉ T.strandEnds ∧ y ∉ T.strandEnds := by
      have hc : T.caps = 0 := by
        have e' := hs.length_eq
        have e'' := hd₀.1.1.length_eq
        have e3 : T.strandEnds.length = d₀.strandEnds.length := hT.strandEnds_perm.length_eq
        rw [skeletonEnds_eq, hT.1, hT.2.1] at e'
        rw [skeletonEnds_eq, hd₀.2.1] at e''
        simp [skelEnds] at e' e''
        omega
      exact hS.fresh T hs hc hT.1 hT.2.1
    exact cutEdge_insertAt hs (fun h => h2 (mem_strandEnds_of_mem_starts h))
      (fun h => h1 (mem_strandEnds_of_mem_stops h)) hex hey m
  · intro T T' hT hd hd' hr
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (hsome T hT)
    have hnd := HasSkeleton.nodup_strandEnds hd.1.1
    have hs' : T'.strandAt ε = some s := by
      rw [← hs]
      exact (find?_eq_of_perm hr.2.2.2.2.1.symm fun a ha c hc pa pc =>
        eq_of_common_end hnd ha hc (of_decide_eq_true pa) (of_decide_eq_true pc)).symm
    have hJ := hS.joins T _ hd.1.1 hd.2.1 hT.1 hT.2.1 (isCut_cutEdge (hsome T hT) x y)
    refine cls_relisted (P.relisted_finish (relisted_juxt ?_ (relisted_refl b)) hJ.ready)
    unfold cutEdge
    rw [hs, hs']
    exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, ((hr.2.2.2.2.1.erase s).cons _).cons _,
      hr.2.2.2.2.2⟩

/-- An operation at a closed component sends relations in the first argument to relations. -/
theorem respectsOn_loop (hd₀ : IsChordDiagram d₀) (hb : IsChordDiagram b)
    (hS : Site K P x y d₀.ends d₀.vertices b) {k : ℕ} (hk : k < d₀.loops.length) :
    RespectsOn K (SameShape d₀) fun d => cls K (P.finish (juxt (cutLoop x y k d) b)) := by
  have hlt : ∀ T, SameShape d₀ T → k < T.loops.length := fun T hT => by rw [hT.2.2.2]; exact hk
  refine respectsOn_cut hd₀ hb hS _ (fun T hT => isCut_cutLoop (hlt T hT) x y)
    (fun T f => cutLoop_bindMarks x y k T f)
    (fun T _ _ e hex hey m => Or.inl (cutLoop_insertAt hex hey k T m)) ?_
  let G : Diagram Unit → Classes K := fun d => cls K (P.finish (juxt (cutLoop x y k d) b))
  have step : ∀ T, SameShape d₀ T → IsChordDiagram T → ∀ z t, T.loops[k]? = some (z :: t) →
      G T = G (T.setLoops (T.loops.set k (t ++ [z]))) := by
    intro T hT hd z t hz
    obtain ⟨hkl, hkw⟩ := List.getElem?_eq_some_iff.1 hz
    set T₀ := T.bindMarks (rmF z) with hT₀def
    have hT₀ : SameShape d₀ T₀ := hT.trans (sameShape_bindMarks _ T)
    have hs₀ : T₀.HasSkeleton := by
      show T₀.strandEnds.Perm _
      rw [hT₀def, strandEnds_bindMarks]
      exact hd.1.1
    have hA₀ := isCut_cutLoop (hlt T₀ hT₀) x y
    have hcut := isCut_cutLoop (hlt T hT) x y
    have hJ := hS.joins T _ hd.1.1 hd.2.1 hT.1 hT.2.1 hcut
    have hQ := hJ.isChordDiagram hd hcut.marks hcut.chords hcut.caps hb (hS.ends hd₀.2.2.2)
    have hzm : z ∈ T.marks :=
      Diagram.mem_marks.2 (Or.inr ⟨z :: t, List.mem_of_getElem? hz, List.mem_cons_self⟩)
    have hmb : ∀ u ∈ b.marks, Mark.map (· + (cutLoop x y k T₀).chords.length) u ≠ z := by
      intro u hu e
      rw [← e] at hzm
      rcases mark_cases u with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
      · have := hd.1.chord_lt hzm (c := c + (cutLoop x y k T₀).chords.length) rfl
        rw [hA₀.chords] at this
        simp [hT₀def, Diagram.bindMarks] at this
      · have := hd.1.chord_lt hzm (c := c + (cutLoop x y k T₀).chords.length) rfl
        rw [hA₀.chords] at this
        simp [hT₀def, Diagram.bindMarks] at this
      · exact absurd rfl (hb.ne_wen hu)
    have hQC : (P.finish (juxt (cutLoop x y k T) b)).bindMarks (rmF z) =
        P.finish (juxt (cutLoop x y k T₀) b) := by
      rw [← Closing.finish_bindMarks, hT₀def, cutLoop_bindMarks]
      refine congrArg P.finish ?_
      refine (juxt_bindMarks (cutLoop x y k T) b (rmF z) (rmF z) (fun u => [u]) (fun _ _ => rfl)
        fun u hu => ?_).symm.trans (congrArg (juxt _) ?_)
      · refine rmF_of_ne ?_
        have := hmb u hu
        rw [hA₀.chords] at this
        rw [hcut.chords]
        exact this
      · rw [bindMarks_eq_reword, reword_congr (ψ := id) fun w _ => List.flatMap_singleton' w]
        simp [reword]
    have hsl := hS.slide T₀ _ _ z hs₀ hd.2.1 hT₀.1 hT₀.2.1 hA₀ hQ
      ((P.marks_finish_perm _).symm.subset ((marks_juxt_perm _ _).symm.subset
        (List.mem_append_left _ (hcut.marks.symm.subset hzm)))) hmb hQC
    obtain ⟨hns, hnl⟩ := not_mem_of_mem_loop hd hz List.mem_cons_self
    have hstr : T.strands.map (fun s : Strand => (s.1, s.2.1.flatMap (rmF z), s.2.2)) =
        T.strands := (List.map_congr_left fun s hs => by
      rw [flatMap_rmF, List.filter_eq_self.2 fun u hu => by
        simpa using fun e : u = z => hns s hs (by rw [← e]; exact hu)]).trans (List.map_id' _)
    have hnd : (z :: t).Nodup :=
      List.nodup_iff_count_le_one.2 fun u => by
        by_cases hu : u ∈ z :: t
        · exact hd.1.count_le_one (List.mem_append_right _ (List.mem_of_getElem? hz))
            (hd.ne_wen (Diagram.mem_marks.2 (Or.inr ⟨_, List.mem_of_getElem? hz, hu⟩)))
        · rw [List.count_eq_zero.2 hu]
          exact Nat.zero_le _
    have hw : (T.loops.map fun u => u.flatMap (rmF z)).getD k [] = t := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, hz]
      simp only [Option.map_some, Option.getD_some, List.flatMap_cons, rmF_self, List.nil_append]
      rw [flatMap_rmF, List.filter_eq_self.2 fun u hu => by
        simpa using fun e : u = z => (List.nodup_cons.1 hnd).1 (by rw [← e]; exact hu)]
    have hrest : (T.loops.map fun u => u.flatMap (rmF z)).eraseIdx k = T.loops.eraseIdx k := by
      rw [List.eraseIdx_map]
      refine (List.map_congr_left fun u hu => ?_).trans (List.map_id' _)
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hu
      rw [List.getElem?_eraseIdx] at hi
      rw [flatMap_rmF, List.filter_eq_self.2 fun v hv => by
        simp only [decide_eq_true_eq]
        intro e
        subst e
        split_ifs at hi with h
        · exact hnl i u (by omega) hi hv
        · exact hnl (i + 1) u (by omega) hi hv]
    have hyA : prependAt y z (cutLoop x y k T₀) = cutLoop x y k T := by
      simp only [prependAt, cutLoop, hT₀def, Diagram.bindMarks, setStrands, setLoops, strands_mk,
        loops_mk, ends_mk, vertices_mk, caps_mk, chords_mk, hstr, hw, hrest, List.map_cons,
        if_true]
      rw [List.getD_eq_getElem _ _ hkl, hkw]
      refine congrArg (fun L => mk T.ends T.vertices T.caps ((y, z :: t, x) :: L)
        (T.loops.eraseIdx k) T.chords) ((List.map_congr_left fun s hs => ?_).trans (List.map_id' _))
      rw [if_neg fun e : s.1 = y => (hS.fresh T hd.1.1 hd.2.1 hT.1 hT.2.1).2
        (by rw [← e]; exact mem_strandEnds_of_mem_starts (List.mem_map.2 ⟨s, hs, rfl⟩))]
    have hxA : appendAt x z (cutLoop x y k T₀) =
        cutLoop x y k (T.setLoops (T.loops.set k (t ++ [z]))) := by
      simp only [appendAt, cutLoop, hT₀def, Diagram.bindMarks, setStrands, setLoops, strands_mk,
        loops_mk, ends_mk, vertices_mk, caps_mk, chords_mk, hstr, hw, hrest, List.map_cons,
        if_true]
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hkl, Option.getD_some,
        List.eraseIdx_set_eq]
      refine congrArg (fun L => mk T.ends T.vertices T.caps ((y, t ++ [z], x) :: L)
        (T.loops.eraseIdx k) T.chords) ((List.map_congr_left fun s hs => ?_).trans (List.map_id' _))
      rw [if_neg fun e : s.2.2 = x => (hS.fresh T hd.1.1 hd.2.1 hT.1 hT.2.1).1
        (by rw [← e]; exact mem_strandEnds_of_mem_stops (List.mem_map.2 ⟨s, hs, rfl⟩))]
    have hy' : y ∉ b.starts.map (End.map (· + (cutLoop x y k T₀).ends)
        (· + (cutLoop x y k T₀).vertices.length) (· + (cutLoop x y k T₀).caps)) := by
      rw [hA₀.ends, hA₀.vertices, hA₀.caps, hT₀.1, hT₀.2.1, show T₀.caps = 0 from hd.2.1]
      exact hS.not_start
    have hx' : x ∉ b.stops.map (End.map (· + (cutLoop x y k T₀).ends)
        (· + (cutLoop x y k T₀).vertices.length) (· + (cutLoop x y k T₀).caps)) := by
      rw [hA₀.ends, hA₀.vertices, hA₀.caps, hT₀.1, hT₀.2.1, show T₀.caps = 0 from hd.2.1]
      exact hS.not_stop
    show cls K _ = cls K _
    rw [← hyA, ← hxA, juxt_prependAt hy', juxt_appendAt hx']
    exact hsl
  have rot : ∀ n T, SameShape d₀ T → IsChordDiagram T → ∀ w, T.loops[k]? = some w →
      G T = G (T.setLoops (T.loops.set k (w.rotate n))) := by
    intro n
    induction n with
    | zero =>
      intro T _ _ w hw
      obtain ⟨hkl, hkw⟩ := List.getElem?_eq_some_iff.1 hw
      rw [List.rotate_zero, ← hkw, List.set_getElem_self]
      rfl
    | succ n ih =>
      intro T hT hd w hw
      obtain ⟨hkl, hkw⟩ := List.getElem?_eq_some_iff.1 hw
      cases w with
      | nil =>
        rw [List.rotate_nil, ← hkw, List.set_getElem_self]
        rfl
      | cons z t =>
        set T₁ := T.setLoops (T.loops.set k (t ++ [z])) with hT₁
        have hR : Relisted T T₁ := by
          refine (relisted_iff _ _).2 ⟨rfl, rfl, rfl, rfl, List.Perm.refl _, ?_⟩
          simp only [hT₁, setLoops, loops_mk, List.map_set]
          refine List.ext_getElem? fun i => ?_
          rw [List.getElem?_set]
          split_ifs with h1 h2
          · subst h1
            rw [List.getElem?_map, hw]
            exact congrArg some (Cycle.coe_eq_coe.2 (List.isRotated_append (l := t) (l' := [z])))
          · subst h1
            simp only [List.length_map] at h2
            exact absurd hkl h2
          · rfl
        have hd₁ := isChordDiagram_of_relisted hR hd
        have hs₁ : SameShape d₀ T₁ := hT.trans (Rewritten.sameShape (Or.inl hR))
        rw [step T hT hd z t hw, ih T₁ hs₁ hd₁ (t ++ [z])
          (by simp [hT₁, List.getElem?_set_self hkl])]
        simp [hT₁, List.set_set, List.rotate_cons_succ]
  intro T T' hT hd hd' hr
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (relisted_iff T T').1 hr
  have hT' : SameShape d₀ T' := hT.trans (Rewritten.sameShape (Or.inl hr))
  obtain ⟨w, hw⟩ : ∃ w, T.loops[k]? = some w := ⟨_, List.getElem?_eq_getElem (hlt T hT)⟩
  obtain ⟨w', hw'⟩ : ∃ w, T'.loops[k]? = some w := ⟨_, List.getElem?_eq_getElem (hlt T' hT')⟩
  have hrot : w ~r w' := by
    have e := congrArg (fun L => L[k]?) h6
    simp only [List.getElem?_map, hw, hw', Option.map_some, Option.some.injEq] at e
    exact (Cycle.coe_eq_coe.1 e).symm
  obtain ⟨n, hn⟩ := hrot
  show G T = G T'
  rw [rot n T hT hd w hw, hn]
  refine cls_relisted (P.relisted_finish (relisted_juxt ?_ (relisted_refl b)) ?_)
  · unfold cutLoop
    refine (relisted_iff _ _).2 ⟨h1, h2, h3, h4, ?_, ?_⟩
    · simp only [setStrands, setLoops, strands_mk, loops_mk]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hw',
        List.getElem?_set_self (hlt T hT)]
      exact h5.cons _
    · simp only [setStrands, setLoops, strands_mk, loops_mk, List.eraseIdx_set_eq,
        ← List.eraseIdx_map, h6]
  · have hR : Relisted T (T.setLoops (T.loops.set k w')) := by
      refine (relisted_iff _ _).2 ⟨rfl, rfl, rfl, rfl, List.Perm.refl _, ?_⟩
      simp only [setLoops, loops_mk, List.map_set]
      rw [show (w' : Cycle Mark) = (w : Cycle Mark) from
        Cycle.coe_eq_coe.2 (hn ▸ (List.IsRotated.forall w n)), ← List.map_set]
      obtain ⟨hkl, hkw⟩ := List.getElem?_eq_some_iff.1 hw
      rw [← hkw, List.set_getElem_self]
    have hd₁ := isChordDiagram_of_relisted hR hd
    have hs₁ : SameShape d₀ (T.setLoops (T.loops.set k w')) :=
      hT.trans (Rewritten.sameShape (Or.inl hR))
    exact (hS.joins _ _ hd₁.1.1 hd₁.2.1 hs₁.1 hs₁.2.1 (isCut_cutLoop (hlt _ hs₁) x y)).ready

/-! ### Relations in the second argument -/

/-- An operation at a cut diagram sends relations in the second argument to relations. -/
theorem respectsOn_second {T A : Diagram Unit} (hT : IsChordDiagram T) (hA : IsCut x y T A)
    (hS : ∀ d, SameShape d₀ d → IsChordDiagram d₀ → d.HasSkeleton → d.caps = 0 →
      JoinsAt P A d)
    (hd₀ : IsChordDiagram d₀) (hends : P.ends = 1 ∨ P.ends = 2)
    (hne : ∀ v l, v < T.vertices.length + d₀.vertices.length →
      x ≠ End.leg v l ∧ y ≠ End.leg v l) :
    RespectsOn K (SameShape d₀) fun d => cls K (P.finish (juxt A d)) := by
  refine respectsOn_closeRight hT hA.marks hA.chords hA.caps hA.vertices hends
    (fun d d' h h' => h.trans h') (fun d hd v l hv => ?_) fun d hd hs hc => hS d hd hd₀ hs hc
  have hv' : v < d₀.vertices.length := by rw [← hd.2.1]; exact hv
  have hT' : ∀ L : List End, L ⊆ T.strandEnds → End.leg (v + T.vertices.length) l ∉ L :=
    fun L hL h => by
      have := lt_of_leg_mem_skeletonEnds (hT.1.1.subset (hL h))
      omega
  constructor
  · intro h
    rcases List.mem_cons.1 (hA.starts.subset h) with h | h
    · exact (hne _ l (by omega)).2 h.symm
    · exact hT' _ (fun e he => mem_strandEnds_of_mem_starts he) h
  · intro h
    rcases List.mem_cons.1 (hA.stops.subset h) with h | h
    · exact (hne _ l (by omega)).1 h.symm
    · exact hT' _ (fun e he => mem_strandEnds_of_mem_stops he) h

/-! ### The operations as closed cuts -/

/-- An insertion into an edge, as a closed cut. -/
theorem insert_eq {T S : Diagram Unit} {ε : End} (hε : (T.strandAt ε).isSome) (h : Insertable S) :
    SKTG.insert ε T S =
      (insertClosing T.ends (T.vertices ++ S.vertices) (if S.isOut (End.tangle 0) then 1 else 0)
          (1 - if S.isOut (End.tangle 0) then 1 else 0)).finish
        (juxt (cutEdge (End.tangle (T.ends + if S.isOut (End.tangle 0) then 1 else 0))
          (End.tangle (T.ends + (1 - if S.isOut (End.tangle 0) then 1 else 0))) ε T) S) := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hε
  have hsm := (strandAt_some hs).1
  generalize hi : (if S.isOut (End.tangle 0) then 1 else 0) = i
  unfold SKTG.insert cutEdge
  rw [hs]
  simp only
  rw [if_pos h, hi]
  have e : (juxt T S).strands.erase s =
      T.strands.erase s ++ S.strands.map (shiftStrand T) := List.erase_append_left _ hsm
  rw [e]
  set C : Diagram Unit := mk (T.ends + S.ends) (T.vertices ++ S.vertices) (T.caps + S.caps)
    ((s.1, [], End.tangle (T.ends + i)) :: (End.tangle (T.ends + (1 - i)), s.2.1, s.2.2) ::
      (T.strands.erase s ++ S.strands.map (shiftStrand T))) (juxt T S).loops (juxt T S).chords
  show (Diagram.fuse _ (Diagram.fuse _ C)).setEnds T.ends =
    (((Diagram.fuse _ (Diagram.fuse _ C)).mapEnds id).setVertices (T.vertices ++ S.vertices)).setEnds
      T.ends
  have hv : ∀ a c, (Diagram.fuse a (Diagram.fuse c C)).vertices = T.vertices ++ S.vertices :=
    fun a c => by rw [vertices_fuse, vertices_fuse]; rfl
  simp [Diagram.mapEnds, setVertices, setStrands, setEnds, hv]

/-- An insertion into a closed component, as a closed cut. -/
theorem insertLoop_eq {T S : Diagram Unit} {k : ℕ} (hk : k < T.loops.length) (h : Insertable S) :
    insertLoop k T S =
      (insertClosing T.ends (T.vertices ++ S.vertices) (if S.isOut (End.tangle 0) then 1 else 0)
          (1 - if S.isOut (End.tangle 0) then 1 else 0)).finish
        (juxt (cutLoop (End.tangle (T.ends + if S.isOut (End.tangle 0) then 1 else 0))
          (End.tangle (T.ends + (1 - if S.isOut (End.tangle 0) then 1 else 0))) k T) S) := by
  generalize hi : (if S.isOut (End.tangle 0) then 1 else 0) = i
  unfold insertLoop cutLoop
  rw [List.getElem?_eq_getElem hk, List.getD_eq_getElem _ _ hk]
  simp only
  rw [if_pos h, hi]
  have e : (juxt T S).loops.eraseIdx k =
      T.loops.eraseIdx k ++ S.loops.map (List.map (Mark.map (· + T.chords.length))) :=
    List.eraseIdx_append_of_lt_length hk _
  rw [e]
  set C : Diagram Unit := mk (T.ends + S.ends) (T.vertices ++ S.vertices) (T.caps + S.caps)
    ((End.tangle (T.ends + (1 - i)), T.loops[k], End.tangle (T.ends + i)) ::
      (T.strands ++ S.strands.map (shiftStrand T)))
    (T.loops.eraseIdx k ++ S.loops.map (List.map (Mark.map (· + T.chords.length))))
    (juxt T S).chords
  show (Diagram.fuse _ (Diagram.fuse _ C)).setEnds T.ends =
    (((Diagram.fuse _ (Diagram.fuse _ C)).mapEnds id).setVertices (T.vertices ++ S.vertices)).setEnds
      T.ends
  have hv : ∀ a c, (Diagram.fuse a (Diagram.fuse c C)).vertices = T.vertices ++ S.vertices :=
    fun a c => by rw [vertices_fuse, vertices_fuse]; rfl
  simp [Diagram.mapEnds, setVertices, setStrands, setEnds, hv]

/-- A disjoint union, as a closed juxtaposition. -/
theorem union_eq {T S : Diagram Unit} (hT : T.ends = 1) (hS : S.ends = 1) :
    SKTG.union T S = (unionClosing (T.ends + S.ends) (T.vertices ++ S.vertices)).finish
      (juxt T S) := by
  unfold SKTG.union
  rw [if_pos ⟨hT, hS⟩]
  simp [Closing.finish, unionClosing, Diagram.mapEnds, setVertices, setStrands, setEnds, juxt,
    Function.comp_def]

/-- The legs of the new vertex of a stick-on. -/
theorem stick_legs (sg : Bool) :
    [if sg then 1 else (0 : Leg), if sg then 0 else 2, if sg then 2 else 1].Perm [0, 1, 2] := by
  cases sg <;> decide

/-- The renaming of a stick-on keeps the ends of the first diagram. -/
theorem map_stick_ren {T : Diagram Unit} (hT : T.HasSkeleton) (n : ℕ) (lS : Leg) :
    T.strands.map (fun t : Strand =>
      ((fun z => if z = End.tangle T.ends then End.leg n lS else z) t.1, t.2.1,
        (fun z => if z = End.tangle T.ends then End.leg n lS else z) t.2.2)) = T.strands := by
  refine (List.map_congr_left fun t ht => ?_).trans (List.map_id' _)
  have hne : ∀ e ∈ [t.1, t.2.2], e ≠ End.tangle T.ends := fun e he h => by
    have := tangle_lt_of_mem (hT.subset (List.mem_flatMap.2 ⟨t, ht, h ▸ he⟩))
    omega
  simp [hne t.1 (by simp), hne t.2.2 (by simp)]

/-- A stick-on onto an edge, as a closed cut. -/
theorem stick_eq {T S : Diagram Unit} (hT : T.HasSkeleton) {ε : End}
    (hε : (T.strandAt ε).isSome) (hS : S.ends = 1) (sg : Bool) :
    SKTG.stick ε sg T S =
      (stickClosing T.ends (T.vertices.length + S.vertices.length) (if sg then 2 else 1)
          (T.vertices ++ S.vertices ++ [sg])).finish
        (juxt (cutEdge
          (End.leg (T.vertices.length + S.vertices.length)
            (if sg then 1 else 0))
          (End.leg (T.vertices.length + S.vertices.length)
            (if sg then 0 else 2)) ε T) S) := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hε
  have hsm := (strandAt_some hs).1
  have hfix := map_stick_ren hT (T.vertices.length + S.vertices.length) (if sg then 2 else 1)
  have hne : ∀ e, (e = s.1 ∨ e = s.2.2) → e ≠ End.tangle T.ends := fun e he h' => by
    have hm : e ∈ T.strandEnds := List.mem_flatMap.2 ⟨s, hsm, by
      rcases he with rfl | rfl <;> simp⟩
    rw [h'] at hm
    have := tangle_lt_of_mem (hT.subset hm)
    omega
  unfold SKTG.stick cutEdge
  rw [hs]
  simp only
  rw [if_pos hS]
  have e : ((juxt T S).mapEnds fun z => if z = End.tangle T.ends then
      End.leg (T.vertices.length + S.vertices.length) (if sg then 2 else 1)
      else z).strands.erase s =
      (T.strands.erase s ++ S.strands.map (shiftStrand T)).map fun t : Strand =>
        ((fun z => if z = End.tangle T.ends then
          End.leg (T.vertices.length + S.vertices.length) (if sg then 2 else 1) else z) t.1,
          t.2.1, (fun z => if z = End.tangle T.ends then
          End.leg (T.vertices.length + S.vertices.length) (if sg then 2 else 1) else z)
            t.2.2) := by
    show (((T.strands ++ S.strands.map (shiftStrand T))).map _).erase s = _
    rw [List.map_append, hfix, List.erase_append_left _ hsm, List.map_append]
    congr 1
    refine ((List.map_congr_left fun t ht => ?_).trans (List.map_id' _)).symm
    have := List.mem_of_mem_erase ht
    have hne' : ∀ e ∈ [t.1, t.2.2], e ≠ End.tangle T.ends := fun e he h' => by
      have := tangle_lt_of_mem (hT.subset (List.mem_flatMap.2 ⟨t, this, h' ▸ he⟩))
      omega
    simp [hne' t.1 (by simp), hne' t.2.2 (by simp)]
  rw [e]
  simp [Closing.finish, stickClosing, Diagram.mapEnds, setVertices, setStrands, setEnds, juxt,
    leg_ne_tangle, hne s.1 (Or.inl rfl), hne s.2.2 (Or.inr rfl), shiftStrand, Function.comp_def]
  rfl

/-- A stick-on onto a closed component, as a closed cut. -/
theorem stickLoop_eq {T S : Diagram Unit} {k : ℕ} (hk : k < T.loops.length) (hS : S.ends = 1)
    (sg : Bool) :
    stickLoop k sg T S =
      (stickClosing T.ends (T.vertices.length + S.vertices.length) (if sg then 2 else 1)
          (T.vertices ++ S.vertices ++ [sg])).finish
        (juxt (cutLoop
          (End.leg (T.vertices.length + S.vertices.length)
            (if sg then 1 else 0))
          (End.leg (T.vertices.length + S.vertices.length)
            (if sg then 0 else 2)) k T) S) := by
  unfold stickLoop cutLoop
  rw [List.getElem?_eq_getElem hk, List.getD_eq_getElem _ _ hk]
  simp only
  rw [if_pos hS]
  simp [Closing.finish, stickClosing, Diagram.mapEnds, setVertices, setStrands, setEnds, setLoops,
    juxt, leg_ne_tangle, List.eraseIdx_append_of_lt_length hk]

/-! ### The operations with two inputs -/

/-- A map that agrees on chord diagrams of a shape with a map that respects the relations. -/
theorem evalTerms_chordBinary (j : Op₂) (T S : Diagram Unit) :
    evalTerms K (cls K) (chordBinary j T S) = if Fits j T S then cls K (glue j T S) else 0 := by
  unfold chordBinary
  split_ifs <;> simp

/-- The zero map respects the relations. -/
theorem respectsOn_zero (p : Diagram Unit → Prop) :
    RespectsOn K p fun _ => (0 : Classes K) :=
  ⟨fun _ _ _ _ _ _ => rfl, fun d a c _ _ _ _ _ => by rw [evalTerms_fourTTerms]; simp,
    fun d v m _ _ _ _ => by rw [evalTerms_viTerms]; simp⟩

/-- An operation with two inputs sends relations in the first input to relations. -/
theorem respects_chordBinary_left (j : Op₂) {b : Diagram Unit} (hb : IsChordDiagram b) :
    Respects K fun d => evalTerms K (cls K) (chordBinary j d b) := by
  refine respects_of_shape fun d₀ hd₀ => ?_
  have hfc : ∀ d, SameShape d₀ d → (Fits j d b ↔ Fits j d₀ b) :=
    fun d h => fits_congr j h (SameShape.refl b)
  by_cases hF : Fits j d₀ b
  swap
  · exact ⟨_, respectsOn_zero _, fun d _ h => by
      rw [evalTerms_chordBinary, if_neg (mt (hfc d h).1 hF)]⟩
  suffices H : ∃ G : Diagram Unit → Classes K, RespectsOn K (SameShape d₀) G ∧
      ∀ d, IsChordDiagram d → SameShape d₀ d → cls K (glue j d b) = G d by
    obtain ⟨G, hG, e⟩ := H
    exact ⟨G, hG, fun d hd h => by
      rw [evalTerms_chordBinary, if_pos ((hfc d h).2 hF), e d hd h]⟩
  rcases j with (ε | k) | _ | ⟨ε | k, sg⟩
  · refine ⟨_, respectsOn_edge hd₀ hb (site_insert hb hF.2 _ _ rfl) hF.1, fun d _ h => ?_⟩
    show cls K (SKTG.insert ε d b) = _
    rw [insert_eq (by rw [h.isSome_strandAt]; exact hF.1) hF.2, h.1, h.2.1]
  · refine ⟨_, respectsOn_loop hd₀ hb (site_insert hb hF.2 _ _ rfl) hF.1, fun d _ h => ?_⟩
    show cls K (insertLoop k d b) = _
    rw [insertLoop_eq (by rw [h.2.2.2]; exact hF.1) hF.2, h.1, h.2.1]
  · refine ⟨fun d => cls K ((unionClosing (d₀.ends + b.ends) (d₀.vertices ++ b.vertices)).finish
      (juxt (id d) b)), ?_, fun d _ h => ?_⟩
    · refine respectsOn_closeLeft hb ?_ (fun d d' h h' => h.trans h')
        (fun T hT hs hc => by
          rw [← hT.1, ← hT.2.1]
          exact joinsAt_union hs hc hb.1.1 hb.2.1)
        (fun T _ _ => List.Perm.refl _) (fun T _ _ => ⟨rfl, rfl, rfl⟩) (fun T _ _ _ _ _ => rfl)
        (fun T _ _ f => rfl) (fun T T' hT hd hd' hr => ?_) fun T hT hd m hm v l hv => ?_
      · right
        show d₀.ends + b.ends = 2
        rw [show d₀.ends = 1 from hF.1, show b.ends = 1 from hF.2]
      · have hJ : JoinsAt (unionClosing (d₀.ends + b.ends) (d₀.vertices ++ b.vertices)) T b := by
          rw [← hT.1, ← hT.2.1]
          exact joinsAt_union hd.1.1 hd.2.1 hb.1.1 hb.2.1
        exact cls_relisted (Closing.relisted_finish _ (relisted_juxt hr (relisted_refl b)) hJ.ready)
      · rw [id_eq, juxt_insertAt_leg (A := T.bindMarks (rmF m)) hv]
        rfl
    · show cls K (SKTG.union d b) = _
      rw [union_eq (h.1.trans hF.1) hF.2, h.1, h.2.1]
      rfl
  · refine ⟨_, respectsOn_edge hd₀ hb (site_stick hb hF.2 _ _ sg (stick_legs sg)) hF.1,
      fun d hd h => ?_⟩
    show cls K (SKTG.stick ε sg d b) = _
    rw [stick_eq hd.1.1 (by rw [h.isSome_strandAt]; exact hF.1) hF.2, h.1, h.2.1]
  · refine ⟨_, respectsOn_loop hd₀ hb (site_stick hb hF.2 _ _ sg (stick_legs sg)) hF.1,
      fun d hd h => ?_⟩
    show cls K (stickLoop k sg d b) = _
    rw [stickLoop_eq (by rw [h.2.2.2]; exact hF.1) hF.2, h.1, h.2.1]

/-- An operation with two inputs sends relations in the second input to relations. -/
theorem respects_chordBinary_right (j : Op₂) {a : Diagram Unit} (ha : IsChordDiagram a) :
    Respects K fun d => evalTerms K (cls K) (chordBinary j a d) := by
  refine respects_of_shape fun d₀ hd₀ => ?_
  have hfc : ∀ d, SameShape d₀ d → (Fits j a d ↔ Fits j a d₀) :=
    fun d h => fits_congr j (SameShape.refl a) h
  by_cases hF : Fits j a d₀
  swap
  · exact ⟨_, respectsOn_zero _, fun d _ h => by
      rw [evalTerms_chordBinary, if_neg (mt (hfc d h).1 hF)]⟩
  suffices H : ∃ G : Diagram Unit → Classes K, RespectsOn K (SameShape d₀) G ∧
      ∀ d, IsChordDiagram d → SameShape d₀ d → cls K (glue j a d) = G d by
    obtain ⟨G, hG, e⟩ := H
    exact ⟨G, hG, fun d hd h => by
      rw [evalTerms_chordBinary, if_pos ((hfc d h).2 hF), e d hd h]⟩
  rcases j with (ε | k) | _ | ⟨ε | k, sg⟩
  · generalize hi : (if d₀.isOut (End.tangle 0) then 1 else 0) = i
    have hcut := isCut_cutEdge hF.1 (End.tangle (a.ends + i)) (End.tangle (a.ends + (1 - i)))
    refine ⟨fun d => cls K ((insertClosing a.ends (a.vertices ++ d₀.vertices) i (1 - i)).finish
      (juxt (cutEdge (End.tangle (a.ends + i)) (End.tangle (a.ends + (1 - i))) ε a) d)),
      respectsOn_second ha hcut (fun d h _ hs hc => ?_) hd₀ ha.2.2.2
        (fun v l _ => ⟨(leg_ne_tangle _ _ _).symm, (leg_ne_tangle _ _ _).symm⟩), fun d hd h => ?_⟩
    · have hins := h.insertable.2 hF.2
      obtain ⟨h1, h2⟩ := insertable_ends hs hins
      rw [h.isOut, hi] at h1 h2
      rw [← h.2.1]
      refine joinsAt_insert hcut ha.1.1 ha.2.1 hs hc hins.1 ?_ h1 h2
      rw [← hi]
      split_ifs <;> simp
    · show cls K (SKTG.insert ε a d) = _
      rw [insert_eq hF.1 (h.insertable.2 hF.2), h.2.1, h.isOut, hi]
  · generalize hi : (if d₀.isOut (End.tangle 0) then 1 else 0) = i
    have hcut := isCut_cutLoop hF.1 (End.tangle (a.ends + i)) (End.tangle (a.ends + (1 - i)))
    refine ⟨fun d => cls K ((insertClosing a.ends (a.vertices ++ d₀.vertices) i (1 - i)).finish
      (juxt (cutLoop (End.tangle (a.ends + i)) (End.tangle (a.ends + (1 - i))) k a) d)),
      respectsOn_second ha hcut (fun d h _ hs hc => ?_) hd₀ ha.2.2.2
        (fun v l _ => ⟨(leg_ne_tangle _ _ _).symm, (leg_ne_tangle _ _ _).symm⟩), fun d hd h => ?_⟩
    · have hins := h.insertable.2 hF.2
      obtain ⟨h1, h2⟩ := insertable_ends hs hins
      rw [h.isOut, hi] at h1 h2
      rw [← h.2.1]
      refine joinsAt_insert hcut ha.1.1 ha.2.1 hs hc hins.1 ?_ h1 h2
      rw [← hi]
      split_ifs <;> simp
    · show cls K (insertLoop k a d) = _
      rw [insertLoop_eq hF.1 (h.insertable.2 hF.2), h.2.1, h.isOut, hi]
  · refine ⟨fun d => cls K ((unionClosing (a.ends + d₀.ends) (a.vertices ++ d₀.vertices)).finish
      (juxt a d)), ?_, fun d _ h => ?_⟩
    · refine respectsOn_closeRight ha (List.Perm.refl _) rfl rfl rfl ?_
        (fun d d' h h' => h.trans h') (fun d hd v l hv => ?_) fun d h hs hc => by
          rw [← h.1, ← h.2.1]
          exact joinsAt_union ha.1.1 ha.2.1 hs hc
      · right
        show a.ends + d₀.ends = 2
        rw [show a.ends = 1 from hF.1, show d₀.ends = 1 from hF.2]
      · constructor <;> intro hmem
        · have := lt_of_leg_mem_skeletonEnds (ha.1.1.subset (mem_strandEnds_of_mem_starts hmem))
          omega
        · have := lt_of_leg_mem_skeletonEnds (ha.1.1.subset (mem_strandEnds_of_mem_stops hmem))
          omega
    · show cls K (SKTG.union a d) = _
      rw [union_eq hF.1 (h.1.trans hF.2), h.1, h.2.1]
  · refine ⟨_, respectsOn_second ha (isCut_cutEdge hF.1 _ _) (fun d h _ hs hc => ?_) hd₀
      (P := stickClosing a.ends (a.vertices.length + d₀.vertices.length) (if sg then 2 else 1)
        (a.vertices ++ d₀.vertices ++ [sg])) ha.2.2.2
      (x := End.leg (a.vertices.length + d₀.vertices.length)
        (if sg then 1 else 0))
      (y := End.leg (a.vertices.length + d₀.vertices.length)
        (if sg then 0 else 2))
      (fun v l hv => ⟨fun e => by have := (leg_inj.1 e).1; omega,
        fun e => by have := (leg_inj.1 e).1; omega⟩), fun d hd h => ?_⟩
    · rw [← h.2.1]
      exact joinsAt_stick (isCut_cutEdge hF.1 _ _) ha.1.1 ha.2.1 hs hc (h.1.trans hF.2)
        (stick_legs sg)
    · show cls K (SKTG.stick ε sg a d) = _
      rw [stick_eq ha.1.1 hF.1 (h.1.trans hF.2), h.2.1]
  · refine ⟨_, respectsOn_second ha (isCut_cutLoop hF.1 _ _) (fun d h _ hs hc => ?_) hd₀
      (P := stickClosing a.ends (a.vertices.length + d₀.vertices.length) (if sg then 2 else 1)
        (a.vertices ++ d₀.vertices ++ [sg])) ha.2.2.2
      (x := End.leg (a.vertices.length + d₀.vertices.length)
        (if sg then 1 else 0))
      (y := End.leg (a.vertices.length + d₀.vertices.length)
        (if sg then 0 else 2))
      (fun v l hv => ⟨fun e => by have := (leg_inj.1 e).1; omega,
        fun e => by have := (leg_inj.1 e).1; omega⟩), fun d hd h => ?_⟩
    · rw [← h.2.1]
      exact joinsAt_stick (isCut_cutLoop hF.1 _ _) ha.1.1 ha.2.1 hs hc (h.1.trans hF.2)
        (stick_legs sg)
    · show cls K (stickLoop k sg a d) = _
      rw [stickLoop_eq hF.1 (h.1.trans hF.2), h.2.1]

/-- The operations with two inputs send chord diagrams that fit them to chord diagrams. -/
theorem isChordDiagram_glue (j : Op₂) {a b : Diagram Unit} (ha : IsChordDiagram a)
    (hb : IsChordDiagram b) (h : Fits j a b) : IsChordDiagram (glue j a b) := by
  rcases j with (ε | k) | _ | ⟨ε | k, sg⟩
  · show IsChordDiagram (SKTG.insert ε a b)
    rw [insert_eq h.1 h.2]
    have hcut := isCut_cutEdge h.1 (End.tangle (a.ends + if b.isOut (End.tangle 0) then 1 else 0))
      (End.tangle (a.ends + (1 - if b.isOut (End.tangle 0) then 1 else 0)))
    exact ((site_insert (K := ℚ) hb h.2 _ _ rfl).joins a _ ha.1.1 ha.2.1 rfl rfl
      hcut).isChordDiagram ha hcut.marks hcut.chords hcut.caps hb ha.2.2.2
  · show IsChordDiagram (insertLoop k a b)
    rw [insertLoop_eq h.1 h.2]
    have hcut := isCut_cutLoop h.1 (End.tangle (a.ends + if b.isOut (End.tangle 0) then 1 else 0))
      (End.tangle (a.ends + (1 - if b.isOut (End.tangle 0) then 1 else 0)))
    exact ((site_insert (K := ℚ) hb h.2 _ _ rfl).joins a _ ha.1.1 ha.2.1 rfl rfl
      hcut).isChordDiagram ha hcut.marks hcut.chords hcut.caps hb ha.2.2.2
  · show IsChordDiagram (SKTG.union a b)
    rw [union_eq h.1 h.2]
    refine (joinsAt_union ha.1.1 ha.2.1 hb.1.1 hb.2.1).isChordDiagram ha (List.Perm.refl _) rfl rfl
      hb (Or.inr ?_)
    show a.ends + b.ends = 2
    rw [show a.ends = 1 from h.1, show b.ends = 1 from h.2]
  · show IsChordDiagram (SKTG.stick ε sg a b)
    rw [stick_eq ha.1.1 h.1 h.2]
    exact (joinsAt_stick (isCut_cutEdge h.1 _ _) ha.1.1 ha.2.1 hb.1.1 hb.2.1 h.2
      (stick_legs sg)).isChordDiagram ha (isCut_cutEdge h.1 _ _).marks
      (isCut_cutEdge h.1 _ _).chords (isCut_cutEdge h.1 _ _).caps hb ha.2.2.2
  · show IsChordDiagram (stickLoop k sg a b)
    rw [stickLoop_eq h.1 h.2]
    exact (joinsAt_stick (isCut_cutLoop h.1 _ _) ha.1.1 ha.2.1 hb.1.1 hb.2.1 h.2
      (stick_legs sg)).isChordDiagram ha (isCut_cutLoop h.1 _ _).marks
      (isCut_cutLoop h.1 _ _).chords (isCut_cutLoop h.1 _ _).caps hb ha.2.2.2

end WFoamB.ChordRel
