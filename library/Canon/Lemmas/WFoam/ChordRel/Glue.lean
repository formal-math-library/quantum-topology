import Canon.Lemmas.WFoam.ChordRel.Join

/-!
# Cutting a diagram open next to a second one

The first step of an insertion or a stick-on cuts an edge of the first diagram at its start,
or a closed component at the start of its word (`WFoamB.ChordRel.cutEdge`,
`WFoamB.ChordRel.cutLoop`). Followed by a juxtaposition and a closing step it gives a map of
chord diagrams that sends relations to relations in each of the two arguments
(`WFoamB.ChordRel.respectsOn_closeLeft`, `WFoamB.ChordRel.respectsOn_closeRight`).

## Main definitions

* `WFoamB.ChordRel.cutEdge`, `WFoamB.ChordRel.cutLoop`: the diagrams cut open.
-/

namespace WFoamB.ChordRel

open Diagram SKTG ArrowFlow

variable {K : Type*} [Field K] {σ : Type}

/-! ### Juxtapositions -/

/-- The edge of a second diagram as it is renumbered in a juxtaposition after `A`. -/
def shiftStrand (A : Diagram σ) (s : Strand) : Strand :=
  (End.map (· + A.ends) (· + A.vertices.length) (· + A.caps) s.1,
    s.2.1.map (Mark.map (· + A.chords.length)),
    End.map (· + A.ends) (· + A.vertices.length) (· + A.caps) s.2.2)

/-- Changing the marks of both diagrams and of their juxtaposition. -/
theorem juxt_bindMarks (A b : Diagram Unit) (f f₁ f₂ : Mark → List Mark)
    (h₁ : ∀ z ∈ A.marks, f z = f₁ z)
    (h₂ : ∀ z ∈ b.marks, f (Mark.map (· + A.chords.length) z) =
      (f₂ z).map (Mark.map (· + A.chords.length))) :
    juxt (A.bindMarks f₁) (b.bindMarks f₂) = (juxt A b).bindMarks f := by
  have hA : ∀ w ∈ A.words, w.flatMap f₁ = w.flatMap f := fun w hw =>
    List.flatMap_congr fun z hz => (h₁ z (List.mem_flatten.2 ⟨w, hw, hz⟩)).symm
  have hb : ∀ w ∈ b.words, (w.flatMap f₂).map (Mark.map (· + A.chords.length)) =
      (w.map (Mark.map (· + A.chords.length))).flatMap f := fun w hw => by
    rw [List.map_flatMap, List.flatMap_map]
    exact List.flatMap_congr fun z hz => (h₂ z (List.mem_flatten.2 ⟨w, hw, hz⟩)).symm
  have e1 : A.strands.map (fun s : Strand => (s.1, s.2.1.flatMap f₁, s.2.2)) =
      A.strands.map fun s : Strand => (s.1, s.2.1.flatMap f, s.2.2) :=
    List.map_congr_left fun s hs => by rw [hA _ (List.mem_append_left _ (List.mem_map_of_mem hs))]
  have e2 : A.loops.map (fun w => w.flatMap f₁) = A.loops.map fun w => w.flatMap f :=
    List.map_congr_left fun w hw => hA w (List.mem_append_right _ hw)
  simp only [juxt, Diagram.bindMarks, setStrands, setLoops, ends_mk, vertices_mk, caps_mk,
    strands_mk, loops_mk, chords_mk, List.map_append, List.map_map, e1, e2]
  rw [List.map_congr_left (g := (fun s : Strand => (s.1, s.2.1.flatMap f, s.2.2)) ∘ shiftStrand A)
      (l := b.strands) fun s hs => by
    show (_, (s.2.1.flatMap f₂).map _, _) = (_, (s.2.1.map _).flatMap f, _)
    rw [hb _ (List.mem_append_left _ (List.mem_map_of_mem hs))]
    rfl]
  rw [List.map_congr_left (g := (fun w => w.flatMap f) ∘
      List.map (Mark.map (· + A.chords.length))) (l := b.loops) fun w hw => by
    show (w.flatMap f₂).map _ = _
    rw [hb w (List.mem_append_right _ hw)]
    rfl]
  rfl

/-- A change of the edges of the first diagram that fixes those of the second. -/
theorem juxt_setStrands_map (F : Strand → Strand) (A b : Diagram Unit)
    (h : ∀ s ∈ b.strands, F (shiftStrand A s) = shiftStrand A s) :
    juxt (A.setStrands (A.strands.map F)) b =
      (juxt A b).setStrands ((juxt A b).strands.map F) := by
  have e : (b.strands.map (shiftStrand A)).map F = b.strands.map (shiftStrand A) := by
    rw [List.map_map]
    exact List.map_congr_left h
  show mk _ _ _ (A.strands.map F ++ b.strands.map (shiftStrand A)) _ _ =
    mk _ _ _ ((A.strands ++ b.strands.map (shiftStrand A)).map F) _ _
  rw [List.map_append, e]
  rfl

/-- Putting a mark first at an end of the first diagram. -/
theorem juxt_prependAt {A b : Diagram Unit} {ε : End}
    (h : ε ∉ b.starts.map (End.map (· + A.ends) (· + A.vertices.length) (· + A.caps))) (m : Mark) :
    juxt (prependAt ε m A) b = prependAt ε m (juxt A b) :=
  juxt_setStrands_map _ A b fun s hs =>
    if_neg fun e => h (List.mem_map.2 ⟨s.1, List.mem_map_of_mem hs, e⟩)

/-- Putting a mark last at an end of the first diagram. -/
theorem juxt_appendAt {A b : Diagram Unit} {ε : End}
    (h : ε ∉ b.stops.map (End.map (· + A.ends) (· + A.vertices.length) (· + A.caps))) (m : Mark) :
    juxt (appendAt ε m A) b = appendAt ε m (juxt A b) :=
  juxt_setStrands_map _ A b fun s hs =>
    if_neg fun e => h (List.mem_map.2 ⟨s.2.2, List.mem_map_of_mem hs, e⟩)

/-- The shifted ends of a second diagram do not contain a leg of the first. -/
theorem leg_not_mem_map_shift {A : Diagram Unit} {v : ℕ} (hv : v < A.vertices.length) (l : Leg)
    (L : List End) :
    End.leg v l ∉ L.map (End.map (· + A.ends) (· + A.vertices.length) (· + A.caps)) := by
  intro h
  obtain ⟨z, -, hz⟩ := List.mem_map.1 h
  rcases z with k | ⟨u, l'⟩ | c
  · exact leg_ne_tangle _ _ _ hz.symm
  · have e : u + A.vertices.length = v := (leg_inj.1 hz).1
    omega
  · exact leg_ne_cap _ _ _ hz.symm

/-- Putting a mark at a leg of the first diagram. -/
theorem juxt_insertAt_leg {A b : Diagram Unit} {v : ℕ} (hv : v < A.vertices.length) (l : Leg)
    (m : Mark) :
    juxt (Diagram.insertAt (End.leg v l) m A) b = Diagram.insertAt (End.leg v l) m (juxt A b) :=
  juxt_setStrands_map _ A b fun s hs => by
    rw [if_neg fun e : (shiftStrand A s).1 = End.leg v l => leg_not_mem_map_shift hv l b.starts
        (List.mem_map.2 ⟨s.1, List.mem_map_of_mem hs, e⟩),
      if_neg fun e : (shiftStrand A s).2.2 = End.leg v l => leg_not_mem_map_shift hv l b.stops
        (List.mem_map.2 ⟨s.2.2, List.mem_map_of_mem hs, e⟩)]

/-- Two writings give two writings of a juxtaposition. -/
theorem relisted_juxt {A A' b b' : Diagram σ} (h : Relisted A A') (h' : Relisted b b') :
    Relisted (juxt A b) (juxt A' b') := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (relisted_iff A A').1 h
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := (relisted_iff b b').1 h'
  refine (relisted_iff _ _).2 ⟨by simp [juxt, h1, g1], by simp [juxt, h2, g2],
    by simp [juxt, h3, g3], by simp [juxt, h4, g4], ?_, ?_⟩
  · show (A'.strands ++ b'.strands.map (shiftStrand A')).Perm
      (A.strands ++ b.strands.map (shiftStrand A))
    have e : shiftStrand A' = shiftStrand A := by
      funext s
      simp [shiftStrand, h1, h2, h3, h4]
    rw [e]
    exact h5.append (g5.map _)
  · show ((A'.loops ++ b'.loops.map (List.map (Mark.map (· + A'.chords.length)))).map
      fun w : List Mark => (w : Cycle Mark)) = _
    rw [h4, List.map_append, List.map_map,
      show (juxt A b).loops = A.loops ++ b.loops.map (List.map (Mark.map (· + A.chords.length)))
        from rfl, List.map_append, List.map_map, h6]
    refine congrArg (A.loops.map (fun w : List Mark => (w : Cycle Mark)) ++ ·) ?_
    have e : ((fun w : List Mark => (w : Cycle Mark)) ∘
        List.map (Mark.map (· + A.chords.length))) =
        (fun c : Cycle Mark => c.map (Mark.map (· + A.chords.length))) ∘
          fun w : List Mark => (w : Cycle Mark) := by
      funext w
      exact (Cycle.map_coe _ w).symm
    rw [e, ← List.map_map, g6, List.map_map]

/-! ### Closing in the two arguments -/

/-- A closing step after cutting the first of two juxtaposed diagrams sends relations in the
first argument to relations. -/
theorem respectsOn_closeLeft {sh : Diagram Unit → Prop} {P : Closing}
    {cut : Diagram Unit → Diagram Unit} {b : Diagram Unit} (hb : IsChordDiagram b)
    (hends : P.ends = 1 ∨ P.ends = 2) (hsh : ∀ d d', sh d → SameShape d d' → sh d')
    (hJ : ∀ T, sh T → T.HasSkeleton → T.caps = 0 → JoinsAt P (cut T) b)
    (hmarks : ∀ T, sh T → T.HasSkeleton → (cut T).marks.Perm T.marks)
    (hnum : ∀ T, sh T → T.HasSkeleton → (cut T).chords = T.chords ∧ (cut T).caps = T.caps ∧
      (cut T).vertices = T.vertices)
    (hout : ∀ T, sh T → T.HasSkeleton → ∀ v l, v < T.vertices.length →
      (cut T).isOut (End.leg v l) = T.isOut (End.leg v l))
    (hbind : ∀ T, sh T → T.HasSkeleton → ∀ f, cut (T.bindMarks f) = (cut T).bindMarks f)
    (hrel : ∀ T T', sh T → IsChordDiagram T → IsChordDiagram T' → Relisted T T' →
      cls K (P.finish (juxt (cut T) b)) = cls K (P.finish (juxt (cut T') b)))
    (hins : ∀ T, sh T → IsChordDiagram T → ∀ m ∈ T.marks, ∀ v l, v < T.vertices.length →
      cls K (P.finish (juxt (cut (Diagram.insertAt (End.leg v l) m (T.bindMarks (rmF m)))) b)) =
        cls K (P.finish (Diagram.insertAt (End.leg v l) m
          (juxt (cut (T.bindMarks (rmF m))) b)))) :
    RespectsOn K sh fun d => cls K (P.finish (juxt (cut d) b)) := by
  refine IsNatural.respectsOn (o := 0) (p := 0)
    (others := fun d => b.marks.map (Mark.map (· + d.chords.length))) ?_
  have key : ∀ T, sh T → IsChordDiagram T → ∀ v l, v < T.vertices.length →
      P.ren (End.leg v l) = End.leg v l ∧ P.Stays (End.leg v l) (juxt (cut T) b) ∧
        (End.leg v l ∈ (juxt (cut T) b).starts → End.leg v l ∉ (juxt (cut T) b).stops) :=
    fun T hT hd v l hv => (hJ T hT hd.1.1 hd.2.1).leg v l (by
      rw [(hnum T hT hd.1.1).2.2]
      omega)
  have hskel : ∀ T : Diagram Unit, T.HasSkeleton → ∀ f, (T.bindMarks f).HasSkeleton := by
    intro T hT f
    show (T.bindMarks f).strandEnds.Perm _
    rw [strandEnds_bindMarks]
    exact hT
  refine ⟨hsh, fun d hP hd => (hJ d hP hd.1.1 hd.2.1).isChordDiagram hd (hmarks d hP hd.1.1)
    (hnum d hP hd.1.1).1 (hnum d hP hd.1.1).2.1 hb hends, ?_, ?_, ?_, ?_, ?_,
    fun d d' hP hd hd' hr => hrel d d' hP hd hd' hr, ?_, ?_⟩
  · intro d hP hd
    simp [juxt, (hnum d hP hd.1.1).1]
  · intro d hP hd
    have := (hJ d hP hd.1.1 hd.2.1).length_vertices
    rw [(hnum d hP hd.1.1).2.2] at this
    show 0 + d.vertices.length ≤ P.vertices.length
    omega
  · intro d hP hd z hz
    rw [Mark.map_add_zero]
    refine (P.marks_finish_perm _).symm.subset ((marks_juxt_perm _ _).symm.subset ?_)
    exact List.mem_append_left _ ((hmarks d hP hd.1.1).symm.subset hz)
  · intro d hP hd z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
    rcases mark_cases x with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
    · exact ⟨c + d.chords.length, rfl, Or.inr (by omega)⟩
    · exact ⟨c + d.chords.length, rfl, Or.inr (by omega)⟩
    · exact absurd rfl (hb.ne_wen hx)
  · intro d hP hd f f' h1 h2
    rw [← Closing.finish_bindMarks, hbind d hP hd.1.1]
    refine congrArg P.finish ?_
    refine ((congrArg (juxt _) ?_).trans (juxt_bindMarks (cut d) b f' f (fun z => [z]) ?_ ?_))
    · rw [bindMarks_eq_reword, reword_congr (ψ := id) fun w _ => List.flatMap_singleton' w]
      simp [reword]
    · intro z hz
      have hz' := (hmarks d hP hd.1.1).subset hz
      have := h1 z hz'
      simp only [Mark.map_add_zero, Mark.map_map_add_zero] at this
      exact this
    · intro z hz
      rw [(hnum d hP hd.1.1).1]
      exact h2 _ (List.mem_map_of_mem hz)
  · intro d hP hd v l hv
    obtain ⟨k1, k2, k3⟩ := key d hP hd v l hv
    have e := Closing.isOut_finish (hJ d hP hd.1.1 hd.2.1).ready k2
    rw [k1] at e
    rw [Nat.add_zero, e, ← hout d hP hd.1.1 v l hv, Bool.eq_iff_iff, isOut_iff, isOut_iff,
      stops_juxt, List.mem_append]
    exact or_iff_left (leg_not_mem_map_shift (by rw [(hnum d hP hd.1.1).2.2]; exact hv) l _)
  · intro d hP hd m hm v l hv
    have hP₀ : sh (d.bindMarks (rmF m)) := hsh d _ hP (sameShape_bindMarks _ d)
    have hS₀ := hskel d hd.1.1 (rmF m)
    have hJ₀ := hJ _ hP₀ hS₀ hd.2.1
    obtain ⟨k1, k2, k3⟩ := hJ₀.leg v l (by
      rw [(hnum _ hP₀ hS₀).2.2]
      exact Nat.lt_of_lt_of_le hv (Nat.le_add_right _ _))
    rw [Nat.add_zero, Mark.map_add_zero, hins d hP hd m hm v l hv,
      Closing.finish_insertAt hJ₀.ready k2 k3, k1]

/-- A closing step after juxtaposing to a fixed cut diagram sends relations in the second
argument to relations. -/
theorem respectsOn_closeRight {sh : Diagram Unit → Prop} {P : Closing} {T A : Diagram Unit}
    (hT : IsChordDiagram T) (hmarks : A.marks.Perm T.marks) (hchords : A.chords = T.chords)
    (hcaps : A.caps = T.caps) (hvert : A.vertices = T.vertices)
    (hends : P.ends = 1 ∨ P.ends = 2) (hsh : ∀ d d', sh d → SameShape d d' → sh d')
    (hA : ∀ d, sh d → ∀ v l, v < d.vertices.length →
      End.leg (v + T.vertices.length) l ∉ A.starts ∧ End.leg (v + T.vertices.length) l ∉ A.stops)
    (hJ : ∀ d, sh d → d.HasSkeleton → d.caps = 0 → JoinsAt P A d) :
    RespectsOn K sh fun d => cls K (P.finish (juxt A d)) := by
  refine IsNatural.respectsOn (o := T.chords.length) (p := T.vertices.length)
    (others := fun _ => A.marks) ?_
  refine ⟨hsh, fun d hP hd => (hJ d hP hd.1.1 hd.2.1).isChordDiagram hT hmarks hchords hcaps
    hd hends, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hP hd
    simp [juxt, hchords]
  · intro d hP hd
    have := (hJ d hP hd.1.1 hd.2.1).length_vertices
    rw [hvert] at this
    exact this
  · intro d hP hd z hz
    refine (P.marks_finish_perm _).symm.subset ((marks_juxt_perm _ _).symm.subset ?_)
    rw [hchords]
    exact List.mem_append_right _ (List.mem_map_of_mem hz)
  · intro d hP hd z hz
    have hz' := hmarks.subset hz
    rcases mark_cases z with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
    · exact ⟨c, rfl, Or.inl (hT.1.chord_lt hz' rfl)⟩
    · exact ⟨c, rfl, Or.inl (hT.1.chord_lt hz' rfl)⟩
    · exact absurd rfl (hT.ne_wen hz')
  · intro d hP hd f f' h1 h2
    rw [← Closing.finish_bindMarks]
    refine congrArg P.finish ?_
    refine ((congrArg (fun X => juxt X (d.bindMarks f)) ?_).trans
      (juxt_bindMarks A d f' (fun z => [z]) f (fun z hz => h2 z hz) ?_))
    · rw [bindMarks_eq_reword, reword_congr (ψ := id) fun w _ => List.flatMap_singleton' w]
      simp [reword]
    · intro z hz
      rw [hchords]
      exact h1 z hz
  · intro d d' hP hd hd' hr
    exact cls_relisted (P.relisted_finish (relisted_juxt (relisted_refl A) hr)
      (hJ d hP hd.1.1 hd.2.1).ready)
  · intro d hP hd v l hv
    obtain ⟨k1, k2, -⟩ := (hJ d hP hd.1.1 hd.2.1).leg (v + T.vertices.length) l (by
      rw [hvert]; omega)
    have e := Closing.isOut_finish (hJ d hP hd.1.1 hd.2.1).ready k2
    rw [k1] at e
    rw [e, Bool.eq_iff_iff, isOut_iff, isOut_iff, stops_juxt, List.mem_append, hvert]
    rw [or_iff_right (hA d hP v l hv).2,
      show End.leg (v + T.vertices.length) l =
        End.map (· + A.ends) (· + T.vertices.length) (· + A.caps) (End.leg v l) from rfl,
      List.mem_map_of_injective (shift_injective _ _ _)]
  · intro d hP hd m hm v l hv
    have hP₀ : sh (d.bindMarks (rmF m)) := hsh d _ hP (sameShape_bindMarks _ d)
    have hS₀ : (d.bindMarks (rmF m)).HasSkeleton := by
      show (d.bindMarks (rmF m)).strandEnds.Perm _
      rw [strandEnds_bindMarks]
      exact hd.1.1
    have hJ₀ := hJ _ hP₀ hS₀ hd.2.1
    obtain ⟨k1, k2, k3⟩ := hJ₀.leg (v + T.vertices.length) l (by
      rw [hvert, show (d.bindMarks (rmF m)).vertices = d.vertices from rfl]; omega)
    have e : juxt A (Diagram.insertAt (End.leg v l) m (d.bindMarks (rmF m))) =
        Diagram.insertAt (End.leg (v + T.vertices.length) l)
          (Mark.map (· + T.chords.length) m) (juxt A (d.bindMarks (rmF m))) := by
      rw [← Context.put_ofLeft, ← Context.put_ofLeft, Context.put_insertAt]
      · rw [show (Context.ofLeft A).mapEnd (End.leg v l) =
            End.leg (v + A.vertices.length) l from rfl, hvert,
          show (Context.ofLeft A).mapMark m = Mark.map (· + A.chords.length) m from rfl, hchords]
      · intro s hs
        have hs' : s ∈ A.strands := by simpa [Context.ofLeft] using hs
        rw [show (Context.ofLeft A).mapEnd (End.leg v l) =
            End.leg (v + A.vertices.length) l from rfl, hvert]
        exact ⟨fun h => (hA d hP v l hv).1 (List.mem_map.2 ⟨s, hs', h⟩),
          fun h => (hA d hP v l hv).2 (List.mem_map.2 ⟨s, hs', h⟩)⟩
    rw [e, Closing.finish_insertAt hJ₀.ready k2 k3, k1]

/-! ### The cuts -/

/-- The diagram with the edge at the end `ε` cut at its start: a piece without marks from its
start to `x`, and a piece with its marks from `y` to its stop. -/
def cutEdge (x y ε : End) (T : Diagram Unit) : Diagram Unit :=
  match T.strandAt ε with
  | none => T
  | some s => T.setStrands ((s.1, [], x) :: (y, s.2.1, s.2.2) :: T.strands.erase s)

/-- The diagram with the closed component number `k` cut at the start of its word: it becomes
an edge from `y` to `x`. -/
def cutLoop (x y : End) (k : ℕ) (T : Diagram Unit) : Diagram Unit :=
  (T.setStrands ((y, T.loops.getD k [], x) :: T.strands)).setLoops (T.loops.eraseIdx k)

/-- The diagram with an edge cut is a cut of the diagram. -/
theorem isCut_cutEdge {T : Diagram Unit} {ε : End} (h : (T.strandAt ε).isSome) (x y : End) :
    IsCut x y T (cutEdge x y ε T) := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 h
  have hsm := (strandAt_some hs).1
  have hp := List.perm_cons_erase hsm
  unfold cutEdge
  rw [hs]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · unfold Diagram.marks Diagram.words
    simp only [setStrands, strands_mk, loops_mk, List.map_cons, List.flatten_append,
      List.flatten_cons, List.nil_append]
    refine List.Perm.append_right _ ?_
    exact List.Perm.trans (List.Perm.of_eq (by simp)) (hp.map fun t : Strand => t.2.1).flatten.symm
  · show List.Perm _ (y :: T.strands.map fun t => t.1)
    simp only [Diagram.starts, setStrands, strands_mk, List.map_cons]
    exact (List.Perm.swap y s.1 _).trans ((hp.map fun t : Strand => t.1).symm.cons y)
  · show List.Perm _ (x :: T.strands.map fun t => t.2.2)
    simp only [Diagram.stops, setStrands, strands_mk, List.map_cons]
    exact (hp.map fun t : Strand => t.2.2).symm.cons x

/-- The diagram with a closed component cut is a cut of the diagram. -/
theorem isCut_cutLoop {T : Diagram Unit} {k : ℕ} (hk : k < T.loops.length) (x y : End) :
    IsCut x y T (cutLoop x y k T) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, List.Perm.refl _, List.Perm.refl _⟩
  unfold cutLoop Diagram.marks Diagram.words
  simp only [setStrands, setLoops, strands_mk, loops_mk, List.map_cons, List.flatten_append,
    List.flatten_cons]
  have e : T.loops.Perm (T.loops.getD k [] :: T.loops.eraseIdx k) := by
    rw [List.getD_eq_getElem _ _ hk]
    exact (List.getElem_cons_eraseIdx_perm hk).symm
  refine List.Perm.trans ?_ ((e.flatten.symm).append_left _)
  rw [List.flatten_cons, List.append_assoc]
  exact List.perm_append_comm_assoc _ _ _

/-- The directions of the legs are those of the diagram before the cut. -/
theorem IsCut.isOut_leg {x y : End} {T A : Diagram Unit} (h : IsCut x y T A) {v : ℕ} {l : Leg}
    (hx : x ≠ End.leg v l) : A.isOut (End.leg v l) = T.isOut (End.leg v l) := by
  rw [Bool.eq_iff_iff, isOut_iff, isOut_iff, h.stops.mem_iff, List.mem_cons]
  exact or_iff_right (Ne.symm hx)

/-- Cutting an edge commutes with changes of the marks. -/
theorem cutEdge_bindMarks (x y ε : End) (T : Diagram Unit) (f : Mark → List Mark) :
    cutEdge x y ε (T.bindMarks f) = (cutEdge x y ε T).bindMarks f := by
  unfold cutEdge
  have e : (T.bindMarks f).strandAt ε =
      (T.strandAt ε).map fun s : Strand => (s.1, s.2.1.flatMap f, s.2.2) := by
    rw [bindMarks_eq_reword, strandAt_reword]
  rw [e]
  cases hs : T.strandAt ε with
  | none => rfl
  | some s =>
    have he : ((T.strands.erase s).map fun t : Strand => (t.1, t.2.1.flatMap f, t.2.2)) =
        (T.strands.map fun t : Strand => (t.1, t.2.1.flatMap f, t.2.2)).erase
          (s.1, s.2.1.flatMap f, s.2.2) :=
      map_erase_of_find? (fun t : Strand => (t.1, t.2.1.flatMap f, t.2.2))
        (fun t : Strand => decide (t.1 = ε ∨ t.2.2 = ε)) T.strands s hs
    simp only [Option.map_some, Diagram.bindMarks, setStrands, setLoops, strands_mk, loops_mk,
      ends_mk, vertices_mk, caps_mk, chords_mk, List.map_cons, List.flatMap_nil]
    rw [he]

/-- Cutting a closed component commutes with changes of the marks. -/
theorem cutLoop_bindMarks (x y : End) (k : ℕ) (T : Diagram Unit) (f : Mark → List Mark) :
    cutLoop x y k (T.bindMarks f) = (cutLoop x y k T).bindMarks f := by
  have e : (T.loops.map fun w => w.flatMap f).getD k [] = (T.loops.getD k []).flatMap f := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases T.loops[k]? <;> rfl
  simp only [cutLoop, Diagram.bindMarks, setStrands, setLoops, strands_mk, loops_mk, ends_mk,
    vertices_mk, caps_mk, chords_mk, List.map_cons]
  rw [e, List.eraseIdx_map]

/-- A mark put at a leg of a diagram whose edge at `ε` is cut: it stays there, or, at the start
of the cut edge, it comes first on the piece from `y`, while putting it there in the cut
diagram puts it last on the piece to `x`. -/
theorem cutEdge_insertAt {T : Diagram Unit} (hT : T.HasSkeleton) {x y ε : End}
    (hy : y ∉ T.starts) (hx : x ∉ T.stops) {e : End} (hex : e ≠ x) (hey : e ≠ y) (m : Mark) :
    cutEdge x y ε (Diagram.insertAt e m T) = Diagram.insertAt e m (cutEdge x y ε T) ∨
      (cutEdge x y ε (Diagram.insertAt e m T) = prependAt y m (cutEdge x y ε T) ∧
        Diagram.insertAt e m (cutEdge x y ε T) = appendAt x m (cutEdge x y ε T)) := by
  let F : Strand → Strand := fun t =>
    if t.1 = e then (t.1, m :: t.2.1, t.2.2)
    else if t.2.2 = e then (t.1, t.2.1 ++ [m], t.2.2) else t
  have hF : ∀ t, (F t).1 = t.1 ∧ (F t).2.2 = t.2.2 := fun t => by
    simp only [F]
    split_ifs <;> exact ⟨rfl, rfl⟩
  have hA : (Diagram.insertAt e m T).strandAt ε = (T.strandAt ε).map F := by
    unfold Diagram.strandAt Diagram.insertAt
    simp only [setStrands, strands_mk, List.find?_map]
    congr 1
    refine congrArg (fun p => T.strands.find? p) (funext fun t => ?_)
    simp only [Function.comp_apply]
    rw [show (if t.1 = e then (t.1, m :: t.2.1, t.2.2)
      else if t.2.2 = e then (t.1, t.2.1 ++ [m], t.2.2) else t) = F t from rfl, (hF t).1, (hF t).2]
  cases hs : T.strandAt ε with
  | none =>
    refine Or.inl ?_
    unfold cutEdge
    rw [hA, hs]
    rfl
  | some s =>
    obtain ⟨hsm, hsε⟩ := strandAt_some hs
    have he : ((T.strands.erase s).map F) = (T.strands.map F).erase (F s) :=
      map_erase_of_find? F (fun t : Strand => decide (t.1 = ε ∨ t.2.2 = ε)) T.strands s (by
        have e' : (fun t => decide ((F t).1 = ε ∨ (F t).2.2 = ε)) =
            fun t : Strand => decide (t.1 = ε ∨ t.2.2 = ε) :=
          funext fun t => by rw [(hF t).1, (hF t).2]
        rw [e']
        exact hs)
    have hcut : cutEdge x y ε (Diagram.insertAt e m T) =
        T.setStrands (((F s).1, [], x) :: (y, (F s).2.1, (F s).2.2) ::
          (T.strands.erase s).map F) := by
      unfold cutEdge
      rw [hA, hs, he]
      rfl
    have hins : Diagram.insertAt e m (cutEdge x y ε T) =
        T.setStrands (F (s.1, [], x) :: F (y, s.2.1, s.2.2) :: (T.strands.erase s).map F) := by
      unfold cutEdge
      rw [hs]
      rfl
    by_cases hse : s.1 = e
    · have hnd := HasSkeleton.nodup_strandEnds hT
      have hrest : ∀ t ∈ T.strands.erase s, t.1 ≠ e ∧ t.2.2 ≠ e := by
        intro t ht
        have hts : t ≠ s :=
          ((List.Nodup.mem_erase_iff (List.Nodup.of_map _ hT.nodup_starts)).1 ht).1
        constructor <;> intro h <;>
          exact hts (eq_of_common_end hnd (List.mem_of_mem_erase ht) hsm
            (by first | exact Or.inl h | exact Or.inr h) (Or.inl hse))
      have hst : s.2.2 ≠ e := fun h =>
        hT.not_mem_stops (List.mem_map.2 ⟨s, hsm, hse⟩) (List.mem_map.2 ⟨s, hsm, h⟩)
      refine Or.inr ⟨?_, ?_⟩
      · rw [hcut, (hF s).1, (hF s).2]
        unfold prependAt cutEdge
        rw [hs]
        show T.setStrands _ = T.setStrands _
        refine congrArg T.setStrands ?_
        simp only [setStrands, strands_mk, List.map_cons, if_true, F, if_pos hse]
        refine congrArg₂ List.cons ?_ (congrArg₂ List.cons rfl ?_)
        · rw [if_neg fun h : s.1 = y => hy (h ▸ List.mem_map.2 ⟨s, hsm, rfl⟩)]
        · refine List.map_congr_left fun t ht => ?_
          rw [if_neg (hrest t ht).1, if_neg (hrest t ht).2,
            if_neg fun h => hy (List.mem_map.2 ⟨t, List.mem_of_mem_erase ht, h⟩)]
      · rw [hins]
        unfold appendAt cutEdge
        rw [hs]
        show T.setStrands _ = T.setStrands _
        refine congrArg T.setStrands ?_
        simp only [setStrands, strands_mk, List.map_cons, F, if_pos hse, if_true,
          if_neg (Ne.symm hey), if_neg hst]
        refine congrArg₂ List.cons rfl (congrArg₂ List.cons ?_ ?_)
        · rw [if_neg fun h : s.2.2 = x => hx (h ▸ List.mem_map.2 ⟨s, hsm, rfl⟩)]
        · refine List.map_congr_left fun t ht => ?_
          rw [if_neg (hrest t ht).1, if_neg (hrest t ht).2,
            if_neg fun h => hx (List.mem_map.2 ⟨t, List.mem_of_mem_erase ht, h⟩)]
    · refine Or.inl ?_
      rw [hcut, hins, (hF s).1, (hF s).2]
      refine congrArg T.setStrands (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ rfl))
      · simp [F, hse, Ne.symm hex]
      · simp only [F, if_neg hse, if_neg (Ne.symm hey)]
        split_ifs <;> rfl

/-- A mark put at a leg of a diagram with a closed component cut stays there. -/
theorem cutLoop_insertAt {x y e : End} (hx : e ≠ x) (hy : e ≠ y) (k : ℕ) (T : Diagram Unit)
    (m : Mark) :
    cutLoop x y k (Diagram.insertAt e m T) = Diagram.insertAt e m (cutLoop x y k T) := by
  simp [cutLoop, Diagram.insertAt, setStrands, setLoops, Ne.symm hx, Ne.symm hy]

end WFoamB.ChordRel
