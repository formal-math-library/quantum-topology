import Canon.Lemmas.WFoam.ChordRel.Binary

/-!
# A chord diagram may be put anywhere into an edge

The insertion and the stick-on of chord diagrams act at the start of an edge. Modulo 4T and VI
the place does not matter: the chord ends of the edge can be moved past it one after the other.

## Main results

* `WFoamB.ChordRel.insertAfter_sub_mem`: the insertion after any number of chord ends of the edge.
* `WFoamB.ChordRel.stickAfter_sub_mem`: the stick-on after any number of chord ends of the edge.
-/

namespace WFoamB.ChordRel

open Diagram SKTG ArrowFlow ArrowOp ChordSpace

variable {K : Type*} [Field K] {P : Closing} {x y : End} {T b : Diagram Unit}

/-- Changes of the marks keep a cut. -/
theorem IsCut.bindMarks {A : Diagram Unit} (h : IsCut x y T A) (f : Mark → List Mark) :
    IsCut x y (T.bindMarks f) (A.bindMarks f) where
  ends := h.ends
  vertices := h.vertices
  caps := h.caps
  chords := h.chords
  marks := by
    rw [marks_bindMarks, marks_bindMarks]
    exact h.marks.flatMap_right _
  starts := by
    simpa [Diagram.starts, Diagram.bindMarks, setStrands, setLoops, Function.comp_def]
      using h.starts
  stops := by
    simpa [Diagram.stops, Diagram.bindMarks, setStrands, setLoops, Function.comp_def]
      using h.stops

/-- The diagram `T` with the edge from `e` to `e'` cut between the chord ends `u` and `v` on it:
it stops at `x` and starts again at `y`. The other edges are `R`. -/
def cutBetween (x y e e' : End) (R : List Strand) (T : Diagram Unit) (u v : List Mark) :
    Diagram Unit :=
  T.setStrands ((e, u, x) :: (y, v, e') :: R)

theorem isCut_cutBetween {e e' : End} {R : List Strand} {u v : List Mark}
    (h : T.strands.Perm ((e, u ++ v, e') :: R)) (x y : End) :
    IsCut x y T (cutBetween x y e e' R T u v) where
  ends := rfl
  vertices := rfl
  caps := rfl
  chords := rfl
  marks := by
    unfold Diagram.marks Diagram.words
    rw [List.flatten_append, List.flatten_append]
    refine List.Perm.append_right _ ?_
    refine List.Perm.trans ?_ (h.map fun s : Strand => s.2.1).flatten.symm
    simp [cutBetween, setStrands]
  starts := by
    refine List.Perm.trans ?_ ((h.map fun s : Strand => s.1).symm.cons y)
    simpa [cutBetween, setStrands, Diagram.starts] using List.Perm.swap _ _ _
  stops := by
    refine List.Perm.trans ?_ ((h.map fun s : Strand => s.2.2).symm.cons x)
    simp [cutBetween, setStrands, Diagram.stops]

/-- One chord end of the edge passes the place where it is cut. -/
theorem cls_cutBetween_step (hT : IsChordDiagram T) (hb : IsChordDiagram b)
    (hS : Site K P x y T.ends T.vertices b) {e e' : End} {R : List Strand} {u v : List Mark}
    {z : Mark} (h : T.strands.Perm ((e, u ++ z :: v, e') :: R)) :
    cls K (P.finish (juxt (cutBetween x y e e' R T u (z :: v)) b)) =
      cls K (P.finish (juxt (cutBetween x y e e' R T (u ++ [z]) v) b)) := by
  set A := cutBetween x y e e' R T u (z :: v) with hA
  have hcut : IsCut x y T A := isCut_cutBetween h x y
  have hcut₀ := hcut.bindMarks (rmF z)
  have hJ := hS.joins T _ hT.1.1 hT.2.1 rfl rfl hcut
  have hQ := hJ.isChordDiagram hT hcut.marks hcut.chords hcut.caps hb (hS.ends hT.2.2.2)
  have hs₀ : (T.bindMarks (rmF z)).HasSkeleton := by
    show (T.bindMarks (rmF z)).strandEnds.Perm _
    rw [strandEnds_bindMarks]
    exact hT.1.1
  have hmarks : T.marks.Perm (u ++ z :: v ++ ((R.map fun s : Strand => s.2.1).flatten ++
      T.loops.flatten)) := by
    unfold Diagram.marks Diagram.words
    rw [List.flatten_append, ← List.append_assoc]
    exact ((h.map fun s : Strand => s.2.1).flatten.trans (by simp)).append_right _
  have hzm : z ∈ T.marks := hmarks.symm.subset (by simp)
  have hcount := (ArrowFlow.count_marks_of_valid hT.1 (hT.ne_wen hzm) hzm).le
  rw [hmarks.count_eq] at hcount
  simp only [List.count_append, List.count_cons_self] at hcount
  have hu : z ∉ u := fun hz => by have := List.count_pos_iff.2 hz; omega
  have hv : z ∉ v := fun hz => by have := List.count_pos_iff.2 hz; omega
  have hR : ∀ s ∈ R, z ∉ s.2.1 := fun s hs hz => by
    have := List.count_pos_iff.2 (List.mem_flatten.2 ⟨_, List.mem_map_of_mem
      (f := fun s : Strand => s.2.1) hs, hz⟩)
    omega
  have hL : ∀ w ∈ T.loops, z ∉ w := fun w hw hz => by
    have := List.count_pos_iff.2 (List.mem_flatten.2 ⟨_, hw, hz⟩)
    omega
  have hfix : ∀ w : List Mark, z ∉ w → w.flatMap (rmF z) = w := fun w hw => by
    rw [flatMap_rmF, List.filter_eq_self.2 fun t ht => by
      simpa using fun e : t = z => hw (e ▸ ht)]
  -- the cut diagram without the chord end
  have hA₀ : A.bindMarks (rmF z) = cutBetween x y e e' R T u v := by
    have h1 : R.map (fun s : Strand => (s.1, s.2.1.flatMap (rmF z), s.2.2)) = R :=
      (List.map_congr_left fun s hs => by rw [hfix _ (hR s hs)]).trans (List.map_id' _)
    have h2 : T.loops.map (fun w => w.flatMap (rmF z)) = T.loops :=
      (List.map_congr_left fun w hw => hfix w (hL w hw)).trans (List.map_id' _)
    simp only [hA, cutBetween, Diagram.bindMarks, setStrands, setLoops, strands_mk, loops_mk,
      ends_mk, vertices_mk, caps_mk, chords_mk, List.map_cons, h1, h2, List.flatMap_cons,
      rmF_self, List.nil_append, hfix u hu, hfix v hv]
  have hfr := hS.fresh T hT.1.1 hT.2.1 rfl rfl
  have hRy : ∀ s ∈ R, s.1 ≠ y := fun s hs e => hfr.2 (e ▸ mem_strandEnds_of_mem_starts
    (List.mem_map_of_mem (f := fun s : Strand => s.1) (h.symm.subset (List.mem_cons_of_mem _ hs))))
  have hRx : ∀ s ∈ R, s.2.2 ≠ x := fun s hs e => hfr.1 (e ▸ mem_strandEnds_of_mem_stops
    (List.mem_map_of_mem (f := fun s : Strand => s.2.2)
      (h.symm.subset (List.mem_cons_of_mem _ hs))))
  have hey : e ≠ y := fun e => hfr.2 (e ▸ mem_strandEnds_of_mem_starts
    (List.mem_map_of_mem (f := fun s : Strand => s.1) (h.symm.subset List.mem_cons_self)))
  have hex : e' ≠ x := fun e => hfr.1 (e ▸ mem_strandEnds_of_mem_stops
    (List.mem_map_of_mem (f := fun s : Strand => s.2.2) (h.symm.subset List.mem_cons_self)))
  have hpre : prependAt y z (cutBetween x y e e' R T u v) = A := by
    have h1 : R.map (fun s : Strand => if s.1 = y then (s.1, z :: s.2.1, s.2.2) else s) = R :=
      (List.map_congr_left fun s hs => if_neg (hRy s hs)).trans (List.map_id' _)
    simp only [hA, cutBetween, prependAt, setStrands, strands_mk, List.map_cons, h1, if_neg hey,
      if_true, ends_mk, vertices_mk, caps_mk, chords_mk, loops_mk]
  have happ : appendAt x z (cutBetween x y e e' R T u v) =
      cutBetween x y e e' R T (u ++ [z]) v := by
    have h1 : R.map (fun s : Strand => if s.2.2 = x then (s.1, s.2.1 ++ [z], s.2.2) else s) = R :=
      (List.map_congr_left fun s hs => if_neg (hRx s hs)).trans (List.map_id' _)
    simp only [cutBetween, appendAt, setStrands, strands_mk, List.map_cons, h1, if_neg hex,
      if_true, ends_mk, vertices_mk, caps_mk, chords_mk, loops_mk]
  have hmb : ∀ w ∈ b.marks, Mark.map (· + (A.bindMarks (rmF z)).chords.length) w ≠ z := by
    intro w hw he
    rw [← he] at hzm
    rcases mark_cases w with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
    · have := hT.1.chord_lt hzm (c := c + (A.bindMarks (rmF z)).chords.length) rfl
      rw [hcut₀.chords] at this
      simp [Diagram.bindMarks] at this
    · have := hT.1.chord_lt hzm (c := c + (A.bindMarks (rmF z)).chords.length) rfl
      rw [hcut₀.chords] at this
      simp [Diagram.bindMarks] at this
    · exact absurd rfl (hb.ne_wen hw)
  have hQC : (P.finish (juxt A b)).bindMarks (rmF z) = P.finish (juxt (A.bindMarks (rmF z)) b) := by
    rw [← Closing.finish_bindMarks]
    refine congrArg P.finish ?_
    refine (juxt_bindMarks A b (rmF z) (rmF z) (fun w => [w]) (fun _ _ => rfl)
      fun w hw => ?_).symm.trans (congrArg (juxt _) ?_)
    · exact rmF_of_ne (hmb w hw)
    · rw [bindMarks_eq_reword, reword_congr (ψ := id) fun w _ => List.flatMap_singleton' w]
      simp [reword]
  have hsl := hS.slide _ _ _ z hs₀ hT.2.1 rfl rfl hcut₀ hQ
    ((P.marks_finish_perm _).symm.subset ((marks_juxt_perm _ _).symm.subset
      (List.mem_append_left _ (hcut.marks.symm.subset hzm)))) hmb hQC
  rw [hA₀] at hsl
  have hc : (cutBetween x y e e' R T u v).caps = 0 := hT.2.1
  rw [← hpre, ← happ, juxt_prependAt (by rw [hc]; exact hS.not_start),
    juxt_appendAt (by rw [hc]; exact hS.not_stop)]
  exact hsl

/-- Modulo the relations it does not matter after how many of its chord ends an edge is cut. -/
theorem cls_cutBetween (hT : IsChordDiagram T) (hb : IsChordDiagram b)
    (hS : Site K P x y T.ends T.vertices b) {e e' : End} {R : List Strand} {w : List Mark}
    (h : T.strands.Perm ((e, w, e') :: R)) (m : ℕ) :
    cls K (P.finish (juxt (cutBetween x y e e' R T (w.take m) (w.drop m)) b)) =
      cls K (P.finish (juxt (cutBetween x y e e' R T [] w) b)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← ih]
    rcases lt_or_ge m w.length with hm | hm
    · rw [List.take_succ_eq_append_getElem hm, List.drop_eq_getElem_cons hm]
      refine (cls_cutBetween_step hT hb hS ?_).symm
      rwa [← List.drop_eq_getElem_cons hm, List.take_append_drop]
    · rw [List.take_of_length_le hm, List.take_of_length_le (by omega),
        List.drop_eq_nil_of_le hm, List.drop_eq_nil_of_le (by omega)]

/-- The tangle `S` with two ends inserted into the edge `s` of `T` after the first `m` chord ends
of this edge. -/
def insertAfter (s : Strand) (m : ℕ) (T S : Diagram Unit) : Diagram Unit :=
  let i : ℕ := if S.isOut (End.tangle 0) then 1 else 0
  (fuse (End.tangle (T.ends + (1 - i))) (fuse (End.tangle (T.ends + i))
    ((juxt T S).setStrands ((s.1, s.2.1.take m, End.tangle (T.ends + i)) ::
      (End.tangle (T.ends + (1 - i)), s.2.1.drop m, s.2.2) ::
        (juxt T S).strands.erase s)))).setEnds T.ends

/-- The insertion after some chord ends, as a closed cut. -/
theorem insertAfter_eq {S : Diagram Unit} {s : Strand} (hs : s ∈ T.strands) (m : ℕ) {i : ℕ}
    (hi : i = if S.isOut (End.tangle 0) then 1 else 0) :
    insertAfter s m T S = (insertClosing T.ends (T.vertices ++ S.vertices) i (1 - i)).finish
      (juxt (cutBetween (End.tangle (T.ends + i)) (End.tangle (T.ends + (1 - i))) s.1 s.2.2
        (T.strands.erase s) T (s.2.1.take m) (s.2.1.drop m)) S) := by
  unfold insertAfter
  rw [← hi]
  have e : (juxt T S).strands.erase s =
      T.strands.erase s ++ S.strands.map (shiftStrand T) := List.erase_append_left _ hs
  rw [e]
  set C : Diagram Unit := mk (T.ends + S.ends) (T.vertices ++ S.vertices) (T.caps + S.caps)
    ((s.1, s.2.1.take m, End.tangle (T.ends + i)) ::
      (End.tangle (T.ends + (1 - i)), s.2.1.drop m, s.2.2) ::
      (T.strands.erase s ++ S.strands.map (shiftStrand T))) (juxt T S).loops (juxt T S).chords
  show (Diagram.fuse _ (Diagram.fuse _ C)).setEnds T.ends =
    (((Diagram.fuse _ (Diagram.fuse _ C)).mapEnds id).setVertices
      (T.vertices ++ S.vertices)).setEnds T.ends
  have hv : ∀ a c, (Diagram.fuse a (Diagram.fuse c C)).vertices = T.vertices ++ S.vertices :=
    fun a c => by rw [vertices_fuse, vertices_fuse]; rfl
  simp [Diagram.mapEnds, setVertices, setStrands, setEnds, hv]

/-- A chord diagram may be inserted anywhere into an edge: the insertion after any number `m` of
chord ends of the edge agrees with the insertion modulo 4T and VI. -/
theorem insertAfter_sub_mem {S : Diagram Unit} (hT : IsChordDiagram T) (hS : IsChordDiagram S)
    (h : Insertable S) {ε : End} {s : Strand} (hs : T.strandAt ε = some s) (m : ℕ) :
    chordSum K [(1, insertAfter s m T S)] - chordSum K [(1, SKTG.insert ε T S)] ∈ ChordRel K := by
  refine (Submodule.Quotient.eq _).1 (?_ : cls K _ = cls K _)
  have hm := (strandAt_some hs).1
  have h0 : SKTG.insert ε T S = insertAfter s 0 T S := by
    unfold SKTG.insert insertAfter
    rw [hs]
    exact if_pos h
  have hp : T.strands.Perm ((s.1, s.2.1, s.2.2) :: T.strands.erase s) := List.perm_cons_erase hm
  rw [h0, insertAfter_eq hm m rfl, insertAfter_eq hm 0 rfl]
  exact cls_cutBetween hT hS (site_insert hS h T.ends T.vertices rfl) hp m

/-- The tangle `S` with one end stuck onto the edge `s` of `T`, at a new vertex of sign `sg` after
the first `m` chord ends of this edge. -/
def stickAfter (s : Strand) (m : ℕ) (sg : Bool) (T S : Diagram Unit) : Diagram Unit :=
  let nv : ℕ := T.vertices.length + S.vertices.length
  Diagram.mk T.ends ((juxt T S).vertices ++ [sg]) (juxt T S).caps
    ((s.1, s.2.1.take m, End.leg nv (if sg then 1 else 0)) ::
      (End.leg nv (if sg then 0 else 2), s.2.1.drop m, s.2.2) ::
        (((juxt T S).mapEnds fun x => if x = End.tangle T.ends then
          End.leg nv (if sg then 2 else 1) else x).strands.erase s))
    (juxt T S).loops (juxt T S).chords

/-- The stick-on after some chord ends, as a closed cut. -/
theorem stickAfter_eq {S : Diagram Unit} (hT : T.HasSkeleton) {s : Strand} (hs : s ∈ T.strands)
    (m : ℕ) (sg : Bool) :
    stickAfter s m sg T S =
      (stickClosing T.ends (T.vertices.length + S.vertices.length) (if sg then 2 else 1)
          (T.vertices ++ S.vertices ++ [sg])).finish
        (juxt (cutBetween (End.leg (T.vertices.length + S.vertices.length) (if sg then 1 else 0))
          (End.leg (T.vertices.length + S.vertices.length) (if sg then 0 else 2)) s.1 s.2.2
          (T.strands.erase s) T (s.2.1.take m) (s.2.1.drop m)) S) := by
  have hfix := map_stick_ren hT (T.vertices.length + S.vertices.length) (if sg then 2 else 1)
  have hne : ∀ t ∈ T.strands, t.1 ≠ End.tangle T.ends ∧ t.2.2 ≠ End.tangle T.ends := fun t ht => by
    constructor <;> intro h' <;>
      · have := tangle_lt_of_mem (hT.subset (List.mem_flatMap.2 ⟨t, ht, by
          rw [← h']; simp⟩ : End.tangle T.ends ∈ T.strandEnds))
        omega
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
    rw [List.map_append, hfix, List.erase_append_left _ hs, List.map_append]
    congr 1
    refine ((List.map_congr_left fun t ht => ?_).trans (List.map_id' _)).symm
    have := hne t (List.mem_of_mem_erase ht)
    simp [this.1, this.2]
  unfold stickAfter
  dsimp only
  rw [e]
  simp [Closing.finish, stickClosing, cutBetween, Diagram.mapEnds, setVertices, setStrands,
    setEnds, juxt, leg_ne_tangle, (hne s hs).1, (hne s hs).2, shiftStrand, Function.comp_def]
  rfl

/-- A chord diagram may be stuck on anywhere along an edge: the stick-on after any number `m` of
chord ends of the edge agrees with the stick-on modulo 4T and VI. -/
theorem stickAfter_sub_mem {S : Diagram Unit} (hT : IsChordDiagram T) (hS : IsChordDiagram S)
    (h : S.ends = 1) {ε : End} {s : Strand} (hs : T.strandAt ε = some s) (m : ℕ) (sg : Bool) :
    chordSum K [(1, stickAfter s m sg T S)] - chordSum K [(1, SKTG.stick ε sg T S)] ∈
      ChordRel K := by
  refine (Submodule.Quotient.eq _).1 (?_ : cls K _ = cls K _)
  have hm := (strandAt_some hs).1
  have h0 : SKTG.stick ε sg T S = stickAfter s 0 sg T S := by
    unfold SKTG.stick stickAfter
    rw [hs]
    exact if_pos h
  have hp : T.strands.Perm ((s.1, s.2.1, s.2.2) :: T.strands.erase s) := List.perm_cons_erase hm
  rw [h0, stickAfter_eq hT.1.1 hm m sg, stickAfter_eq hT.1.1 hm 0 sg]
  exact cls_cutBetween hT hS (site_stick hS h T.ends T.vertices sg (stick_legs sg)) hp m

end WFoamB.ChordRel
