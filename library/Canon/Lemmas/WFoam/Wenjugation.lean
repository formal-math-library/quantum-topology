import Canon.Lemmas.WFoam.Valid
import Mathlib.Tactic

/-!
# Wenjugation and the relations of w-tangled foams

Wenjugation of a foam diagram (`WFoamB.wenjugate`: every crossing changes its sign and every
vertex its type) is an involution that commutes with the operations on marks and chords, with
the fourth Reidemeister move, with the disjoint union, the action of a wiring diagram, the
orientation switch and the deletion of a long strand, and on valid diagrams with the unzips
(`WFoamB.wenjugate_unzipAt`). It carries the relations of orientable w-tangled foams and of
w-tangled foams to relations (`WFoamB.ORel.wenjugate`, `WFoamB.WRel.wenjugate`), hence congruent
diagrams of w-tangled foams to congruent diagrams (`WFoamB.Cong.wenjugate`). So the congruence
of orientable w-tangled foams, which has wenjugation among its operations, is contained in
the congruence of w-tangled foams (`WFoamB.Cong.of_orientable`), also on skeleta
(`WFoamB.Cong.skeleton_of_orientable`), and a diagram of an orientable w-tangled foam is
congruent to a diagram of a w-tangled foam (`WFoamB.Generated.exists_cong_of_orientable`).
-/

namespace WFoamB

open Diagram

variable {d d' : Diagram Bool}

theorem wenjugate_insertAt (ε : End) (x : Mark) (d : Diagram Bool) :
    wenjugate (insertAt ε x d) = insertAt ε x (wenjugate d) := rfl

theorem wenjugate_setChords (cs : List Bool) (d : Diagram Bool) :
    wenjugate (d.setChords cs) = (wenjugate d).setChords (cs.map not) := rfl

theorem sgn_wenjugate {c : ℕ} (hc : c ∈ crossings d) : sgn (wenjugate d) c = !sgn d c := by
  have h : c < d.chords.length := List.mem_range.1 hc
  change (d.chords.map not).getD c true = !d.chords.getD c true
  simp [List.getD_eq_getElem?_getD, h]

theorem wenjugate_compact (d : Diagram Bool) : wenjugate (compact d) = compact (wenjugate d) := by
  unfold compact
  change wenjugate ((d.mapMarks _).setChords _) = ((wenjugate d).mapMarks _).setChords _
  simp only [wenjugate, setChords, setVertices, mapMarks, setStrands, setLoops, mk, strands,
    loops, ends, vertices, caps, chords, marks, words, List.length_map]
  congr 5
  rw [List.zipIdx_map, List.filter_map, List.map_map, List.map_map]
  rfl

theorem wenjugate_removeChords (cs : List ℕ) (d : Diagram Bool) :
    wenjugate (removeChords cs d) = removeChords cs (wenjugate d) := by
  unfold removeChords
  rw [wenjugate_compact]
  rfl

theorem wenjugate_swapChords (a b : ℕ) (d : Diagram Bool) :
    wenjugate (d.swapChords a b) = (wenjugate d).swapChords a b := by
  unfold swapChords
  simp only [wenjugate, setChords, setVertices, mapMarks, setStrands, setLoops, mk, strands,
    loops, ends, vertices, caps, chords, List.length_map]
  congr 5
  rw [List.map_filterMap]
  refine List.filterMap_congr fun i _ => ?_
  simp [List.getElem?_map]

theorem wenjugate_modifyChord (c : ℕ) (d : Diagram Bool) :
    wenjugate (d.modifyChord not c) = (wenjugate d).modifyChord not c := by
  simp only [wenjugate, modifyChord, setChords, setVertices, mk, strands,
    loops, ends, vertices, caps, chords]
  congr 5
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_modify]
  split_ifs <;> rfl

theorem wenjugate_moveR4 (up : Bool) {v c : ℕ} (hv : v < d.vertices.length)
    (hc : c ∈ crossings d) : wenjugate (moveR4 up v c d) = moveR4 up v c (wenjugate d) := by
  have hs := sgn_wenjugate hc
  have ht : (wenjugate d).vertices.getD v true = !d.vertices.getD v true := by
    change (d.vertices.map not).getD v true = _
    simp [List.getD_eq_getElem?_getD, hv]
  have hF : ∀ ε, (wenjugate d).strandFrom ε = d.strandFrom ε := fun _ => rfl
  have hb : ∀ g : Mark → List Mark, (wenjugate d).bindMarks g = wenjugate (d.bindMarks g) :=
    fun _ => rfl
  have hch : (wenjugate d).chords = d.chords.map not := rfl
  have hbool : ∀ s a t : Bool, (((!s) == a) == (!t)) = ((s == a) == t) := by decide
  have hite : ∀ (p : Prop) [Decidable p] (s : Bool),
      (if p then !s else !!s) = !(if p then s else !s) := by
    intro p _ s
    split_ifs <;> rfl
  unfold moveR4
  simp only [hs, ht, hF, hb, hch, ← wenjugate_insertAt, hbool, hite, List.length_map]
  rw [wenjugate_setChords]
  refine congrArg _ ?_
  simp [List.map_set]

/-- Wenjugation carries the relations of orientable w-tangled foams to relations. -/
theorem ORel.wenjugate (h : ORel d d') : ORel (wenjugate d) (wenjugate d') := by
  have hnot : ∀ x y : Bool, ((!x) = (!y)) ↔ x = y := by decide
  obtain ⟨hv, hv', h⟩ := h
  refine ⟨(valid_wenjugate d).2 hv, (valid_wenjugate d').2 hv', ?_⟩
  rcases h with h | h | h | h | h | h | h | h
  · exact Or.inl ⟨h.1, congrArg (List.map not) h.2.1, h.2.2.1,
      congrArg (List.map not) h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := h
    exact Or.inr (Or.inl ⟨a, by simpa [crossings, WFoamB.wenjugate] using ha,
      b, by simpa [crossings, WFoamB.wenjugate] using hb, wenjugate_swapChords a b d⟩)
  · obtain ⟨c, hc, hadj, rfl⟩ := h
    exact Or.inr (Or.inr (Or.inl ⟨c, by simpa [crossings, WFoamB.wenjugate] using hc, hadj, rfl⟩))
  · obtain ⟨a, ha, b, hb, hs, h1, h2, rfl⟩ := h
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨a, by simpa [crossings, WFoamB.wenjugate] using ha,
      b, by simpa [crossings, WFoamB.wenjugate] using hb, ?_, h1, h2,
      wenjugate_removeChords _ d⟩)))
    rw [sgn_wenjugate ha, sgn_wenjugate hb]
    simpa using hs
  · obtain ⟨a, ha, b, hb, c, hc, hac, h1, h2, h3, h4, h5, rfl⟩ := h
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a,
      by simpa [crossings, WFoamB.wenjugate] using ha, b,
      by simpa [crossings, WFoamB.wenjugate] using hb, c,
      by simpa [crossings, WFoamB.wenjugate] using hc, hac, h1, h2, h3, ?_, ?_, rfl⟩))))
    · rw [sgn_wenjugate ha, sgn_wenjugate hb]
      exact (hnot _ _).trans h4
    · rw [sgn_wenjugate hb, sgn_wenjugate hc]
      exact (hnot _ _).trans h5
  · obtain ⟨up, v, hv, c, hc, h1, rfl⟩ := h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨up, v,
      by simpa [WFoamB.wenjugate, setVertices, setChords] using hv, c,
      by simpa [crossings, WFoamB.wenjugate] using hc, h1,
      wenjugate_moveR4 up (List.mem_range.1 hv) hc⟩)))))
  · obtain ⟨a, ha, b, hb, h1, rfl⟩ := h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a,
      by simpa [crossings, WFoamB.wenjugate] using ha, b,
      by simpa [crossings, WFoamB.wenjugate] using hb, h1, rfl⟩))))))
  · obtain ⟨c, hc, k, hk, h1, rfl⟩ := h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c,
      by simpa [crossings, WFoamB.wenjugate] using hc, k, hk, h1,
      wenjugate_removeChords _ d⟩))))))

/-- Wenjugation carries the relations of w-tangled foams to relations. -/
theorem WRel.wenjugate (h : WRel d d') : WRel (wenjugate d) (wenjugate d') := by
  rcases h with h | ⟨hv, hv', h⟩
  · exact Or.inl h.wenjugate
  · refine Or.inr ⟨(valid_wenjugate d).2 hv, (valid_wenjugate d').2 hv', ?_⟩
    rcases h with h | h | h | h
    · obtain ⟨c, hc, rfl | ⟨h1, rfl⟩⟩ := h
      · exact Or.inl ⟨c, by simpa [crossings, WFoamB.wenjugate] using hc, Or.inl rfl⟩
      · exact Or.inl ⟨c, by simpa [crossings, WFoamB.wenjugate] using hc,
          Or.inr ⟨h1, wenjugate_modifyChord c _⟩⟩
    · obtain rfl := h
      exact Or.inr (Or.inl rfl)
    · obtain ⟨k, hk, h1, rfl⟩ := h
      exact Or.inr (Or.inr (Or.inl ⟨k, hk, h1, rfl⟩))
    · obtain ⟨v, hv, h0, h1, h2, rfl⟩ := h
      refine Or.inr (Or.inr (Or.inr ⟨v,
        by simpa [WFoamB.wenjugate, setVertices, setChords] using hv, h0, h1, h2, ?_⟩))
      change Diagram.mk _ (List.map not (d.vertices.modify v not)) _ _ _ _ =
        Diagram.mk _ ((d.vertices.map not).modify v not) _ _ _ _
      congr 1
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      simp only [List.getElem_map, List.getElem_modify]
      split_ifs <;> rfl

theorem wenjugate_wenjugate (d : Diagram Bool) : wenjugate (wenjugate d) = d := by
  obtain ⟨e, v, c, s, l, ch⟩ := d
  simp [wenjugate, setChords, setVertices, chords, vertices, mk, ends, caps, strands, loops,
    Function.comp_def]
  rfl

theorem wenjugate_injective : Function.Injective wenjugate :=
  Function.LeftInverse.injective wenjugate_wenjugate

theorem wenjugate_juxt (a b : Diagram Bool) :
    wenjugate (juxt a b) = juxt (wenjugate a) (wenjugate b) := by
  obtain ⟨e, v, c, s, l, ch⟩ := a
  obtain ⟨e', v', c', s', l', ch'⟩ := b
  simp [wenjugate, juxt, setChords, setVertices, chords, vertices, mk, ends, caps, strands, loops]
  rfl

theorem wenjugate_mapEnds (f : End → End) (d : Diagram Bool) :
    wenjugate (d.mapEnds f) = (wenjugate d).mapEnds f := rfl

theorem wenjugate_setEnds (n : ℕ) (d : Diagram Bool) :
    wenjugate (d.setEnds n) = (wenjugate d).setEnds n := rfl

theorem wenjugate_setStrands (ss : List Strand) (d : Diagram Bool) :
    wenjugate (d.setStrands ss) = (wenjugate d).setStrands ss := rfl

theorem wenjugate_setLoops (ls : List (List Mark)) (d : Diagram Bool) :
    wenjugate (d.setLoops ls) = (wenjugate d).setLoops ls := rfl

theorem wenjugate_fuse (ε : End) (d : Diagram Bool) :
    wenjugate (fuse ε d) = fuse ε (wenjugate d) := by
  unfold fuse
  change _ = match d.strandInto ε, d.strandFrom ε with
    | some x, some y =>
      if x = y then ((wenjugate d).setStrands (d.strands.erase x)).setLoops (x.2.1 :: d.loops)
      else (wenjugate d).setStrands ((x.1, x.2.1 ++ y.2.1, y.2.2) :: (d.strands.erase x).erase y)
    | some _, none => wenjugate d
    | none, _ => wenjugate d
  cases d.strandInto ε with
  | none => rfl
  | some x =>
    cases d.strandFrom ε with
    | none => rfl
    | some y =>
      dsimp only
      split_ifs <;> rfl

theorem wenjugate_contract (i j : ℕ) (d : Diagram Bool) :
    wenjugate (contract i j d) = contract i j (wenjugate d) := by
  unfold contract
  change _ = if i < d.ends ∧ j < d.ends ∧ i ≠ j ∧ d.isOut (End.tangle i) ≠ d.isOut (End.tangle j)
    then _ else _
  split_ifs
  · dsimp only
    rw [wenjugate_setEnds, wenjugate_mapEnds, wenjugate_fuse, wenjugate_mapEnds]
    rfl
  · rfl

theorem wenjugate_contractLast (n : ℕ) : ∀ (m : ℕ) (d : Diagram Bool),
    wenjugate (contractLast n m d) = contractLast n m (wenjugate d)
  | 0, _ => rfl
  | m + 1, d => by
    change wenjugate (contractLast n m (contract (n + m) (n + 2 * m + 1) d)) =
      contractLast n m (contract (n + m) (n + 2 * m + 1) (wenjugate d))
    rw [wenjugate_contractLast n m, wenjugate_contract]

theorem wenjugate_ofWiring {ins : List (List Bool)} {out : List Bool}
    (D : WiringDiagram ins out) : wenjugate (ofWiring D) = ofWiring D := rfl

theorem wenjugate_rewire {ins : List (List Bool)} {out : List Bool}
    (D : WiringDiagram ins out) (d : Diagram Bool) :
    wenjugate (rewire D d) = rewire D (wenjugate d) := by
  unfold rewire
  change _ = if d.boundary = ins.flatten then _ else _
  split_ifs
  · rw [wenjugate_contractLast, wenjugate_juxt, wenjugate_ofWiring]
  · rfl

theorem wenjugate_switchEdge (ε : End) (d : Diagram Bool) :
    wenjugate (switchEdge ε d) = switchEdge ε (wenjugate d) := by
  unfold switchEdge Diagram.switch
  change _ = match d.strandAt ε with
    | none => wenjugate d
    | some s => ((wenjugate d).setStrands
      (d.strands.map fun t => if t = s then (s.2.2, s.2.1.reverse, s.1) else t)).setChords
      ((d.chords.map not).zipIdx.map fun a : Bool × ℕ =>
        if Mark.over a.2 ∈ s.2.1 ↔ Mark.under a.2 ∈ s.2.1 then a.1 else !a.1)
  cases d.strandAt ε with
  | none => rfl
  | some s =>
    dsimp only
    rw [wenjugate_setChords, List.zipIdx_map, List.map_map, List.map_map]
    refine congrArg _ (List.map_congr_left fun a _ => ?_)
    dsimp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id]
    split_ifs <;> rfl

theorem wenjugate_delete (ε : End) (d : Diagram Bool) :
    wenjugate (Diagram.delete ε d) = Diagram.delete ε (wenjugate d) := by
  unfold Diagram.delete
  change _ = match d.strandAt ε with
    | some (End.tangle i, w, End.tangle j) =>
      if i < d.ends ∧ j < d.ends ∧ i ≠ j then
        let d₁ : Diagram Bool := removeChords (w.filterMap Mark.chord)
          ((wenjugate d).setStrands (d.strands.erase (End.tangle i, w, End.tangle j)))
        (d₁.mapEnds (End.map (shiftDown [i, j]) id id)).setEnds (d.ends - 2)
      else wenjugate d
    | some (End.tangle _, _, Sum.inr _) => wenjugate d
    | some (Sum.inr _, _, _) => wenjugate d
    | none => wenjugate d
  cases d.strandAt ε with
  | none => rfl
  | some s =>
    obtain ⟨(i | x), w, (j | y)⟩ := s
    · dsimp only
      split_ifs
      · rw [wenjugate_setEnds, wenjugate_mapEnds, wenjugate_removeChords]
        rfl
      · rfl
    · rfl
    · rfl
    · rfl

theorem wenjugate_setVertices (vs : List Bool) (d : Diagram Bool) :
    wenjugate (d.setVertices vs) = (wenjugate d).setVertices (vs.map not) := rfl

theorem wenjugate_edgeUnzipWith (v v' : ℕ) (wi wo : List Mark) (d : Diagram Bool) :
    wenjugate (edgeUnzipWith v v' wi wo d) = edgeUnzipWith v v' wi wo (wenjugate d) := by
  unfold edgeUnzipWith
  change _ = match d.strandFrom (End.leg v 0) with
    | none => wenjugate d
    | some s =>
      let d₁ : Diagram Bool := (wenjugate d).setStrands
        ((End.leg v 1, wi, End.leg v' 1) :: (End.leg v 2, wo, End.leg v' 2) :: d.strands.erase s)
      let d₂ :=
        fuse (End.leg v' 2) (fuse (End.leg v 2) (fuse (End.leg v' 1) (fuse (End.leg v 1) d₁)))
      (d₂.mapEnds (End.map id (shiftDown [v, v']) id)).setVertices
        (((d.vertices.map not).eraseIdx (max v v')).eraseIdx (min v v'))
  cases d.strandFrom (End.leg v 0) with
  | none => rfl
  | some s =>
    dsimp only
    rw [wenjugate_setVertices, wenjugate_mapEnds, wenjugate_fuse, wenjugate_fuse, wenjugate_fuse,
      wenjugate_fuse, wenjugate_setStrands, List.eraseIdx_map, List.eraseIdx_map]

theorem wenjugate_discUnzipWith (v c : ℕ) (wi wo : List Mark) (d : Diagram Bool) :
    wenjugate (discUnzipWith v c wi wo d) = discUnzipWith v c wi wo (wenjugate d) := by
  unfold discUnzipWith
  change _ = match d.strandFrom (End.leg v 0) with
    | none => wenjugate d
    | some s =>
      let d₁ : Diagram Bool := mk d.ends (d.vertices.map not) (d.caps + 1)
        ((End.leg v 1, wi, End.cap c) :: (End.leg v 2, wo, End.cap d.caps) :: d.strands.erase s)
        d.loops (d.chords.map not)
      let d₂ := fuse (End.leg v 2) (fuse (End.leg v 1) d₁)
      (d₂.mapEnds (End.map id (shiftDown [v]) id)).setVertices ((d.vertices.map not).eraseIdx v)
  cases d.strandFrom (End.leg v 0) with
  | none => rfl
  | some s =>
    dsimp only
    rw [wenjugate_setVertices, wenjugate_mapEnds, wenjugate_fuse, wenjugate_fuse,
      List.eraseIdx_map]
    rfl

theorem Diagram.Valid.chord_lt {σ : Type} {d : Diagram σ} (hd : d.Valid) {x : Mark}
    (hx : x ∈ d.marks) {c : ℕ} (hc : x.chord = some c) : c < d.chords.length := by
  have hne : x ≠ Mark.wen := by
    rintro rfl
    cases hc
  have h := (hd.2.mem_iff (a := x)).1 (List.mem_filter.2 ⟨hx, by simpa using hne⟩)
  rcases x with (a | a) | u
  · cases hc
    exact List.mem_range.1 (mem_flatMap_over.1 h)
  · cases hc
    exact List.mem_range.1 (mem_flatMap_under.1 h)
  · cases hc

theorem Diagram.bindMarks_congr {σ : Type} {f g : Mark → List Mark} {d : Diagram σ}
    (h : ∀ x ∈ d.marks, f x = g x) : d.bindMarks f = d.bindMarks g := by
  unfold bindMarks
  have h1 : (d.strands.map fun s => (s.1, s.2.1.flatMap f, s.2.2)) =
      d.strands.map fun s => (s.1, s.2.1.flatMap g, s.2.2) := by
    refine List.map_congr_left fun s hs => ?_
    rw [List.flatMap_congr fun x hx => h x (mem_marks_of_mem_strand hs hx)]
  have h2 : (d.loops.map fun w => w.flatMap f) = d.loops.map fun w => w.flatMap g := by
    refine List.map_congr_left fun w hw => ?_
    exact List.flatMap_congr fun x hx =>
      h x (List.mem_flatten.2 ⟨w, List.mem_append_right _ hw, hx⟩)
  rw [h1, h2]

theorem unzipMark_map_not (signs : List Bool) (t : Bool) (w : List Mark) (o : Bool) {x : Mark}
    (hx : ∀ c, x.chord = some c → c < signs.length) :
    unzipMark (signs.map not) (!t) w o x = unzipMark signs t w o x := by
  have hb : ∀ a t p : Bool, ((!a) == ((!t) != p)) = (a == (t != p)) := by decide
  rcases x with (c | c) | u
  · have hc : c < signs.length := hx c rfl
    have hg : (signs.map not).getD c true = !signs.getD c true := by
      simp [List.getD_eq_getElem?_getD, hc]
    change unzipMark (signs.map not) (!t) w o (Mark.over c) = unzipMark signs t w o (Mark.over c)
    unfold unzipMark
    simp only [hg, hb, List.length_map]
  · have hc : c < signs.length := hx c rfl
    have hg : (signs.map not).getD c true = !signs.getD c true := by
      simp [List.getD_eq_getElem?_getD, hc]
    change unzipMark (signs.map not) (!t) w o (Mark.under c) = unzipMark signs t w o (Mark.under c)
    unfold unzipMark
    simp only [hg, hb, List.length_map]
  · rfl

theorem doubled_wenjugate {d : Diagram Bool} (hd : d.Valid) {v : ℕ} (hv : v < d.vertices.length)
    {w : List Mark} (hw : ∀ x ∈ w, x ∈ d.marks) :
    doubled v w (wenjugate d) =
      (wenjugate (doubled v w d).1, (doubled v w d).2.1, (doubled v w d).2.2) := by
  have ht : (wenjugate d).vertices.getD v true = !d.vertices.getD v true := by
    change (d.vertices.map not).getD v true = _
    simp [List.getD_eq_getElem?_getD, hv]
  have hf : ∀ o, ∀ x ∈ d.marks,
      unzipMark (wenjugate d).chords ((wenjugate d).vertices.getD v true) w o x =
        unzipMark d.chords (d.vertices.getD v true) w o x := by
    intro o x hx
    rw [ht]
    exact unzipMark_map_not _ _ _ _ fun c hc => hd.chord_lt hx hc
  unfold doubled
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change ((wenjugate d).bindMarks _).setChords _ = _
    rw [Diagram.bindMarks_congr (d := wenjugate d) (hf false), wenjugate_setChords]
    change _ = ((wenjugate d).bindMarks _).setChords _
    refine congrArg _ ?_
    change d.chords.map not ++ d.chords.map not ++ d.chords.map not ++ d.chords.map not = _
    simp
  · exact List.flatMap_congr fun x hx => hf false x (hw x hx)
  · exact List.flatMap_congr fun x hx => hf true x (hw x hx)

theorem Diagram.Valid.lt_of_strandFrom {σ : Type} {d : Diagram σ} (hd : d.Valid) {ε : End}
    {s : Strand} (hs : d.strandFrom ε = some s) :
    s ∈ d.strands ∧ s.1 = ε ∧ (∀ v l, s.1 = End.leg v l → v < d.vertices.length) ∧
      ∀ v l, s.2.2 = End.leg v l → v < d.vertices.length := by
  have hm : s ∈ d.strands := List.mem_of_find?_eq_some hs
  have h1 : s.1 = ε := by simpa using List.find?_some hs
  have he : ∀ e, e = s.1 ∨ e = s.2.2 → e ∈ d.skeletonEnds := by
    intro e he
    refine (hd.1.mem_iff).1 (List.mem_flatMap.2 ⟨s, hm, ?_⟩)
    simpa using he
  exact ⟨hm, h1, fun v l h => lt_of_leg_mem_skeletonEnds (he _ (Or.inl h.symm)),
    fun v l h => lt_of_leg_mem_skeletonEnds (he _ (Or.inr h.symm))⟩

theorem edgeUnzippable_wenjugate {d : Diagram Bool} (hd : d.Valid) (v v' : ℕ) :
    EdgeUnzippable v v' (wenjugate d) ↔ EdgeUnzippable v v' d := by
  have key : ∀ w, d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0) →
      (((wenjugate d).vertices.getD v true = (wenjugate d).vertices.getD v' true) ↔
        (d.vertices.getD v true = d.vertices.getD v' true)) := by
    intro w hw
    obtain ⟨-, -, h1, h2⟩ := hd.lt_of_strandFrom hw
    have hv : v < d.vertices.length := h1 v 0 rfl
    have hv' : v' < d.vertices.length := h2 v' 0 rfl
    change ((d.vertices.map not).getD v true = (d.vertices.map not).getD v' true) ↔ _
    simp [List.getD_eq_getElem?_getD, hv, hv']
  unfold EdgeUnzippable
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr Iff.rfl ⟨?_, ?_⟩))))
  · rintro ⟨w, hw, h⟩
    exact ⟨w, hw, ((key w hw).symm.trans h).symm.symm⟩
  · rintro ⟨w, hw, h⟩
    exact ⟨w, hw, (key w hw).trans h⟩

theorem wenjugate_edgeUnzipFrom {d : Diagram Bool} (hd : d.Valid) (v : ℕ) :
    wenjugate (edgeUnzipFrom v d) = edgeUnzipFrom v (wenjugate d) := by
  unfold edgeUnzipFrom
  change _ = match d.strandFrom (End.leg v 0) with
    | some (_, w, End.leg v' l) =>
      if l = 0 ∧ EdgeUnzippable v v' (wenjugate d) then
        compact (edgeUnzipWith v v' (doubled v w (wenjugate d)).2.1
          (doubled v w (wenjugate d)).2.2 (doubled v w (wenjugate d)).1)
      else wenjugate d
    | _ => wenjugate d
  rcases h : d.strandFrom (End.leg v 0) with _ | ⟨e0, w, (i | ⟨v', l⟩ | c)⟩
  · rfl
  · rfl
  · dsimp only
    obtain ⟨hm, h0, h1, -⟩ := hd.lt_of_strandFrom h
    have hv : v < d.vertices.length := h1 v 0 h0
    have hw : ∀ x ∈ w, x ∈ d.marks := fun x hx => mem_marks_of_mem_strand hm hx
    rw [doubled_wenjugate hd hv hw]
    dsimp only
    rw [← wenjugate_edgeUnzipWith, ← wenjugate_compact]
    by_cases hc : l = 0 ∧ EdgeUnzippable v v' d
    · rw [if_pos hc, if_pos ⟨hc.1, (edgeUnzippable_wenjugate hd v v').2 hc.2⟩]
    · rw [if_neg hc, if_neg fun hc' => hc ⟨hc'.1, (edgeUnzippable_wenjugate hd v v').1 hc'.2⟩]
  · rfl

theorem wenjugate_discUnzipFrom {d : Diagram Bool} (hd : d.Valid) (v : ℕ) :
    wenjugate (discUnzipFrom v d) = discUnzipFrom v (wenjugate d) := by
  unfold discUnzipFrom
  change _ = match d.strandFrom (End.leg v 0) with
    | some (_, w, End.cap c) =>
      if DiscUnzippable v c d then
        compact (discUnzipWith v c (doubled v w (wenjugate d)).2.1
          (doubled v w (wenjugate d)).2.2 (doubled v w (wenjugate d)).1)
      else wenjugate d
    | _ => wenjugate d
  rcases h : d.strandFrom (End.leg v 0) with _ | ⟨e0, w, (i | ⟨v', l⟩ | c)⟩
  · rfl
  · rfl
  · rfl
  · dsimp only
    obtain ⟨hm, h0, h1, -⟩ := hd.lt_of_strandFrom h
    have hv : v < d.vertices.length := h1 v 0 h0
    have hw : ∀ x ∈ w, x ∈ d.marks := fun x hx => mem_marks_of_mem_strand hm hx
    rw [doubled_wenjugate hd hv hw]
    dsimp only
    rw [← wenjugate_discUnzipWith, ← wenjugate_compact]
    split_ifs <;> rfl

theorem wenjugate_unzip {d : Diagram Bool} (hd : d.Valid) (ε : End) :
    wenjugate (unzip ε d) = unzip ε (wenjugate d) := by
  rcases ε with i | ⟨v, l⟩ | c
  · rfl
  · change wenjugate (if l = 0 then
        match d.strandFrom (End.leg v 0), d.strandInto (End.leg v 0) with
        | some _, _ => edgeUnzipFrom v d
        | none, some (End.leg v' l', _, _) => if l' = 0 then edgeUnzipFrom v' d else d
        | _, _ => d
      else d) = if l = 0 then
        match d.strandFrom (End.leg v 0), d.strandInto (End.leg v 0) with
        | some _, _ => edgeUnzipFrom v (wenjugate d)
        | none, some (End.leg v' l', _, _) =>
          if l' = 0 then edgeUnzipFrom v' (wenjugate d) else wenjugate d
        | _, _ => wenjugate d
      else wenjugate d
    split_ifs
    · rcases d.strandFrom (End.leg v 0) with _ | s
      · rcases d.strandInto (End.leg v 0) with _ | ⟨(i | ⟨v', l'⟩ | c), w, e⟩
        · rfl
        · rfl
        · dsimp only
          split_ifs
          · exact wenjugate_edgeUnzipFrom hd v'
          · rfl
        · rfl
      · exact wenjugate_edgeUnzipFrom hd v
    · rfl
  · rfl

theorem wenjugate_discUnzip {d : Diagram Bool} (hd : d.Valid) (ε : End) :
    wenjugate (discUnzip ε d) = discUnzip ε (wenjugate d) := by
  rcases ε with i | ⟨v, l⟩ | c
  · rfl
  · change wenjugate (if l = 0 then
        match d.strandFrom (End.leg v 0), d.strandInto (End.leg v 0) with
        | some _, _ => discUnzipFrom v d
        | none, some (End.cap c, _, _) =>
          let d₁ := switchEdge (End.leg v 2) (switchEdge (End.leg v 1) (switchEdge (End.leg v 0) d))
          if DiscUnzippable v c d₁ then
            switchEdge (End.cap d.caps) (switchEdge (End.cap c) (discUnzipFrom v d₁))
          else d
        | _, _ => d
      else d) = if l = 0 then
        match d.strandFrom (End.leg v 0), d.strandInto (End.leg v 0) with
        | some _, _ => discUnzipFrom v (wenjugate d)
        | none, some (End.cap c, _, _) =>
          let d₁ := switchEdge (End.leg v 2) (switchEdge (End.leg v 1)
            (switchEdge (End.leg v 0) (wenjugate d)))
          if DiscUnzippable v c d₁ then
            switchEdge (End.cap d.caps) (switchEdge (End.cap c) (discUnzipFrom v d₁))
          else wenjugate d
        | _, _ => wenjugate d
      else wenjugate d
    split_ifs
    · rcases d.strandFrom (End.leg v 0) with _ | s
      · rcases d.strandInto (End.leg v 0) with _ | ⟨(i | ⟨v', l'⟩ | c), w, e⟩
        · rfl
        · rfl
        · rfl
        · dsimp only
          have hd₁ : (switchEdge (End.leg v 2) (switchEdge (End.leg v 1)
              (switchEdge (End.leg v 0) d))).Valid :=
            (valid_switchEdge _ _).2 ((valid_switchEdge _ _).2 ((valid_switchEdge _ _).2 hd))
          rw [← wenjugate_switchEdge, ← wenjugate_switchEdge, ← wenjugate_switchEdge,
            ← wenjugate_discUnzipFrom hd₁, ← wenjugate_switchEdge, ← wenjugate_switchEdge]
          have hiff : DiscUnzippable v c (wenjugate (switchEdge (End.leg v 2)
              (switchEdge (End.leg v 1) (switchEdge (End.leg v 0) d)))) ↔
              DiscUnzippable v c (switchEdge (End.leg v 2) (switchEdge (End.leg v 1)
                (switchEdge (End.leg v 0) d))) := Iff.rfl
          by_cases hc : DiscUnzippable v c (switchEdge (End.leg v 2) (switchEdge (End.leg v 1)
              (switchEdge (End.leg v 0) d)))
          · rw [if_pos hc, if_pos (hiff.2 hc)]
          · rw [if_neg hc, if_neg fun h => hc (hiff.1 h)]
      · exact wenjugate_discUnzipFrom hd v
    · rfl
  · rfl

theorem wenjugate_unzipAt {d : Diagram Bool} (hd : d.Valid) (ε : End) :
    wenjugate (unzipAt ε d) = unzipAt ε (wenjugate d) := by
  unfold unzipAt
  by_cases h : unzip ε d = d
  · have h' : unzip ε (wenjugate d) = wenjugate d := by rw [← wenjugate_unzip hd, h]
    rw [if_pos h, if_pos h', wenjugate_discUnzip hd]
  · have h' : ¬ unzip ε (wenjugate d) = wenjugate d := by
      rw [← wenjugate_unzip hd]
      exact fun e => h (wenjugate_injective e)
    rw [if_neg h, if_neg h', wenjugate_unzip hd]

theorem wenjugate_foamAux {d : Diagram Bool} (hd : d.Valid) (i : End ⊕ End ⊕ End) :
    wenjugate (foamAux i d) = foamAux i (wenjugate d) := by
  rcases i with ε | ε | ε
  · exact wenjugate_switchEdge ε d
  · exact wenjugate_unzipAt hd ε
  · exact wenjugate_delete ε d

theorem wenjugate_proper (d : Diagram Bool) : wenjugate d.proper = (wenjugate d).proper := by
  unfold proper
  by_cases h : d.Valid
  · rw [if_pos h, if_pos ((valid_wenjugate d).2 h)]
  · rw [if_neg h, if_neg fun h' => h ((valid_wenjugate d).1 h')]
    rfl

theorem wenjugate_properJuxt (a b : Diagram Bool) :
    wenjugate (properJuxt a b) = properJuxt (wenjugate a) (wenjugate b) := by
  unfold properJuxt
  rw [wenjugate_juxt, wenjugate_proper, wenjugate_proper]

theorem wenjugate_properOp {f : Diagram Bool → Diagram Bool}
    (hf : ∀ d : Diagram Bool, d.Valid → wenjugate (f d) = f (wenjugate d)) (d : Diagram Bool) :
    wenjugate (properOp f d) = properOp f (wenjugate d) := by
  unfold properOp
  rw [← wenjugate_proper, ← hf _ (valid_proper d)]
  by_cases h : (f d.proper).Valid
  · rw [if_pos h, if_pos ((valid_wenjugate _).2 h)]
  · rw [if_neg h, if_neg fun h' => h ((valid_wenjugate _).1 h')]

/-- Wenjugation respects the congruence generated, with the orientation switches, unzips and
deletions, by a relation that it respects. -/
theorem Cong.wenjugate_of {M : Diagram Bool → Diagram Bool → Prop}
    (hM : ∀ a b, M a b → M (WFoamB.wenjugate a) (WFoamB.wenjugate b)) {a b : Diagram Bool}
    (h : Cong M foamAux a b) : Cong M foamAux (WFoamB.wenjugate a) (WFoamB.wenjugate b) := by
  refine h (fun a b => Cong M foamAux (WFoamB.wenjugate a) (WFoamB.wenjugate b))
    ⟨fun _ => Cong.refl _ _ _, fun h => Cong.symm _ _ h, fun h h' => Cong.trans _ _ h h'⟩
    ?_ ?_ ?_ ?_
  · intro a b hab
    exact Cong.of _ _ (hM a b hab)
  · intro a a' b b' h h'
    rw [wenjugate_properJuxt, wenjugate_properJuxt]
    exact Cong.juxt _ _ h h'
  · intro ins out D a b h
    rw [wenjugate_properOp (fun d _ => wenjugate_rewire D d),
      wenjugate_properOp (fun d _ => wenjugate_rewire D d)]
    exact Cong.rewire _ _ D h
  · intro i a b h
    rw [wenjugate_properOp (fun d hd => wenjugate_foamAux hd i),
      wenjugate_properOp (fun d hd => wenjugate_foamAux hd i)]
    exact Cong.aux _ _ i h

/-- A congruence generated with wenjugation among the operations is contained in a congruence
generated without it by a larger relation between valid diagrams that wenjugation respects. -/
theorem Cong.of_orientable_of {M M' : Diagram Bool → Diagram Bool → Prop}
    (hMM' : ∀ a b, M a b → M' a b)
    (hM' : ∀ a b, M' a b → M' (WFoamB.wenjugate a) (WFoamB.wenjugate b))
    (hv : ∀ a b, M' a b → a.Valid ∧ b.Valid) {a b : Diagram Bool}
    (h : Cong M ofoamAux a b) : Cong M' foamAux a b := by
  refine h (Cong M' foamAux) (Cong.equivalence _ _) (fun a b hab => Cong.of _ _ (hMM' a b hab))
    (fun a a' b b' h h' => Cong.juxt _ _ h h') (fun ins out D a b h => Cong.rewire _ _ D h) ?_
  rintro (i | u) a b h
  · exact Cong.aux _ _ i h
  · have e : ∀ d : Diagram Bool,
        properOp (ofoamAux (Sum.inr u)) d = WFoamB.wenjugate d.proper := by
      intro d
      change properOp WFoamB.wenjugate d = _
      unfold properOp
      rw [if_pos ((valid_wenjugate _).2 (valid_proper d))]
    rw [e, e]
    have hp : Cong M' foamAux a.proper b.proper := by
      rcases Cong.eq_or_valid hv h with rfl | ⟨ha, hb⟩
      · exact Cong.refl _ _ _
      · rwa [proper_of_valid ha, proper_of_valid hb]
    exact hp.wenjugate_of hM'

theorem Forget.wenjugate {a b : Diagram Bool} (h : Forget a b) :
    Forget (WFoamB.wenjugate a) (WFoamB.wenjugate b) :=
  ⟨(valid_wenjugate a).2 h.1, by rw [h.2]; rfl⟩

/-- Wenjugation respects the congruence of w-tangled foams: diagrams that are congruent under
the relations of w-tangled foams have congruent wenjugates. -/
theorem Cong.wenjugate {a b : Diagram Bool} (h : Cong WRel foamAux a b) :
    Cong WRel foamAux (WFoamB.wenjugate a) (WFoamB.wenjugate b) :=
  h.wenjugate_of (M := WRel) fun _ _ => WRel.wenjugate

theorem valid_of_wRel {a b : Diagram Bool} (h : WRel a b) : a.Valid ∧ b.Valid := by
  rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> exact ⟨h1, h2⟩

/-- Diagrams that are congruent as orientable w-tangled foams, under the relations without
wens and the operations with wenjugation among them, are congruent as w-tangled foams. -/
theorem Cong.of_orientable {a b : Diagram Bool} (h : Cong ORel ofoamAux a b) :
    Cong WRel foamAux a b :=
  h.of_orientable_of (M' := WRel) (fun _ _ => Or.inl) (fun _ _ => WRel.wenjugate)
    fun _ _ => valid_of_wRel

/-- Forgetting the crossings keeps a diagram valid. -/
theorem Diagram.Valid.skeleton {σ τ : Type} {d : Diagram σ} (h : d.Valid) :
    (d.skeleton : Diagram τ).Valid := by
  have h1 : (d.skeleton : Diagram τ).strandEnds = d.strandEnds := by
    simp [Diagram.skeleton, strandEnds, strands, mk, List.flatMap_map]
  refine ⟨h1 ▸ h.1, ?_⟩
  have h2 : (d.skeleton : Diagram τ).marks.filter (fun x => x ≠ Mark.wen) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    have hw : x = Mark.wen := by
      simp only [marks, words, Diagram.skeleton, strands, loops, mk, List.mem_flatten,
        List.mem_append, List.mem_map] at hx
      obtain ⟨w, (⟨s, ⟨t, -, rfl⟩, rfl⟩ | ⟨t, -, rfl⟩), hxw⟩ := hx
      · simpa using (List.mem_filter.1 hxw).2
      · simpa using (List.mem_filter.1 hxw).2
    simp [hw]
  rw [h2]
  exact List.Perm.refl _

/-- Diagrams with the same skeleton as orientable w-tangled foams have the same skeleton as
w-tangled foams. -/
theorem Cong.skeleton_of_orientable {a b : Diagram Bool}
    (h : Cong (fun d d' => ORel d d' ∨ Forget d d') ofoamAux a b) :
    Cong (fun d d' => WRel d d' ∨ Forget d d') foamAux a b :=
  h.of_orientable_of (M' := fun d d' => WRel d d' ∨ Forget d d') (fun _ _ h => h.imp Or.inl id)
    (fun _ _ h => h.imp WRel.wenjugate Forget.wenjugate)
    fun a b h => h.elim valid_of_wRel fun h => ⟨h.1, by
      rw [h.2]
      exact h.1.skeleton⟩

theorem Generated.gen {σ κ γ : Type} {G : γ → Diagram σ} {u : κ → Diagram σ → Diagram σ}
    (g : γ) : Generated G u (G g) :=
  fun _ hG _ _ _ _ => hG g

theorem Generated.juxt {σ κ γ : Type} {G : γ → Diagram σ} {u : κ → Diagram σ → Diagram σ}
    {a b : Diagram σ} (ha : Generated G u a) (hb : Generated G u b) :
    Generated G u (properJuxt a b) :=
  fun P hG he hj hw hu => hj _ _ (ha P hG he hj hw hu) (hb P hG he hj hw hu)

theorem Generated.rewire {σ κ γ : Type} {G : γ → Diagram σ} {u : κ → Diagram σ → Diagram σ}
    {ins : List (List Bool)} {out : List Bool} (D : WiringDiagram ins out) {a : Diagram σ}
    (ha : Generated G u a) : Generated G u (properOp (Diagram.rewire D) a) :=
  fun P hG he hj hw hu => hw ins out D _ (ha P hG he hj hw hu)

theorem Generated.aux {σ κ γ : Type} {G : γ → Diagram σ} {u : κ → Diagram σ → Diagram σ}
    (i : κ) {a : Diagram σ} (ha : Generated G u a) : Generated G u (properOp (u i) a) :=
  fun P hG he hj hw hu => hu i _ (ha P hG he hj hw hu)

/-- The wiring diagram that reverses the order of the three ends of a circuit. -/
def reverseEnds (x y z : Bool) : WiringDiagram [[x, y, z]] [z, y, x] :=
  WiringDiagram.ofList [5, 4, 3, 2, 1, 0] 0 (by cases x <;> cases y <;> cases z <;> decide)

/-- The wenjugate of a generating vertex is, up to the order in which the edges are listed,
the generating vertex of the other type with the order of its three ends reversed. -/
theorem wRel_wenjugate_vertexOf (t a b c : Bool) :
    ∃ (x y z : Bool), WRel (properOp (rewire (reverseEnds x y z)) (vertexOf (!t) a b c))
      (wenjugate (vertexOf t a b c)) := by
  cases t
  · exact ⟨c, b, a, by cases a <;> cases b <;> cases c <;> decide⟩
  · exact ⟨a, b, c, by cases a <;> cases b <;> cases c <;> decide⟩

/-- The wenjugate of a diagram of a w-tangled foam is congruent to a diagram of a w-tangled
foam. -/
theorem Generated.exists_cong_wenjugate {d : Diagram Bool} (h : Generated foamGen foamAux d) :
    ∃ d', Generated foamGen foamAux d' ∧ Cong WRel foamAux d' (WFoamB.wenjugate d) := by
  refine h (fun d => ∃ d', Generated foamGen foamAux d' ∧
    Cong WRel foamAux d' (WFoamB.wenjugate d)) ?_ ?_ ?_ ?_ ?_
  · rintro ((s | ⟨t, a, b, c⟩ | u) | u)
    · exact ⟨_, Generated.gen (Sum.inl (Sum.inl (!s))), Cong.refl _ _ _⟩
    · obtain ⟨x, y, z, hr⟩ := wRel_wenjugate_vertexOf t a b c
      exact ⟨_, (Generated.gen (Sum.inl (Sum.inr (Sum.inl (!t, a, b, c))))).rewire
        (reverseEnds x y z), Cong.of _ _ hr⟩
    · exact ⟨_, Generated.gen (Sum.inl (Sum.inr (Sum.inr u))), Cong.refl _ _ _⟩
    · exact ⟨_, Generated.gen (Sum.inr u), Cong.refl _ _ _⟩
  · exact ⟨empty, fun _ _ he _ _ _ => he, Cong.refl _ _ _⟩
  · rintro a b ⟨a', ha, ha'⟩ ⟨b', hb, hb'⟩
    refine ⟨_, ha.juxt hb, ?_⟩
    rw [wenjugate_properJuxt]
    exact Cong.juxt _ _ ha' hb'
  · rintro ins out D a ⟨a', ha, ha'⟩
    refine ⟨_, ha.rewire D, ?_⟩
    rw [wenjugate_properOp (fun d _ => wenjugate_rewire D d)]
    exact Cong.rewire _ _ D ha'
  · rintro i a ⟨a', ha, ha'⟩
    refine ⟨_, ha.aux i, ?_⟩
    rw [wenjugate_properOp (fun d hd => wenjugate_foamAux hd i)]
    exact Cong.aux _ _ i ha'

/-- A diagram of an orientable w-tangled foam is congruent, under the relations of w-tangled
foams, to a diagram of a w-tangled foam: wenjugation is not an operation there, but the
wenjugates of the generators are foams. -/
theorem Generated.exists_cong_of_orientable {d : Diagram Bool}
    (h : Generated (fun g => foamGen (Sum.inl g)) ofoamAux d) :
    ∃ d', Generated foamGen foamAux d' ∧ Cong WRel foamAux d' d := by
  refine h (fun d => ∃ d', Generated foamGen foamAux d' ∧ Cong WRel foamAux d' d)
    (fun g => ⟨_, Generated.gen (Sum.inl g), Cong.refl _ _ _⟩)
    ⟨empty, fun _ _ he _ _ _ => he, Cong.refl _ _ _⟩ ?_ ?_ ?_
  · rintro a b ⟨a', ha, ha'⟩ ⟨b', hb, hb'⟩
    exact ⟨_, ha.juxt hb, Cong.juxt _ _ ha' hb'⟩
  · rintro ins out D a ⟨a', ha, ha'⟩
    exact ⟨_, ha.rewire D, Cong.rewire _ _ D ha'⟩
  · rintro (i | u) a ⟨a', ha, ha'⟩
    · exact ⟨_, ha.aux i, Cong.aux _ _ i ha'⟩
    · obtain ⟨a'', ha'', hc⟩ := ha.exists_cong_wenjugate
      refine ⟨a'', ha'', Cong.trans _ _ hc ?_⟩
      have e : ∀ d : Diagram Bool,
          properOp (ofoamAux (Sum.inr u)) d = WFoamB.wenjugate d.proper := by
        intro d
        change properOp WFoamB.wenjugate d = _
        unfold properOp
        rw [if_pos ((valid_wenjugate _).2 (valid_proper d))]
      rw [e]
      have hp : Cong WRel foamAux a' a.proper := by
        rcases Cong.eq_or_valid (fun _ _ => valid_of_wRel) ha' with rfl | ⟨-, hb⟩
        · rw [proper_of_valid (ha.valid (by decide))]
          exact Cong.refl _ _ _
        · rwa [proper_of_valid hb]
      exact hp.wenjugate

end WFoamB
