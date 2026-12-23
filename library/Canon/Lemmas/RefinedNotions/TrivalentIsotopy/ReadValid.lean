import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.ReadOff
import Canon.Lemmas.WFoam.FlowPairing

/-!
# The Gauss diagram of a numbered picture is valid

What is read off a word of simple tangles, from the bottom to the top, has the strands of the row
that is reached as its tangle ends, with their directions, and the legs of the vertices that have
been met; every crossing that has been met is passed once over and once under. So the Gauss diagram
of a numbered picture is valid.

## Main results

* `RefinedNotions.TrivalentIsotopy.hasSides_read`: the ends of the edges that have been read.
* `RefinedNotions.TrivalentIsotopy.readMarks_read`: the marks that have been read.
* `RefinedNotions.TrivalentIsotopy.IsNumbered.valid`: the Gauss diagram of a numbered picture is valid.
-/

namespace RefinedNotions.TrivalentIsotopy

open WFoamB WFoamB.Diagram WFoamB.SKTG Published3 Diagram.Layered

/-- The ends at which the edges of a diagram stop, or at which they start. -/
def sides (b : Bool) (D : Diagram Bool) : List End :=
  D.strands.map fun s => if b then s.2.2 else s.1

/-- The tangle ends of a row, from the number `k` on, at which edges stop, or start. -/
def rowSides (b : Bool) (k : ℕ) (t : List (TangleEnd Label)) : List End :=
  (t.zipIdx k).filterMap fun a => if a.1.2 = b then some (End.tangle a.2) else none

/-- The legs of a vertex at which edges stop, or start. -/
def legSides (b : Bool) (v : Vertex) : List End :=
  ([0, 1, 2].filter fun l => v.away l != b).map (End.leg v.number)

variable {b : Bool} {k : ℕ} {A B t : List (TangleEnd Label)} {a : TangleEnd Label}

theorem rowSides_append :
    rowSides b k (A ++ B) = rowSides b k A ++ rowSides b (k + A.length) B := by
  simp [rowSides, List.zipIdx_append]

theorem rowSides_cons :
    rowSides b k (a :: t) = (if a.2 = b then [End.tangle k] else []) ++ rowSides b (k + 1) t := by
  by_cases h : a.2 = b <;> simp [rowSides, h]

/-- The tangle ends of a row at which edges stop, or start. -/
theorem tangle_mem_rowSides {i : ℕ} :
    End.tangle i ∈ rowSides b k t ↔ ∃ a, (k ≤ i ∧ t[i - k]? = some a) ∧ a.2 = b := by
  rw [rowSides, List.mem_filterMap]
  constructor
  · rintro ⟨⟨a, j⟩, h1, h2⟩
    split_ifs at h2 with h3
    obtain rfl : j = i := Sum.inl.inj (Option.some.inj h2)
    exact ⟨a, List.mk_mem_zipIdx_iff_le_and_getElem?_sub.1 h1, h3⟩
  · rintro ⟨a, h1, h2⟩
    exact ⟨(a, i), List.mk_mem_zipIdx_iff_le_and_getElem?_sub.2 h1, if_pos h2⟩

/-- The tangle ends of a row that gets other numbers. -/
theorem map_rowSides {f : End → End} {m : ℕ}
    (h : ∀ i < t.length, f (End.tangle (k + i)) = End.tangle (m + i)) :
    (rowSides b k t).map f = rowSides b m t := by
  induction t generalizing k m with
  | nil => rfl
  | cons a t ih =>
    rw [rowSides_cons, rowSides_cons, List.map_append, ih (m := m + 1) fun i hi => by
      have := h (i + 1) (by simpa using hi)
      rwa [← Nat.add_assoc, ← Nat.add_assoc, Nat.add_right_comm, Nat.add_right_comm m] at this]
    have := h 0 (by simp)
    split_ifs <;> simp_all

theorem sides_mapEnds (f : End → End) (D : Diagram Bool) :
    sides b (D.mapEnds f) = (sides b D).map f := by
  cases b <;> simp [sides, mapEnds, setStrands]

theorem sides_insertAt (ε : End) (x : Mark) (D : Diagram Bool) :
    sides b (insertAt ε x D) = sides b D := by
  simp only [sides, insertAt, setStrands, strands_mk, List.map_map]
  refine List.map_congr_left fun s _ => ?_
  simp only [Function.comp_apply]
  split_ifs <;> rfl

/-- The edges of the diagram `D` stop and start at the ends of the row `t` and at the legs of the
vertices `V`, in their directions, and there are no caps and no closed components. -/
structure HasSides (D : Diagram Bool) (t : List (TangleEnd Label)) (V : List Vertex) : Prop where
  ends : D.ends = t.length
  caps : D.caps = 0
  loops : D.loops = []
  perm : ∀ b, (sides b D).Perm (rowSides b 0 t ++ V.flatMap (legSides b))

variable {D : Diagram Bool} {V : List Vertex} {x y : TangleEnd Label}

theorem map_legs (f g : ℕ → ℕ) : (V.flatMap (legSides b)).map (End.map f id g) =
    V.flatMap (legSides b) := by
  simp only [List.map_flatMap, legSides, List.map_map]
  rfl

theorem tangle_notMem_legs {i : ℕ} : End.tangle i ∉ V.flatMap (legSides b) := fun h => by
  obtain ⟨v, -, hv⟩ := List.mem_flatMap.1 h
  obtain ⟨l, -, hl⟩ := List.mem_map.1 hv
  cases hl

/-- An edge stops at a tangle end when the end is directed upwards, and starts there otherwise. -/
theorem HasSides.tangle_mem (h : HasSides D t V) {i : ℕ} (ha : t[i]? = some a) (b : Bool) :
    End.tangle i ∈ sides b D ↔ a.2 = b := by
  rw [(h.perm b).mem_iff, List.mem_append, or_iff_left tangle_notMem_legs, tangle_mem_rowSides]
  simp [ha]

/-- An edge starts at a leg of a vertex when it leads away from the vertex, and stops there
otherwise. -/
theorem HasSides.leg_mem_iff (h : HasSides D t V) {n : ℕ} {l : Leg} :
    End.leg n l ∈ sides b D ↔ ∃ v ∈ V, v.number = n ∧ v.away l ≠ b := by
  rw [(h.perm b).mem_iff, List.mem_append, or_iff_right fun h => ?_, List.mem_flatMap]
  · refine exists_congr fun v => and_congr_right fun _ => ?_
    rw [legSides, List.mem_map]
    constructor
    · rintro ⟨m, hm, e⟩
      obtain ⟨h, rfl⟩ := leg_inj.1 e
      exact ⟨h, by simpa using (List.mem_filter.1 hm).2⟩
    · rintro ⟨rfl, h⟩
      exact ⟨l, List.mem_filter.2 ⟨by fin_cases l <;> simp, by simpa using h⟩, rfl⟩
  · obtain ⟨a, -, h⟩ := List.mem_filterMap.1 h
    split_ifs at h
    cases h

theorem hasSides_readRow : HasSides (readRow []).1 [] [] :=
  ⟨rfl, rfl, rfl, fun b => by simp [sides, rowSides, readRow]⟩

/-- The ends after a crossing. -/
theorem HasSides.cross (h : HasSides D (A ++ x :: y :: B) V) (o : Bool) (c : ℕ) :
    HasSides (TrivalentIsotopy.cross A.length o c D) (A ++ y :: x :: B) V := by
  refine ⟨h.ends.trans (by simp), h.caps, h.loops, fun b => ?_⟩
  rw [TrivalentIsotopy.cross, sides_mapEnds, sides_insertAt, sides_insertAt]
  refine ((h.perm b).map _).trans ?_
  rw [List.map_append, map_legs]
  refine List.Perm.append_right _ ?_
  rw [rowSides_append, rowSides_append, rowSides_cons, rowSides_cons, rowSides_cons, rowSides_cons]
  simp only [List.map_append]
  rw [map_rowSides (m := 0) fun i hi => ?_, map_rowSides (m := 0 + A.length + 1 + 1) fun i hi => ?_]
  · refine List.Perm.append_left _ ?_
    rw [← List.append_assoc, ← List.append_assoc]
    refine List.Perm.append_right _ (List.perm_append_comm.trans (List.Perm.of_eq ?_))
    split_ifs <;> simp [End.map]
  all_goals
    exact congrArg End.tangle
      ((Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)).trans (by omega))

/-- The ends after a minimum. -/
theorem HasSides.cup (h : HasSides D (A ++ B) V) (a : TangleEnd Label) :
    HasSides (TrivalentIsotopy.cup A.length a.2 D) (A ++ a :: a.flip :: B) V := by
  refine ⟨?_, h.caps, h.loops, fun b => ?_⟩
  · exact (congrArg (· + 2) h.ends).trans (by simp; omega)
  rw [rowSides_append, rowSides_cons, rowSides_cons]
  have h1 := ((h.perm b).map (End.map (fun i => if i < A.length then i else i + 2) id id))
  rw [← sides_mapEnds, List.map_append, map_legs, rowSides_append, List.map_append,
    map_rowSides (m := 0) fun i hi => by simp [End.map, hi],
    map_rowSides (m := 0 + A.length + 1 + 1) fun i hi =>
      congrArg End.tangle ((if_neg (by omega)).trans (by omega))] at h1
  have h2 : sides b (TrivalentIsotopy.cup A.length a.2 D) =
      ((if a.2 = b then [End.tangle (0 + A.length)] else []) ++
        if a.flip.2 = b then [End.tangle (0 + A.length + 1)] else []) ++
      sides b (D.mapEnds (End.map (fun i => if i < A.length then i else i + 2) id id)) := by
    rcases a with ⟨i, _ | _⟩ <;> cases b <;>
      simp [TrivalentIsotopy.cup, sides, edge, setStrands, setEnds, TangleEnd.flip]
  rw [h2]
  refine (h1.append_left _).trans (List.perm_iff_count.2 fun e => ?_)
  simp only [List.count_append]
  omega

/-- The ends after a vertex. -/
theorem HasSides.vertex {v : Vertex} (h : HasSides D (A ++ v.bot ++ B) V) :
    HasSides (TrivalentIsotopy.vertex A.length v D) (A ++ v.top ++ B) (V ++ [v]) := by
  refine ⟨?_, h.caps, h.loops, fun b => ?_⟩
  · exact (congrArg (· + 1) h.ends).trans (by simp [Vertex.bot, Vertex.top]; omega)
  set φ : End → End := fun ε => if ε = End.tangle A.length then End.leg v.number 0 else
    ε.map (fun i => if i < A.length then i else i + 1) id id
  have hφ : ∀ i, i ≠ A.length → φ (End.tangle i) =
      End.tangle (if i < A.length then i else i + 1) := fun i hi =>
    if_neg fun e => hi (Sum.inl.inj e)
  have hV : (V.flatMap (legSides b)).map φ = V.flatMap (legSides b) := by
    simp only [List.map_flatMap, legSides, List.map_map]
    rfl
  have h1 := (h.perm b).map φ
  rw [← sides_mapEnds, List.append_assoc, rowSides_append, List.map_append, List.map_append, hV,
    map_rowSides (m := 0) fun i hi => by rw [hφ _ (by omega), if_pos (by omega)], Vertex.bot,
    List.singleton_append, rowSides_cons, List.map_append,
    map_rowSides (m := 0 + A.length + 1 + 1) fun i hi => by
      rw [hφ _ (by omega), if_neg (by omega)]
      exact congrArg End.tangle (by omega)] at h1
  have h2 : sides b (TrivalentIsotopy.vertex A.length v D) =
      [if v.away 2 = b then End.tangle (0 + A.length) else End.leg v.number 2,
        if v.away 1 = b then End.tangle (0 + A.length + 1) else End.leg v.number 1] ++
      sides b (D.mapEnds φ) := by
    cases e1 : v.away 1 <;> cases e2 : v.away 2 <;> cases b <;>
      simp [TrivalentIsotopy.vertex, sides, edge, setStrands, setEnds, e1, e2, φ]
  have h3 : φ (End.tangle A.length) = End.leg v.number 0 := if_pos rfl
  rw [h2, List.append_assoc A, rowSides_append, show v.top ++ B = _ :: _ :: B from rfl,
    rowSides_cons, rowSides_cons, List.flatMap_append]
  refine (h1.append_left _).trans (List.perm_iff_count.2 fun e => ?_)
  simp only [List.count_append, List.flatMap_singleton, legSides]
  cases h4 : v.away 0 <;> cases h5 : v.away 1 <;> cases h6 : v.away 2 <;> cases b <;>
    simp [h3, h4, h5, h6, List.count_cons, List.filter] <;> omega

/-- Joining two edges at an end takes away this end. -/
theorem sides_fuse_perm {ε : End} (h : ∀ b, ε ∈ sides b D) (b : Bool) :
    (ε :: sides b (fuse ε D)).Perm (sides b D) := by
  have h1 := count_fuse (h true) (h false)
  refine List.perm_iff_count.2 fun e => ?_
  simp only [List.count_cons, beq_iff_eq, eq_comm (a := ε)]
  cases b
  exacts [(h1 e).1, (h1 e).2]

/-- The tangle ends `p` and `p + 1` get one name. -/
def merge (p : ℕ) : End → End :=
  End.map (fun k => if k = p + 1 then p else k) id id

theorem merge_eq {p : ℕ} {ε : End} :
    merge p ε = End.tangle p ↔ ε = End.tangle p ∨ ε = End.tangle (p + 1) := by
  rcases ε with i | ⟨v, l⟩ | c
  · change End.tangle (if i = p + 1 then p else i) = End.tangle p ↔
      End.tangle i = End.tangle p ∨ End.tangle i = End.tangle (p + 1)
    have hi : ∀ {i j : ℕ}, End.tangle i = End.tangle j ↔ i = j := ⟨Sum.inl.inj, congrArg _⟩
    rw [hi, hi, hi]
    split_ifs with h <;> simp [h]
  · exact iff_of_false (fun h => by cases h) fun h => by rcases h with h | h <;> cases h
  · exact iff_of_false (fun h => by cases h) fun h => by rcases h with h | h <;> cases h

theorem merge_of_ne {p : ℕ} {ε : End} (h : ε ≠ End.tangle (p + 1)) : merge p ε = ε := by
  rcases ε with i | ⟨v, l⟩ | c
  · exact congrArg End.tangle (if_neg fun e => h (congrArg End.tangle e))
  · rfl
  · rfl

/-- A maximum joins two edges at one end. -/
theorem HasSides.contract_eq (h : HasSides D (A ++ x.flip :: x :: B) V) :
    contract A.length (A.length + 1) D =
      ((fuse (End.tangle A.length) (D.mapEnds (merge A.length))).mapEnds
        (End.map (shiftDown [A.length, A.length + 1]) id id)).setEnds (D.ends - 2) := by
  have hN : D.ends = A.length + B.length + 2 := h.ends.trans (by simp; omega)
  refine if_pos ⟨by omega, by omega, by omega, ?_⟩
  have h1 : D.isOut (End.tangle A.length) = x.flip.2 := by
    rw [Bool.eq_iff_iff, isOut_iff]
    exact h.tangle_mem (by simp) true
  have h2 : D.isOut (End.tangle (A.length + 1)) = x.2 := by
    rw [Bool.eq_iff_iff, isOut_iff]
    exact h.tangle_mem (by simp) true
  rw [h1, h2]
  simp [TangleEnd.flip]

/-- The ends of the edges when the two ends below a maximum have become one end. -/
theorem HasSides.perm_joined (h : HasSides D (A ++ x.flip :: x :: B) V) (b : Bool) :
    (sides b (D.mapEnds (merge A.length))).Perm (End.tangle A.length ::
      (rowSides b 0 A ++ rowSides b (A.length + 2) B ++ V.flatMap (legSides b))) := by
  have h2 := (h.perm b).map (merge A.length)
  rw [← sides_mapEnds, rowSides_append, rowSides_cons, rowSides_cons, List.map_append,
    show (V.flatMap (legSides b)).map (merge A.length) = _ from map_legs _ _,
    List.map_append, List.map_append, List.map_append,
    map_rowSides (m := 0) fun i hi => congrArg End.tangle (if_neg (by omega)),
    map_rowSides (m := A.length + 2) fun i hi => congrArg End.tangle
      ((if_neg (by omega)).trans (by omega))] at h2
  refine h2.trans (List.perm_iff_count.2 fun e => ?_)
  obtain ⟨c, _ | _⟩ := x <;> cases b <;>
    simp [TangleEnd.flip, merge_eq.2 (.inl rfl), merge_eq.2 (.inr rfl), List.count_cons] <;> omega

/-- The ends after a maximum. -/
theorem HasSides.cap (h : HasSides D (A ++ x.flip :: x :: B) V) :
    HasSides ((contract A.length (A.length + 1) D).setLoops []) (A ++ B) V := by
  have hN : D.ends = A.length + B.length + 2 := h.ends.trans (by simp; omega)
  rw [h.contract_eq]
  refine ⟨by simp [setLoops, setEnds, hN], ?_, rfl, fun b => ?_⟩
  · exact (caps_fuse _ _).trans h.caps
  have h2 := ((sides_fuse_perm (fun b => (h.perm_joined b).mem_iff.2 List.mem_cons_self) b).trans
    (h.perm_joined b)).cons_inv
  have h3 := h2.map (End.map (shiftDown [A.length, A.length + 1]) id id)
  have h4 : ∀ k, shiftDown [A.length, A.length + 1] k =
      if k ≤ A.length then k else if k = A.length + 1 then A.length else k - 2 := fun k => by
    rw [shiftDown_pair]
    split_ifs <;> omega
  rw [← sides_mapEnds, List.map_append, map_legs, List.map_append,
    map_rowSides (m := 0) fun i hi => congrArg End.tangle ((h4 _).trans (if_pos (by omega))),
    map_rowSides (m := 0 + A.length) fun i hi => congrArg End.tangle
      ((h4 _).trans (by rw [if_neg (by omega), if_neg (by omega)]; omega)), ← rowSides_append] at h3
  exact h3

/-- The ends after a simple tangle. -/
theorem HasSides.readLayer {R : Reading} {l : SimpleTangle Label Vertex}
    (h : HasSides R.1 (l.bottom Vertex.bot) V) :
    HasSides (TrivalentIsotopy.readLayer 0 R l).1 (l.top Vertex.top) (V ++ couponsOf [l]) := by
  obtain ⟨A, v | a | a | ⟨a, b, o⟩, B⟩ := l
  · simp only [TrivalentIsotopy.readLayer, Nat.zero_add]
    exact h.vertex
  all_goals
    rw [show couponsOf [_] = [] from rfl, List.append_nil]
    simp only [TrivalentIsotopy.readLayer, Nat.zero_add]
    simp only [SimpleTangle.bottom, ElementaryTangle.bottom, Piece.dom, SimpleTangle.top,
      ElementaryTangle.top, Piece.cod, List.append_assoc, List.cons_append, List.nil_append] at h ⊢
  · exact h.cap
  · exact h.cup a
  · have h1 := h.cross o R.1.chords.length
    exact ⟨h1.ends, h1.caps, h1.loops, h1.perm⟩

/-- The ends of the edges that are read off a word. -/
theorem hasSides_read {w : List (SimpleTangle Label Vertex)}
    (hw : IsPath TangleEnd.flip Vertex.bot Vertex.top [] w t) :
    HasSides (read [] w).1 t (couponsOf w) := by
  have key : ∀ (w : List (SimpleTangle Label Vertex)) (A : List (TangleEnd Label)) (R : Reading)
      (V : List Vertex), HasSides R.1 A V → IsPath TangleEnd.flip Vertex.bot Vertex.top A w t →
      HasSides (w.foldl (TrivalentIsotopy.readLayer 0) R).1 t (V ++ couponsOf w) := by
    intro w
    induction w with
    | nil =>
      rintro A R V h rfl
      simpa [couponsOf] using h
    | cons l w ih =>
      rintro A R V h ⟨rfl, h'⟩
      rw [couponsOf_cons, ← List.append_assoc]
      exact ih _ _ _ (HasSides.readLayer h) h'
  exact key w [] (readRow []) [] hasSides_readRow hw

/-- A mark put next to an end that one edge has is one mark more. -/
theorem marks_insertAt_perm {ε : End} (x : Mark)
    (h : (sides false D).count ε + (sides true D).count ε = 1) :
    (insertAt ε x D).marks.Perm (x :: D.marks) := by
  let f : Strand → Strand := fun s => if s.1 = ε then (s.1, x :: s.2.1, s.2.2)
    else if s.2.2 = ε then (s.1, s.2.1 ++ [x], s.2.2) else s
  have key : ∀ L : List Strand, ∃ n m, m ≤ n ∧
      (L.map fun s => s.1).count ε + (L.map fun s => s.2.2).count ε = n + m ∧
      ∀ y, ((L.map f).map fun s => s.2.1).flatten.count y =
        (L.map fun s => s.2.1).flatten.count y + n * [x].count y := by
    intro L
    induction L with
    | nil => exact ⟨0, 0, le_rfl, by simp, by simp⟩
    | cons s L ih =>
      obtain ⟨n, m, h1, h2, h3⟩ := ih
      refine ⟨n + if s.1 = ε ∨ s.2.2 = ε then 1 else 0, m + if s.1 = ε ∧ s.2.2 = ε then 1 else 0,
        ?_, ?_, fun y => ?_⟩
      · split_ifs <;> first | omega | tauto
      · simp only [List.map_cons, List.count_cons, beq_iff_eq]
        split_ifs <;> first | omega | tauto
      · simp only [List.map_cons, List.flatten_cons, List.count_append, h3, f]
        by_cases hxy : x = y <;> split_ifs <;>
          first | tauto | (simp [hxy]; try omega)
  obtain ⟨n, m, h1, h2, h3⟩ := key D.strands
  obtain rfl : n = 1 := by
    have : (D.strands.map fun s => s.1).count ε + (D.strands.map fun s => s.2.2).count ε = 1 := h
    omega
  refine List.perm_iff_count.2 fun y => ?_
  have h4 := h3 y
  rw [List.count_singleton, one_mul] at h4
  rw [marks, marks, words, words, List.flatten_append, List.flatten_append, List.count_append,
    List.count_cons, List.count_append, add_right_comm]
  exact congrArg (· + _) h4

theorem count_rowSides (i k : ℕ) (t : List (TangleEnd Label)) :
    (rowSides false k t).count (End.tangle i) + (rowSides true k t).count (End.tangle i) =
      if k ≤ i ∧ i < k + t.length then 1 else 0 := by
  induction t generalizing k with
  | nil => rw [if_neg (by simp)]; rfl
  | cons a t ih =>
    have h1 := ih (k + 1)
    have h2 : End.tangle k = End.tangle i ↔ k = i := ⟨fun h => Sum.inl.inj h, fun h => h ▸ rfl⟩
    rw [rowSides_cons, rowSides_cons]
    obtain ⟨c, _ | _⟩ := a <;> by_cases hki : k = i <;>
      simp only [List.count_append, List.length_cons] at h1 ⊢ <;>
      simp [h2, hki] at h1 ⊢ <;> first | omega | (split_ifs at h1 ⊢ <;> omega)

/-- Every tangle end of the row belongs to one edge. -/
theorem HasSides.count_tangle (h : HasSides D t V) {i : ℕ} (hi : i < t.length) :
    (sides false D).count (End.tangle i) + (sides true D).count (End.tangle i) = 1 := by
  have h0 : ∀ b, (V.flatMap (legSides b)).count (End.tangle i) = 0 := fun b =>
    List.count_eq_zero.2 fun hm => by
      obtain ⟨v, -, hv⟩ := List.mem_flatMap.1 hm
      obtain ⟨l, -, hl⟩ := List.mem_map.1 hv
      cases hl
  rw [(h.perm false).count_eq, (h.perm true).count_eq, List.count_append, List.count_append, h0, h0]
  exact (count_rowSides i 0 t).trans (if_pos ⟨Nat.zero_le i, by omega⟩)

/-- All the marks of a reading. -/
def readMarks (R : Reading) : List Mark :=
  R.1.marks ++ (R.2.map Prod.snd).flatten

/-- After a simple tangle every crossing has its two marks. -/
theorem readMarks_readLayer {R : Reading} {l : SimpleTangle Label Vertex}
    (h : HasSides R.1 (l.bottom Vertex.bot) V)
    (hm : (readMarks R).Perm (allMarks R.1.chords.length)) :
    (readMarks (readLayer 0 R l)).Perm (allMarks (readLayer 0 R l).1.chords.length) := by
  obtain ⟨A, v | a | a | ⟨a, b, o⟩, B⟩ := l
  · have h1 : (readLayer 0 R (A, .inl v, B)).1.marks = R.1.marks := by
      cases h1 : v.away 1 <;> cases h2 : v.away 2 <;>
        simp [readLayer, vertex, marks, words, edge, mapEnds, setStrands, setEnds, h1, h2,
          Function.comp_def]
    rw [readMarks, h1]
    exact hm
  · have h1 : ((contract A.length (A.length + 1) R.1).marks).Perm R.1.marks ∧
        (contract A.length (A.length + 1) R.1).chords = R.1.chords := by
      unfold contract
      split_ifs
      · exact ⟨(List.Perm.of_eq (marks_mapEnds' _ _)).trans
          ((marks_fuse_perm _ _).trans (List.Perm.of_eq (marks_mapEnds' _ _))), chords_fuse _ _⟩
      · exact ⟨List.Perm.refl _, rfl⟩
    simp only [readLayer, Nat.zero_add]
    rw [show ((contract A.length (A.length + 1) R.1).setLoops []).chords = R.1.chords from h1.2]
    refine List.Perm.trans ?_ hm
    have h2 := h1.1.append_right (R.2.map Prod.snd).flatten
    rw [marks, words, List.flatten_append] at h2
    simpa [readMarks, marks, words, Function.comp_def] using h2
  · have h1 : (readLayer 0 R (A, .inr (.inr (.inl a)), B)).1.marks = R.1.marks := by
      obtain ⟨c, _ | _⟩ := a <;>
        simp [readLayer, cup, marks, words, edge, mapEnds, setStrands, setEnds, Function.comp_def]
    rw [readMarks, h1]
    exact hm
  · have h' : HasSides R.1 (A ++ [a, b] ++ B) V := h
    have h1 : (readLayer 0 R (A, .inr (.inr (.inr (a, b, o))), B)).1.marks.Perm
        (pieceMark o R.1.chords.length :: legMark o R.1.chords.length :: R.1.marks) := by
      simp only [readLayer, Nat.zero_add]
      refine (List.Perm.of_eq (marks_mapEnds' _ _)).trans ?_
      refine (marks_insertAt_perm _ ?_).trans ((marks_insertAt_perm _ ?_).cons _)
      · rw [sides_insertAt, sides_insertAt]
        exact h'.count_tangle (by simp)
      · exact h'.count_tangle (by simp)
    have h2 : (readLayer 0 R (A, .inr (.inr (.inr (a, b, o))), B)).1.chords.length =
      R.1.chords.length + 1 := by simp [readLayer, setChords]
    rw [h2, allMarks_succ]
    refine (h1.append_right _).trans ((hm.cons _).cons _ |>.trans ?_)
    refine List.perm_append_comm (l₁ := [_, _]) |>.trans (List.Perm.append_left _ ?_)
    cases o
    · exact List.Perm.swap _ _ _
    · exact List.Perm.refl _

/-- Every crossing of a word has its two marks. -/
theorem readMarks_read {w : List (SimpleTangle Label Vertex)}
    (hw : IsPath TangleEnd.flip Vertex.bot Vertex.top [] w t) :
    (readMarks (read [] w)).Perm (allMarks (read [] w).1.chords.length) := by
  have key : ∀ (w : List (SimpleTangle Label Vertex)) (A : List (TangleEnd Label)) (R : Reading)
      (V : List Vertex), HasSides R.1 A V → (readMarks R).Perm (allMarks R.1.chords.length) →
      IsPath TangleEnd.flip Vertex.bot Vertex.top A w t →
      (readMarks (w.foldl (readLayer 0) R)).Perm
        (allMarks (w.foldl (readLayer 0) R).1.chords.length) := by
    intro w
    induction w with
    | nil => exact fun A R V h hm _ => hm
    | cons l w ih =>
      rintro A R V h hm ⟨rfl, h'⟩
      exact ih _ _ _ (HasSides.readLayer h) (readMarks_readLayer h hm) h'
  exact key w [] (readRow []) [] hasSides_readRow
    (by simp [readMarks, readRow, marks, words, allMarks]) hw

/-- An entry of a list is found by its key when the keys are different. -/
theorem lookup_of_mem {L : List (Label × List Mark)} (hL : (L.map Prod.fst).Nodup)
    {a : Label × List Mark} (ha : a ∈ L) : L.lookup a.1 = some a.2 := by
  induction L with
  | nil => simp at ha
  | cons b L ih =>
    rw [List.map_cons, List.nodup_cons] at hL
    rw [List.lookup_cons]
    rcases List.mem_cons.1 ha with rfl | ha
    · simp
    · have : (a.1 == b.1) = false := beq_eq_false_iff_ne.2 fun e =>
        hL.1 (e ▸ List.mem_map_of_mem ha)
      simp [this, ih hL.2 ha]

/-- A vertex is found by its number when the numbers are different. -/
theorem find?_number (hV : (V.map Vertex.number).Nodup) {v : Vertex} (hv : v ∈ V) :
    V.find? (fun u => u.number = v.number) = some v := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (List.find?_isSome
    (p := fun u => decide (u.number = v.number)).2 ⟨v, hv, decide_eq_true rfl⟩)
  rw [hu, List.inj_on_of_nodup_map hV (List.mem_of_find?_eq_some hu) hv
    (by simpa using List.find?_some hu)]

variable {w : Picture [] t}

/-- Different vertices of a numbered picture have different numbers. -/
theorem IsNumbered.nodup_numbers (hw : IsNumbered w) : ((couponsOf w.1).map Vertex.number).Nodup :=
  hw.vertices.nodup_iff.2 List.nodup_range

/-- Different closed components of a numbered picture have different labels. -/
theorem IsNumbered.nodup_labels (hw : IsNumbered w) : ((read [] w.1).2.map Prod.fst).Nodup :=
  hw.components.nodup_iff.2 (List.nodup_range.map fun a b h => by injection h)

/-- The vertices of a numbered picture keep their numbers and their signs. -/
theorem IsNumbered.getElem?_vertices (hw : IsNumbered w) {v : Vertex} (hv : v ∈ couponsOf w.1) :
    (gauss w).vertices[v.number]? = some v.sign := by
  change (List.map _ (List.range _))[v.number]? = _
  rw [List.getElem?_map, List.getElem?_range
    (List.mem_range.1 (hw.vertices.subset (List.mem_map_of_mem hv))), Option.map_some,
    find?_number hw.nodup_numbers hv]
  rfl

/-- An edge starts at a leg of a vertex of a numbered picture when it leads away from the vertex,
and stops there otherwise. -/
theorem IsNumbered.leg_mem_iff (hw : IsNumbered w) {v : Vertex} (hv : v ∈ couponsOf w.1) {l : Leg} :
    End.leg v.number l ∈ sides b (gauss w) ↔ v.away l ≠ b :=
  (hasSides_read w.2).leg_mem_iff.trans
    ⟨fun ⟨_, hu, e, h⟩ => List.inj_on_of_nodup_map hw.nodup_numbers hu hv e ▸ h,
      fun h => ⟨v, hv, rfl, h⟩⟩

/-- The closed components of a numbered picture keep their numbers. -/
theorem IsNumbered.getElem?_loops_iff (hw : IsNumbered w) {k : ℕ} {m : List Mark} :
    (gauss w).loops[k]? = some m ↔ (Label.loop k, m) ∈ (read [] w.1).2 := by
  have h1 {a : Label × List Mark} (ha : a ∈ (read [] w.1).2) (hk : a.1 = Label.loop k) :
      (gauss w).loops[k]? = some a.2 := by
    obtain ⟨j, hj, e⟩ := List.mem_map.1 (hw.components.subset (List.mem_map_of_mem ha))
    obtain rfl : j = k := Label.loop.inj (e.trans hk)
    change (List.map _ (List.range _))[j]? = _
    rw [List.getElem?_map, List.getElem?_range (List.mem_range.1 hj), Option.map_some, e,
      lookup_of_mem hw.nodup_labels ha]
    rfl
  refine ⟨fun h => ?_, fun h => h1 h rfl⟩
  obtain ⟨a, ha, e⟩ := List.mem_map.1 (hw.components.symm.subset (List.mem_map_of_mem
    (List.mem_range.2 (length_loops_gauss w ▸ (List.getElem?_eq_some_iff.1 h).1))))
  rw [h1 ha e, Option.some_inj] at h
  rwa [← e, ← h]

/-- The closed components of a numbered picture. -/
theorem IsNumbered.loops_perm (hw : IsNumbered w) :
    (gauss w).loops.Perm ((read [] w.1).2.map Prod.snd) := by
  have h1 : (read [] w.1).2.map Prod.snd = ((read [] w.1).2.map Prod.fst).map fun c =>
      ((read [] w.1).2.lookup c).getD [] := by
    rw [List.map_map]
    exact List.map_congr_left fun a ha => by simp [lookup_of_mem hw.nodup_labels ha]
  rw [h1]
  refine List.Perm.trans (List.Perm.of_eq ?_) (hw.components.map _).symm
  rw [List.map_map]
  rfl

/-- The marks of the Gauss diagram of a numbered picture. -/
theorem IsNumbered.marks_perm (hw : IsNumbered w) :
    (gauss w).marks.Perm (allMarks (gauss w).chords.length) := by
  refine List.Perm.trans ?_ (readMarks_read w.2)
  have h1 := hw.loops_perm.flatten.append_left ((read [] w.1).1.strands.map fun s => s.2.1).flatten
  rw [readMarks, marks, marks, words, words, (hasSides_read w.2).loops, List.append_nil,
    List.flatten_append]
  exact h1

/-- The tangle ends and the legs of a reading. -/
theorem HasSides.strandEnds_perm (h : HasSides D t V) : D.strandEnds.Perm
    ((List.range t.length).map End.tangle ++
      (V.map Vertex.number).flatMap fun v => [End.leg v 0, End.leg v 1, End.leg v 2]) := by
  refine List.perm_iff_count.2 fun e => ?_
  rw [count_strandEnds]
  refine Eq.trans (congrArg₂ (· + ·) ((h.perm false).count_eq e) ((h.perm true).count_eq e)) ?_
  simp only [List.count_append]
  have h1 : ∀ V : List Vertex, (V.flatMap (legSides false)).count e +
      (V.flatMap (legSides true)).count e = ((V.map Vertex.number).flatMap
        fun v => [End.leg v 0, End.leg v 1, End.leg v 2]).count e := fun V => by
    induction V with
    | nil => rfl
    | cons v V ih =>
      simp only [List.flatMap_cons, List.map_cons, List.count_append, ← ih, legSides]
      cases h4 : v.away 0 <;> cases h5 : v.away 1 <;> cases h6 : v.away 2 <;>
        simp [h4, h5, h6, List.count_cons, List.filter] <;> omega
  have h2 : ∀ (t : List (TangleEnd Label)) k, (rowSides false k t).count e +
      (rowSides true k t).count e = ((List.range' k t.length).map End.tangle).count e := fun t => by
    induction t with
    | nil => exact fun _ => rfl
    | cons a t ih =>
      intro k
      rw [rowSides_cons, rowSides_cons, List.length_cons, List.range'_succ, List.map_cons]
      have := ih (k + 1)
      obtain ⟨c, _ | _⟩ := a <;> simp [List.count_cons] at this ⊢ <;> omega
  rw [← h1, List.range_eq_range', ← h2]
  omega

/-- The Gauss diagram of a numbered picture is valid. -/
theorem IsNumbered.valid (hw : IsNumbered w) : (gauss w).Valid := by
  have h := hasSides_read w.2
  refine ⟨(h.strandEnds_perm.trans ((hw.vertices.flatMap_right _).append_left _)).trans
    (List.Perm.of_eq ?_), ?_⟩
  · have h1 : (gauss w).ends = t.length := h.ends
    have h2 : (gauss w).caps = 0 := h.caps
    rw [skeletonEnds, h1, h2, length_vertices_gauss, List.range_zero, List.map_nil,
      List.append_nil]
  · refine (hw.marks_perm.filter _).trans (List.Perm.of_eq (List.filter_eq_self.2 fun x hx => ?_))
    obtain ⟨c, -, rfl | rfl⟩ := mem_allMarks hx <;> rfl

/-- The Gauss diagram of a picture has no wens. -/
theorem IsNumbered.wen_notMem (hw : IsNumbered w) : Mark.wen ∉ (gauss w).marks := fun h => by
  obtain ⟨c, -, hc | hc⟩ := mem_allMarks (hw.marks_perm.subset h) <;> cases hc

end RefinedNotions.TrivalentIsotopy
