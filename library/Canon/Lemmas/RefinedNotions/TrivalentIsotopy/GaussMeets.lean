/-
The Reidemeister moves of the Gauss diagram at a part of a sliced picture.
-/
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.GaussBigon
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.GaussSlide
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.ReadPlanar
import Canon.Lemmas.WFoam.UnwenMoves

/-!
# The Reidemeister moves of a sliced picture

A part of a sliced picture in which a Reidemeister move takes place shows consecutive passages
through its crossings. So the move applies to the Gauss diagram of the picture, and the Gauss
diagrams before and after it are isotopic.

## Main results

The names are in the namespace `RefinedNotions.TrivalentIsotopy`.

* `IsNumbered.joins`: consecutive passages through the crossings of a part of a picture.
* `isotopic_curl`, `isotopic_bigon`, `isotopic_triangle`, `isotopic_slide`: the Gauss diagrams of a
  picture before and after a Reidemeister move are isotopic.
-/

namespace RefinedNotions.TrivalentIsotopy

open WFoamB WFoamB.Diagram WFoamB.SKTG Published3 Diagram.Layered Function

variable {t : List (TangleEnd Label)} {w w' : Picture [] t}
  {B C M M' : List (SimpleTangle Label Vertex)} {p q : List (TangleEnd Label)}

theorem IsNumbered.mem_marks (hw : IsNumbered w) (e : w.1 = B ++ M.map (Layer.whisker p q) ++ C)
    {i : ℕ} (hi : i < (crossed M).length) (o : Bool) :
    pieceMark o ((crossed B).length + i) ∈ (gauss w).marks := by
  refine hw.pieceMark_mem_iff.2 ?_
  rw [e, crossed_append, crossed_append, crossed_whisker, List.length_append, List.length_append]
  omega

/-- The signs of the crossings of a part of a picture. -/
theorem sgn_gauss (e : w.1 = B ++ M.map (Layer.whisker p q) ++ C) {i : ℕ}
    {x : TangleEnd Label × TangleEnd Label × Bool} (h : (crossed M)[i]? = some x) :
    sgn (gauss w) ((crossed B).length + i) = crossingSign x := by
  have hi := (List.getElem?_eq_some_iff.1 h).1
  rw [sgn, List.getD_eq_getElem?_getD, chords_gauss, List.getElem?_map, e, crossed_append,
    crossed_append, crossed_whisker, List.append_assoc,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left hi, h]
  rfl

/-- **Consecutive passages** through the crossings of a part of a picture are consecutive in the
Gauss diagram. -/
theorem IsNumbered.joins (hw : IsNumbered w) (e : w.1 = B ++ M.map (Layer.whisker p q) ++ C)
    (hM : M ≠ []) {a b : ℕ} {i o o' : Bool} (ha : a < (crossed M).length)
    (hb : b < (crossed M).length)
    (h : ∀ (α : Type) (ι : α → α) (F : Mark → Bool → α) (E : End → α) (n : ℕ) (u v : List α),
      Involutive ι → FitsWord ι F E n M u v →
        F (pieceMark o' (n + b)) (!i) = ι (F (pieceMark o (n + a)) i)) :
    Joins i (pieceMark o ((crossed B).length + a)) (pieceMark o' ((crossed B).length + b))
      (gauss w) := by
  have ho := isOpen_of_valid hw.valid hw.wen_notMem
  cases i
  · refine meets_of_follows ho (hw.mem_marks e ha _) fun α ι F E hι hF => ?_
    obtain ⟨u, v, h1⟩ := FitsWord.exists_local hM (e ▸ (hw.follows_gauss_iff hι).1 hF)
    exact (hι.eq_iff.2 (h α ι F E _ u v hι h1)).symm
  · refine meets_of_follows ho (hw.mem_marks e hb _) fun α ι F E hι hF => ?_
    obtain ⟨u, v, h1⟩ := FitsWord.exists_local hM (e ▸ (hw.follows_gauss_iff hι).1 hF)
    exact h α ι F E _ u v hι h1

/-- A move that keeps the signs of the crossings. -/
theorem isotopic_of_leads {d e d' : Diagram Bool} (hd : IsDiagram d) (hd' : IsDiagram d')
    (h' : IsRewritten e d') (he : e.chords = d.chords) (h : Leads (sgn d) d e) :
    Isotopic d d' := by
  obtain ⟨h1, h2⟩ := h'.symm.isotopic hd'
  have h3 : sgn e = sgn d := by
    unfold sgn
    rw [he]
  exact (h.isotopic (numbers_self hd.1) hd (h3 ▸ numbers_self h1.1)).2.trans _ _ _ (h2.symm _ _)

/-- A curl is replaced by the curl on the other side of the strand. -/
theorem isotopic_curl (ht : t.length = 1 ∨ t.length = 2) (hw : IsNumbered w) (hw' : IsNumbered w')
    (hlen : (gauss w').loops.length = (gauss w).loops.length) (hM : IsCurlExchange M M')
    (e : w.1 = B ++ M.map (Layer.whisker p q) ++ C)
    (e' : w'.1 = B ++ M'.map (Layer.whisker p q) ++ C) : Isotopic (gauss w) (gauss w') := by
  have h := isRewritten_curl hw hw' hlen hM e e' rfl
  obtain ⟨a, o, rfl, rfl⟩ := hM
  have h1 := hw.joins (a := 0) (b := 0) (i := a.2) (o := o) (o' := !o) e (List.cons_ne_nil _ _)
    Nat.one_pos Nat.one_pos fun α ι F E n u v hι h => by
      rw [← legMark_eq]
      exact ((fitsWord_curl hι).1 h).2.2
  refine isotopic_of_leads (hw.isDiagram ht) (hw'.isDiagram ht) h rfl ?_
  cases o
  exacts [leads_moveR1s h1.symm, leads_moveR1s h1]

/-- Two crossings that cancel are removed. -/
theorem isotopic_bigon (ht : t.length = 1 ∨ t.length = 2) (hw : IsNumbered w) (hw' : IsNumbered w')
    (hlen : (gauss w').loops.length = (gauss w).loops.length) {a b : TangleEnd Label} {o : Bool}
    (e : w.1 = B ++ [([], Piece.cross a b o, []), ([], Piece.cross b a (!o), [])].map
      (Layer.whisker p q) ++ C)
    (e' : w'.1 = B ++ C) : Isotopic (gauss w) (gauss w') := by
  obtain ⟨n, hn⟩ : ∃ n, (crossed B).length = n := ⟨_, rfl⟩
  have h := isRewritten_bigon hw hw' hlen e e' hn
  have h1 := hw.joins (a := 0) (b := 1) (i := a.2) (o := o) (o' := o) e (List.cons_ne_nil _ _)
    Nat.two_pos Nat.one_lt_two fun α ι F E n u v hι h => (fitsWord_bigon.1 h).2.2.1
  have h2 := hw.joins (a := 0) (b := 1) (i := b.2) (o := !o) (o' := !o) e (List.cons_ne_nil _ _)
    Nat.two_pos Nat.one_lt_two fun α ι F E n u v hι h => by
      rw [← legMark_eq, ← legMark_eq]
      exact (fitsWord_bigon.1 h).2.2.2
  have hs : sgn (gauss w) n ≠ sgn (gauss w) (n + 1) := by
    have h1 := sgn_gauss e (i := 0) rfl
    have h2 := sgn_gauss e (i := 1) rfl
    rw [hn] at h1 h2
    rw [← Nat.add_zero n, h1, Nat.add_zero, h2]
    dsimp only [crossingSign]
    cases a.2 <;> cases b.2 <;> cases o <;> decide
  have hm : ∀ c ∈ [n, n + 1], c ∈ names (gauss w) := by
    have h3 := fun i hi => hn ▸ hw.mem_marks e (i := i) hi true
    intro c hc
    obtain rfl | rfl : c = n ∨ c = n + 1 := by simpa using hc
    exacts [.inl (h3 0 Nat.two_pos), .inl (h3 1 Nat.one_lt_two)]
  rw [hn, Nat.add_zero] at h1 h2
  have h3 : Leads (sgn (gauss w)) (gauss w) (without [n, n + 1] (gauss w)) := by
    cases o
    exacts [leads_moveR2 h2 h1 hs, leads_moveR2 h1 h2 hs]
  have hd := hw.isDiagram ht
  obtain ⟨f, h4⟩ := (numbers_self hd.1).without hm
  rw [List.map_id] at h4
  exact (h3.isotopic (numbers_self hd.1) hd h4).2.trans _ _ _
    ((h.symm.isotopic (hw'.isDiagram ht)).2.symm _ _)

/-- Exchanges of different marks may be made in the reverse order. -/
theorem swapMarks_reverse {x₁ y₁ x₂ y₂ x₃ y₃ : Mark} (h : [x₁, y₁, x₂, y₂, x₃, y₃].Nodup)
    (d : Diagram Bool) : ((d.swapMarks x₁ y₁).swapMarks x₂ y₂).swapMarks x₃ y₃ =
      ((d.swapMarks y₃ x₃).swapMarks y₂ x₂).swapMarks y₁ x₁ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨⟨-, h1, h2, h3, h4⟩, ⟨h5, h6, h7, h8⟩, ⟨-, h9, h10⟩, ⟨h11, h12⟩, -⟩ := h
  rw [swapMarks_comm d y₃, swapMarks_comm _ y₂, swapMarks_comm _ y₁,
    swapMarks_swapMarks_comm d h1 h2 h5 h6, swapMarks_swapMarks_comm _ h3 h4 h7 h8,
    swapMarks_swapMarks_comm d h9 h10 h11 h12]

/-- A strand is moved across the crossing of two others. -/
theorem isotopic_triangle (ht : t.length = 1 ∨ t.length = 2) (hw : IsNumbered w)
    (hw' : IsNumbered w') (hlen : (gauss w').loops.length = (gauss w).loops.length)
    {a b c : TangleEnd Label} {o : Bool}
    (e : w.1 = B ++ [([], Piece.cross a b o, [c]), ([b], Piece.cross a c o, []),
      ([], Piece.cross b c o, [a])].map (Layer.whisker p q) ++ C)
    (e' : w'.1 = B ++ [([a], Piece.cross b c o, []), ([], Piece.cross a c o, [b]),
      ([c], Piece.cross a b o, [])].map (Layer.whisker p q) ++ C) :
    Isotopic (gauss w) (gauss w') := by
  obtain ⟨n, hn⟩ : ∃ n, (crossed B).length = n := ⟨_, rfl⟩
  have h := isRewritten_triangle hw hw' hlen e e' hn
  have hl : ∀ i < 3, i < (crossed [([], Piece.cross a b o, [c]), ([b], Piece.cross a c o, []),
    ([], Piece.cross b c o, [a])]).length := fun _ h => h
  have h1 := hw.joins (a := 0) (b := 1) (i := a.2) (o := o) (o' := o) e (List.cons_ne_nil _ _)
    (hl _ (by decide)) (hl _ (by decide)) fun α ι F E n u v hι h => (fitsWord_triangle.1 h).2.2.1
  have h2 := hw.joins (a := 0) (b := 2) (i := b.2) (o := !o) (o' := o) e (List.cons_ne_nil _ _)
    (hl _ (by decide)) (hl _ (by decide)) fun α ι F E n u v hι h => by
      rw [← legMark_eq]
      exact (fitsWord_triangle.1 h).2.2.2.1
  have h3 := hw.joins (a := 1) (b := 2) (i := c.2) (o := !o) (o' := !o) e (List.cons_ne_nil _ _)
    (hl _ (by decide)) (hl _ (by decide)) fun α ι F E n u v hι h => by
      rw [← legMark_eq, ← legMark_eq]
      exact (fitsWord_triangle.1 h).2.2.2.2
  have s1 : sgn (gauss w) n = ((a.2 == b.2) == o) :=
    hn ▸ sgn_gauss e (i := 0) (x := (a, b, o)) rfl
  have s2 : sgn (gauss w) (n + 1) = ((a.2 == c.2) == o) := hn ▸ sgn_gauss e (x := (a, c, o)) rfl
  have s3 : sgn (gauss w) (n + 2) = ((b.2 == c.2) == o) := hn ▸ sgn_gauss e (x := (b, c, o)) rfl
  rw [hn, Nat.add_zero] at h1 h2
  rw [hn] at h3
  have hs : ∀ i j k o : Bool, (((i == j) == o) == ((i == k) == o)) = (j == k) ∧
      (((i == k) == o) == ((j == k) == o)) = (i == j) ∧
      (((j == k) == o) == ((i == k) == o)) = ((!j) == !i) ∧
      (((i == k) == o) == ((i == j) == o)) = ((!k) == !j) := by decide
  have hs := hs a.2 b.2 c.2 o
  rw [← s1, ← s2, ← s3] at hs
  obtain ⟨hs1, hs2, hs3, hs4⟩ := hs
  refine isotopic_of_leads (hw.isDiagram ht) (hw'.isDiagram ht) h rfl ?_
  cases o
  · have h4 := leads_moveR3 (by omega) (by omega) (by omega) h3.symm h2.symm
      h1.symm hs3 hs4
    rwa [swapMarks_reverse] at h4
    change [pieceMark true (n + 2), pieceMark true (n + 1), pieceMark false (n + 2),
      pieceMark true n, pieceMark false (n + 1), pieceMark false n].Nodup
    simp [pieceMark_eq_iff]
  · exact leads_moveR3 (by omega) (by omega) (by omega) h1 h2 h3 hs1 hs2

/-- A strand that crosses the edge below a vertex is moved across the vertex. -/
theorem isotopic_slide (ht : t.length = 1 ∨ t.length = 2) (hw : IsNumbered w) (hw' : IsNumbered w')
    (hlen : (gauss w').loops.length = (gauss w).loops.length) {z : TangleEnd Label} {o : Bool}
    {k : Vertex}
    (e : w.1 = B ++ (Layer.pass z o [] k.bot ++ [([], Piece.node k, [z])]).map
      (Layer.whisker p q) ++ C)
    (e' : w'.1 = B ++ (([z], Piece.node k, []) :: Layer.pass z o [] k.top).map
      (Layer.whisker p q) ++ C) : Isotopic (gauss w) (gauss w') := by
  obtain ⟨hc, hv, h⟩ := nextTo_node hw e rfl
  have hd := hw.isDiagram ht
  have h1 : Slide (gauss w) (slide o k.number 0 (crossed B).length (gauss w)) :=
    ⟨o, _, List.mem_range.2 hv, 0, _, List.mem_range.2 hc, by rwa [← legMark_def], rfl⟩
  exact .trans _ _ _ (.rel _ _ ⟨hd, hd.slide h1, .inr (.inr (.inr (.inr (.inr h1))))⟩)
    ((isRewritten_slide ht hw hw' hlen e e' rfl).isotopic (hd.slide h1)).2

end RefinedNotions.TrivalentIsotopy
