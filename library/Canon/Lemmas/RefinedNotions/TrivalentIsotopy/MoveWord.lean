import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.LocalWord
import Canon.Lemmas.WFoam.Eval.Restrict
import Canon.Lemmas.WFoam.SKTG.Plane.Pieces

/-!
# Words that show a Reidemeister move

A plane diagram to which a Reidemeister move applies is drawn by a word in which the crossings and
the vertex of the move follow each other, as on one side of the corresponding move of sliced
diagrams.

## Main results

* `RefinedNotions.TrivalentIsotopy.exists_draws_curl`,
  `RefinedNotions.TrivalentIsotopy.exists_draws_bigon`,
  `RefinedNotions.TrivalentIsotopy.exists_draws_triangle`,
  `RefinedNotions.TrivalentIsotopy.exists_draws_slide`: the first, the second, the third and the fourth
  move.
-/

namespace RefinedNotions.TrivalentIsotopy

open WFoamB WFoamB.Diagram WFoamB.SKTG Published3 Diagram.Layered

variable {d : Diagram Bool} {w : List (SimpleTangle Label Vertex)} {l : List (ℕ ⊕ ℕ)}
  {a b c v : ℕ} {o i j k : Bool}

/-- A crossing whose right strand is named first. -/
theorem Draws.crossing_not {A B : List (Port × Bool)} {f g : Bool} (hc : c < d.chords.length)
    (hs : ((i == j) != o) = sgn d c)
    (h : Draws d w l (A ++ (Sum.inl (legMark o c, j), f) :: (Sum.inl (pieceMark o c, i), g) :: B)) :
    Draws d (w ++ [(rowEnds d A, Piece.cross (placeEnd d (Sum.inl (legMark o c, j)))
        (placeEnd d (Sum.inl (pieceMark o c, i))) (!o), rowEnds d B)])
      (l ++ [.inl c]) (A ++ (across d (Sum.inl (pieceMark o c, !i)), true) ::
        (across d (Sum.inl (legMark o c, !j)), true) :: B) := by
  cases o
  · exact Draws.crossing (o := true) c hc (by rw [← hs]; cases i <;> cases j <;> rfl) h
  · exact Draws.crossing (o := false) c hc (by rw [← hs]; cases i <;> cases j <;> rfl) h

/-- A strand keeps its colour and its direction at a crossing. -/
theorem placeEnd_of_across (h : IsDiagram d) (hc : c < d.chords.length) {p : Port} :
    (across d (Sum.inl (pieceMark o c, !i)) = p →
      placeEnd d p = placeEnd d (Sum.inl (pieceMark o c, i))) ∧
    (across d (Sum.inl (legMark o c, !i)) = p →
      placeEnd d p = placeEnd d (Sum.inl (legMark o c, i))) := by
  constructor <;> rintro rfl
  · rw [placeEnd_across h.1 h.2.2.1 (mark_mem_ports h.2.1 hc o _).1]
    simp [placeEnd, TangleEnd.flip]
  · rw [placeEnd_across h.1 h.2.2.1 (mark_mem_ports h.2.1 hc o _).2]
    simp [placeEnd, TangleEnd.flip]

theorem exists_flags {α : Type*} {M : List (α × Bool)} {p : α} {W : List α}
    (h : M.map Prod.fst = p :: W) : ∃ f N, M = (p, f) :: N ∧ N.map Prod.fst = W := by
  obtain ⟨⟨_, f⟩, N, rfl, rfl, hN⟩ := List.map_eq_cons_iff.1 h
  exact ⟨f, N, rfl, hN⟩

/-- Two crossings that cancel. -/
theorem isLocalWord_bigon (h : IsDiagram d) (ha : a < d.chords.length) (hb : b < d.chords.length)
    (hsa : ((i == j) == o) = sgn d a) (hsb : ((i == j) != o) = sgn d b)
    (h1 : across d (Sum.inl (pieceMark o a, !i)) = Sum.inl (pieceMark o b, i))
    (h2 : across d (Sum.inl (legMark o a, !j)) = Sum.inl (legMark o b, j)) {x y : TangleEnd Label}
    (hx : placeEnd d (Sum.inl (pieceMark o a, i)) = x)
    (hy : placeEnd d (Sum.inl (legMark o a, j)) = y) :
    IsLocalWord d [([], Piece.cross x y o, []), ([], Piece.cross y x (!o), [])] [.inl a, .inl b]
      [Sum.inl (pieceMark o a, i), Sum.inl (legMark o a, j)]
      [Sum.inl (legMark o b, !j), Sum.inl (pieceMark o b, !i)] := by
  intro w l A M B hM h'
  obtain ⟨f, M, rfl, hM1⟩ := exists_flags hM
  obtain ⟨g, M, rfl, hM2⟩ := exists_flags hM1
  obtain rfl := List.map_eq_nil_iff.1 hM2
  have h3 := h'.crossing a ha hsa
  rw [h1, h2] at h3
  have h4 := h3.crossing_not hb hsb
  rw [(placeEnd_of_across h ha).1 h1, (placeEnd_of_across h ha).2 h2, hx, hy] at h4
  simpa [Layer.whisker] using h4

/-- Three crossings that form a triangle, from the bottom. -/
theorem isLocalWord_triangle (h : IsDiagram d) (ha : a < d.chords.length)
    (hb : b < d.chords.length) (hc : c < d.chords.length)
    (hsa : ((i == j) == o) = sgn d a) (hsb : ((i == k) == o) = sgn d b)
    (hsc : ((j == k) == o) = sgn d c)
    (h1 : across d (Sum.inl (pieceMark o a, !i)) = Sum.inl (pieceMark o b, i))
    (h2 : across d (Sum.inl (legMark o a, !j)) = Sum.inl (pieceMark o c, j))
    (h3 : across d (Sum.inl (legMark o b, !k)) = Sum.inl (legMark o c, k)) {x y z : TangleEnd Label}
    (hx : placeEnd d (Sum.inl (pieceMark o a, i)) = x)
    (hy : placeEnd d (Sum.inl (legMark o a, j)) = y)
    (hz : placeEnd d (Sum.inl (legMark o b, k)) = z) :
    IsLocalWord d [([], Piece.cross x y o, [z]), ([y], Piece.cross x z o, []),
        ([], Piece.cross y z o, [x])] [.inl a, .inl b, .inl c]
      [Sum.inl (pieceMark o a, i), Sum.inl (legMark o a, j), Sum.inl (legMark o b, k)]
      [Sum.inl (pieceMark o b, !i), Sum.inl (pieceMark o c, !j), Sum.inl (legMark o c, !k)] := by
  intro w l A M B hM h'
  obtain ⟨f, M, rfl, hM1⟩ := exists_flags hM
  obtain ⟨g, M, rfl, hM2⟩ := exists_flags hM1
  obtain ⟨g', M, rfl, hM3⟩ := exists_flags hM2
  obtain rfl := List.map_eq_nil_iff.1 hM3
  have h4 := h'.crossing a ha hsa
  rw [h1, h2] at h4
  have h5 := Draws.crossing (A := A ++ [(Sum.inl (pieceMark o c, j), true)]) (B := B) b hb hsb
    (by simpa using h4)
  rw [h3] at h5
  have h6 := Draws.crossing (A := A) (B := (across d (Sum.inl (pieceMark o b, !i)), true) :: B)
    c hc hsc (by simpa using h5)
  have e1 := (placeEnd_of_across (i := i) (o := o) h ha).1 h1
  have e2 := (placeEnd_of_across (i := j) (o := o) h ha).2 h2
  have e3 := (placeEnd_of_across (i := k) (o := o) h hb).2 h3
  have e4 := (placeEnd_of_across (i := i) (o := o) h hb).1 rfl
  simpa [Layer.whisker, rowEnds, hx, hy, hz, e1, e2, e3, e4] using h6

/-- Three crossings that form a triangle, from the top. -/
theorem isLocalWord_triangle' (h : IsDiagram d) (ha : a < d.chords.length)
    (hb : b < d.chords.length) (hc : c < d.chords.length)
    (hsa : ((i == j) == o) = sgn d a) (hsb : ((i == k) == o) = sgn d b)
    (hsc : ((j == k) == o) = sgn d c)
    (h1 : across d (Sum.inl (pieceMark o b, !i)) = Sum.inl (pieceMark o a, i))
    (h2 : across d (Sum.inl (pieceMark o c, !j)) = Sum.inl (legMark o a, j))
    (h3 : across d (Sum.inl (legMark o c, !k)) = Sum.inl (legMark o b, k)) {x y z : TangleEnd Label}
    (hx : placeEnd d (Sum.inl (pieceMark o b, i)) = x)
    (hy : placeEnd d (Sum.inl (pieceMark o c, j)) = y)
    (hz : placeEnd d (Sum.inl (legMark o c, k)) = z) :
    IsLocalWord d [([x], Piece.cross y z o, []), ([], Piece.cross x z o, [y]),
        ([z], Piece.cross x y o, [])] [.inl c, .inl b, .inl a]
      [Sum.inl (pieceMark o b, i), Sum.inl (pieceMark o c, j), Sum.inl (legMark o c, k)]
      [Sum.inl (pieceMark o a, !i), Sum.inl (legMark o a, !j), Sum.inl (legMark o b, !k)] := by
  intro w l A M B hM h'
  obtain ⟨f, M, rfl, hM1⟩ := exists_flags hM
  obtain ⟨g, M, rfl, hM2⟩ := exists_flags hM1
  obtain ⟨g', M, rfl, hM3⟩ := exists_flags hM2
  obtain rfl := List.map_eq_nil_iff.1 hM3
  have h4 := Draws.crossing (A := A ++ [(Sum.inl (pieceMark o b, i), f)]) (B := B) c hc hsc
    (by simpa using h')
  rw [h2, h3] at h4
  have h5 := Draws.crossing (A := A) (B := (Sum.inl (legMark o a, j), true) :: B) b hb hsb
    (by simpa using h4)
  rw [h1] at h5
  have h6 := Draws.crossing (A := A ++ [(across d (Sum.inl (legMark o b, !k)), true)]) (B := B)
    a ha hsa (by simpa using h5)
  have e1 := (placeEnd_of_across (i := i) (o := o) h hb).1 h1
  have e2 := (placeEnd_of_across (i := j) (o := o) h hc).1 h2
  have e3 := (placeEnd_of_across (i := k) (o := o) h hc).2 h3
  have e4 := (placeEnd_of_across (i := k) (o := o) h hb).2 rfl
  simpa [Layer.whisker, rowEnds, hx, hy, hz, e1, e2, e3, e4] using h6

/-- A curl to the right. -/
def rightCurl (x : TangleEnd Label) (s : Bool) : List (SimpleTangle Label Vertex) :=
  [([x], Piece.cup x, []), ([], Piece.cross x x s, [x.flip]), ([x], Piece.cap x.flip, [])]

/-- A curl to the left. -/
def leftCurl (x : TangleEnd Label) (s : Bool) : List (SimpleTangle Label Vertex) :=
  [([], Piece.cup x.flip, [x]), ([x.flip], Piece.cross x x s, []), ([], Piece.cap x, [x])]

/-- A kink. -/
theorem isLocalWord_kink (h : IsDiagram d) (hc : c < d.chords.length)
    (h1 : across d (Sum.inl (pieceMark o c, true)) = Sum.inl (legMark o c, false))
    {x : TangleEnd Label} (hx : placeEnd d (Sum.inl (pieceMark o c, false)) = x) :
    IsLocalWord d (if sgn d c = o then rightCurl x (sgn d c) else leftCurl x (sgn d c))
      [.inl c] [Sum.inl (pieceMark o c, false)] [Sum.inl (legMark o c, true)] := by
  have hτ := involutive_across h.1 h.2.2.1
  have h2 : across d (Sum.inl (legMark o c, false)) = Sum.inl (pieceMark o c, true) := by
    rw [← h1, hτ]
  have e1 : placeEnd d (Sum.inl (legMark o c, false)) = x :=
    hx ▸ (placeEnd_of_across (i := false) h hc).1 h1
  have e2 : placeEnd d (Sum.inl (pieceMark o c, true)) = x.flip := hx ▸ rfl
  have e3 : placeEnd d (across d (Sum.inl (legMark o c, true))) = x :=
    e1 ▸ (placeEnd_of_across (i := false) h hc).2 rfl
  intro w l A M B hM h'
  obtain ⟨f, M, rfl, hM1⟩ := exists_flags hM
  obtain rfl := List.map_eq_nil_iff.1 hM1
  split_ifs with hs
  · have h3 := Draws.cup (A := A ++ [(Sum.inl (pieceMark o c, false), f)]) (B := B)
      (Sum.inl (legMark o c, false)) (mark_mem_ports h.2.1 hc o _).2 (by simpa using h')
    rw [h2] at h3
    have h4 := Draws.crossing (A := A) (B := (Sum.inl (pieceMark o c, true), false) :: B) c hc
      (o := o) (i := false) (j := false) (by simp [hs]) (by simpa using h3)
    have h5 := Draws.cap (A := A ++ [(across d (Sum.inl (legMark o c, true)), true)]) (B := B)
      (Sum.inl (pieceMark o c, true)) (Bool.true_or _) (by simpa using h4)
    simpa [rightCurl, hs, Layer.whisker, rowEnds, hx, e1, e2, e3] using h5
  · have h3 := Draws.cup (A := A) (B := (Sum.inl (pieceMark o c, false), f) :: B)
      (Sum.inl (pieceMark o c, true)) (mark_mem_ports h.2.1 hc o _).1 (by simpa using h')
    rw [h1] at h3
    have hs' : sgn d c = !o := by cases o <;> simpa using hs
    have h4 := Draws.crossing_not (A := A ++ [(Sum.inl (pieceMark o c, true), false)]) (B := B) hc
      (o := o) (i := false) (j := false) (by simp [hs']) (by simpa using h3)
    have h5 := Draws.cap (d := d) (A := A)
      (B := (across d (Sum.inl (legMark o c, true)), true) :: B) (Sum.inl (legMark o c, false))
      (Bool.or_true _) (by simpa [h1, h2] using h4)
    simpa [leftCurl, hs', Layer.whisker, rowEnds, hx, e1, e2, e3] using h5

/-- A vertex after a crossing with the leg `0`. -/
theorem isLocalWord_slide (h : IsDiagram d) (hv : v < d.vertices.length)
    (hc : c < d.chords.length) (hs : ((i == j) == o) = sgn d c)
    (h1 : across d (Sum.inl (legMark o c, !j)) = Sum.inr (End.leg v 0)) {z : TangleEnd Label}
    (hz : placeEnd d (Sum.inl (pieceMark o c, i)) = z) :
    IsLocalWord d [([], Piece.cross z (placeEnd d (Sum.inr (End.leg v 0))) o, []),
        ([], Piece.node (coupon d v), [z])] [.inl c, .inr v]
      [Sum.inl (pieceMark o c, i), Sum.inl (legMark o c, j)]
      [Sum.inl (pieceMark o c, !i), Sum.inr (End.leg v 1), Sum.inr (End.leg v 2)] := by
  intro w l A M B hM h'
  obtain ⟨f, M, rfl, hM1⟩ := exists_flags hM
  obtain ⟨g, M, rfl, hM2⟩ := exists_flags hM1
  obtain rfl := List.map_eq_nil_iff.1 hM2
  have h3 := h'.crossing c hc hs
  rw [h1] at h3
  have h4 := h3.vertex v hv
  have e1 := (placeEnd_of_across (i := i) (o := o) h hc).1 rfl
  have e2 := (placeEnd_of_across (i := j) (o := o) h hc).2 h1
  simpa [Layer.whisker, rowEnds, hz, e1, e2] using h4

/-- **A kink of a plane diagram is drawn as a curl.** -/
theorem exists_draws_curl (h : IsDiagram d) (hc : c < d.chords.length)
    (hadj : Adjacent (Mark.over c) (Mark.under c) d) :
    ∃ (x : TangleEnd Label) (w : List (SimpleTangle Label Vertex)) (l : List (ℕ ⊕ ℕ))
      (row : List (Port × Bool)), (Contains d (rightCurl x (sgn d c)) [.inl c] w l ∨
        Contains d (leftCurl x (sgn d c)) [.inl c] w l) ∧ (l : Multiset (ℕ ⊕ ℕ)) = nodes d ∧
        row.map Prod.fst = outer d ∧ Draws d w l row := by
  obtain ⟨o, ho⟩ : ∃ o, across d (Sum.inl (pieceMark o c, true)) =
      Sum.inl (legMark o c, false) := by
    obtain ⟨h1, h2, -⟩ := (joined_of_adjacent hadj).across h.1 h.2.2.1
    cases hT : decide (Before (Mark.over c) (Mark.under c) d) <;> rw [hT] at h1 h2
    exacts [⟨false, h2⟩, ⟨true, h1⟩]
  obtain ⟨s, hs, hP⟩ := isPlane_kink h hc ho
  obtain ⟨w, l, row, hK, h'⟩ := exists_draws_contains_of_length_le (T := {.inl c}) h hs hP
    (by
      have := fun i => mark_mem_ports h.2.1 hc o i
      simp [this]) rfl (isLocalWord_kink h hc ho rfl) (by simp)
  split_ifs at hK
  exacts [⟨_, w, l, row, .inl hK, h'⟩, ⟨_, w, l, row, .inr hK, h'⟩]

/-- **Two crossings of a plane diagram that cancel are drawn one above the other.** -/
theorem exists_draws_bigon (h : IsDiagram d) (ha : a < d.chords.length) (hb : b < d.chords.length)
    (hab : sgn d a ≠ sgn d b) (ho : Adjacent (Mark.over a) (Mark.over b) d)
    (hu : Adjacent (Mark.under a) (Mark.under b) d) :
    ∃ (x y : TangleEnd Label) (o : Bool) (w : List (SimpleTangle Label Vertex)) (l : List (ℕ ⊕ ℕ))
      (row : List (Port × Bool)), Contains d [([], Piece.cross x y o, []),
        ([], Piece.cross y x (!o), [])] [.inl a, .inl b] w l ∧ (l : Multiset (ℕ ⊕ ℕ)) = nodes d ∧
        row.map Prod.fst = outer d ∧ Draws d w l row := by
  obtain ⟨o, i, j, hs, h1, h2⟩ : ∃ o i j, ((i == j) == o) = sgn d a ∧
      across d (Sum.inl (pieceMark o a, !i)) = Sum.inl (pieceMark o b, i) ∧
      across d (Sum.inl (legMark o a, !j)) = Sum.inl (legMark o b, j) := by
    obtain ⟨h1, -⟩ := (joined_of_adjacent ho).across h.1 h.2.2.1
    obtain ⟨h2, -⟩ := (joined_of_adjacent hu).across h.1 h.2.2.1
    generalize decide (Before (Mark.over a) (Mark.over b) d) = T at h1
    generalize decide (Before (Mark.under a) (Mark.under b) d) = B at h2
    by_cases hs : ((!T) == !B) = sgn d a
    · exact ⟨true, !T, !B, by simpa using hs, by simpa [pieceMark] using h1,
        by simpa [legMark] using h2⟩
    · exact ⟨false, !B, !T, by revert hs; cases T <;> cases B <;> cases sgn d a <;> decide,
        by simpa [pieceMark] using h2, by simpa [legMark] using h1⟩
  have hsb : ((i == j) != o) = sgn d b := by
    revert hab
    rw [← hs]
    cases i <;> cases j <;> cases o <;> cases sgn d b <;> decide
  obtain ⟨s, hs', hP⟩ := isPlane_bigon h ha hb hs hsb h1 h2
  obtain ⟨w, l, row, hK, h'⟩ := exists_draws_contains_of_length_le (T := {.inl a, .inl b}) h
    (s := s) (by simpa using hs') hP (by
      have := fun i => mark_mem_ports h.2.1 ha o i
      have := fun i => mark_mem_ports h.2.1 hb o i
      simp [*]) rfl (isLocalWord_bigon h ha hb hs hsb h1 h2 rfl rfl) le_rfl
  exact ⟨_, _, o, w, l, row, hK, h'⟩

/-- **Three crossings of a plane diagram that form a triangle are drawn on three neighbouring
strands**, of which each passes over, or each passes under, those on its right. -/
theorem exists_draws_triangle (h : IsDiagram d) (ha : a < d.chords.length)
    (hb : b < d.chords.length) (hc : c < d.chords.length) (hac : a ≠ c)
    (hT : Adjacent (Mark.over a) (Mark.over b) d) (hM : Adjacent (Mark.under a) (Mark.over c) d)
    (hB : Adjacent (Mark.under b) (Mark.under c) d)
    (hs : (sgn d a = sgn d b) ↔
      (Before (Mark.under a) (Mark.over c) d ↔ Before (Mark.under b) (Mark.under c) d))
    (hs' : (sgn d b = sgn d c) ↔
      (Before (Mark.over a) (Mark.over b) d ↔ Before (Mark.under a) (Mark.over c) d)) :
    ∃ (x y z : TangleEnd Label) (o : Bool) (w : List (SimpleTangle Label Vertex)) (l : List (ℕ ⊕ ℕ))
      (row : List (Port × Bool)),
      (Contains d [([], Piece.cross x y o, [z]), ([y], Piece.cross x z o, []),
          ([], Piece.cross y z o, [x])]
          [.inl (if o then a else c), .inl b, .inl (if o then c else a)] w l ∨
        Contains d [([x], Piece.cross y z o, []), ([], Piece.cross x z o, [y]),
          ([z], Piece.cross x y o, [])]
          [.inl (if o then c else a), .inl b, .inl (if o then a else c)] w l) ∧
        (l : Multiset (ℕ ⊕ ℕ)) = nodes d ∧ row.map Prod.fst = outer d ∧ Draws d w l row := by
  have hτ := involutive_across h.1 h.2.2.1
  have hab : a ≠ b := fun e => h.1.ne_of_adjacent Sum.inl_ne_inr hT (congrArg Mark.over e)
  have hbc : b ≠ c := fun e => h.1.ne_of_adjacent Sum.inl_ne_inr hB (congrArg Mark.under e)
  have key : ∀ {a c : ℕ} {o i j k : Bool}, a < d.chords.length → c < d.chords.length → a ≠ c →
      a ≠ b → b ≠ c → ((i == j) == o) = sgn d a → ((i == k) == o) = sgn d b →
      ((j == k) == o) = sgn d c →
      across d (Sum.inl (pieceMark o a, !i)) = Sum.inl (pieceMark o b, i) →
      across d (Sum.inl (legMark o a, !j)) = Sum.inl (pieceMark o c, j) →
      across d (Sum.inl (legMark o b, !k)) = Sum.inl (legMark o c, k) →
      ∃ (x y z : TangleEnd Label) (w : List (SimpleTangle Label Vertex)) (l : List (ℕ ⊕ ℕ))
        (row : List (Port × Bool)),
        (Contains d [([], Piece.cross x y o, [z]), ([y], Piece.cross x z o, []),
            ([], Piece.cross y z o, [x])] [.inl a, .inl b, .inl c] w l ∨
          Contains d [([x], Piece.cross y z o, []), ([], Piece.cross x z o, [y]),
            ([z], Piece.cross x y o, [])] [.inl c, .inl b, .inl a] w l) ∧
          (l : Multiset (ℕ ⊕ ℕ)) = nodes d ∧ row.map Prod.fst = outer d ∧ Draws d w l row := by
    intro a c o i j k ha hc hac hab hbc hsa hsb hsc h1 h2 h3
    obtain ⟨s, hs', hP⟩ := isPlane_triangle h ha hb hc hab hac hbc hsa hsb hsc h1 h2 h3
    have hK := isLocalWord_triangle h ha hb hc hsa hsb hsc h1 h2 h3 rfl rfl rfl
    have hK' := isLocalWord_triangle' (i := !i) (j := !j) (k := !k) (o := o) h ha hb hc
      (by rw [← hsa]; cases i <;> cases j <;> rfl) (by rw [← hsb]; cases i <;> cases k <;> rfl)
      (by rw [← hsc]; cases j <;> cases k <;> rfl) (by rw [Bool.not_not, ← h1, hτ])
      (by rw [Bool.not_not, ← h2, hτ]) (by rw [Bool.not_not, ← h3, hτ]) rfl rfl rfl
    simp only [Bool.not_not] at hK'
    obtain ⟨w, l, row, hK | hK, h'⟩ := exists_draws_contains_or (T := {.inl a, .inl b, .inl c}) h
      (s := s) (by simpa using hs') hP (by
        have := fun i => mark_mem_ports h.2.1 ha o i
        have := fun i => mark_mem_ports h.2.1 hb o i
        have := fun i => mark_mem_ports h.2.1 hc o i
        simp [*]) rfl (Multiset.coe_eq_coe.2 (List.reverse_perm [Sum.inl a, .inl b, .inl c])) hK hK'
    exacts [⟨_, _, _, w, l, row, .inl hK, h'⟩, ⟨_, _, _, w, l, row, .inr hK, h'⟩]
  obtain ⟨h1, h1', -⟩ := (joined_of_adjacent hT).across h.1 h.2.2.1
  obtain ⟨h2, h2', -⟩ := (joined_of_adjacent hM).across h.1 h.2.2.1
  obtain ⟨h3, h3', -⟩ := (joined_of_adjacent hB).across h.1 h.2.2.1
  have hs : (sgn d a = sgn d b) ↔ (decide (Before (Mark.under a) (Mark.over c) d) =
      decide (Before (Mark.under b) (Mark.under c) d)) := by simpa using hs
  have hs' : (sgn d b = sgn d c) ↔ (decide (Before (Mark.over a) (Mark.over b) d) =
      decide (Before (Mark.under a) (Mark.over c) d)) := by simpa using hs'
  generalize decide (Before (Mark.over a) (Mark.over b) d) = T at *
  generalize decide (Before (Mark.under a) (Mark.over c) d) = M at *
  generalize decide (Before (Mark.under b) (Mark.under c) d) = B at *
  have hsgn : ∀ T M B p q r : Bool, (p = q ↔ M = B) → (q = r ↔ T = M) →
      (((!T) == !M) == true) = p ∧ (((!T) == !B) == true) = q ∧ (((!M) == !B) == true) = r ∨
      ((B == M) == false) = r ∧ ((B == T) == false) = q ∧ ((M == T) == false) = p := by decide
  rcases hsgn T M B _ _ _ hs hs' with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
  · obtain ⟨x, y, z, h'⟩ := key ha hc hac hab hbc e1 e2 e3 (by rwa [Bool.not_not])
      (by rwa [Bool.not_not]) (by rwa [Bool.not_not])
    exact ⟨x, y, z, true, h'⟩
  · obtain ⟨x, y, z, h'⟩ := key hc ha hac.symm hbc.symm hab.symm e1 e2 e3 h3' h2' h1'
    exact ⟨x, y, z, false, h'⟩

theorem mem_wordLinks_getLast {p q : Port} {x : Mark} {t : List Mark} (h : t.getLast? = some x) :
    (Sum.inl (x, true), q) ∈ wordLinks p t q := by
  induction t generalizing p with
  | nil => simp at h
  | cons y t ih =>
    obtain - | ⟨z, t⟩ := t
    · obtain rfl : y = x := by simpa using h
      exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
    · exact List.mem_cons_of_mem _ (ih (by simpa using h))

/-- The piece between the end of an edge and the mark next to it. -/
theorem exists_across_of_nextTo (h : IsDiagram d) {x : Mark} {ε : End} (hx : NextTo x ε d) :
    ∃ j, across d (Sum.inl (x, j)) = Sum.inr ε := by
  obtain ⟨s, hs, ⟨rfl, hx⟩ | ⟨rfl, hx⟩⟩ := hx
  · obtain ⟨t, ht⟩ := List.head?_eq_some_iff.1 hx
    refine ⟨false, (across_of_mem_links h.1 h.2.2.1 (l := (Sum.inr s.1, Sum.inl (x, false)))
      (List.mem_append_left _ (List.mem_flatMap.2 ⟨s, hs, ?_⟩))).2.1⟩
    rw [ht]
    exact List.mem_cons_self
  · exact ⟨true, (across_of_mem_links h.1 h.2.2.1 (l := (Sum.inl (x, true), Sum.inr s.2.2))
      (List.mem_append_left _ (List.mem_flatMap.2 ⟨s, hs, mem_wordLinks_getLast hx⟩))).1⟩

/-- **A vertex of a plane diagram with the next crossing on its leg `0` is drawn above it.** -/
theorem exists_draws_slide (h : IsDiagram d) (hv : v < d.vertices.length) (hc : c < d.chords.length)
    (hx : NextTo (legMark o c) (End.leg v 0) d) :
    ∃ (z : TangleEnd Label) (w : List (SimpleTangle Label Vertex)) (l : List (ℕ ⊕ ℕ))
      (row : List (Port × Bool)), Contains d (Layer.pass z o [] (coupon d v).bot ++
        [([], Piece.node (coupon d v), [z])]) [.inl c, .inr v] w l ∧
        (l : Multiset (ℕ ⊕ ℕ)) = nodes d ∧ row.map Prod.fst = outer d ∧ Draws d w l row := by
  obtain ⟨j, hj⟩ := exists_across_of_nextTo h hx
  have h1 : across d (Sum.inl (legMark o c, !!j)) = Sum.inr (End.leg v 0) := by rwa [Bool.not_not]
  obtain ⟨i, hs⟩ : ∃ i, ((i == !j) == o) = sgn d c := ⟨(o == !j) == sgn d c, by
    cases o <;> cases j <;> cases sgn d c <;> rfl⟩
  obtain ⟨s, hs', hP⟩ := isPlane_slide h hv hc hs h1
  obtain ⟨w, l, row, hK, h'⟩ := exists_draws_contains_of_length_le (T := {.inl c, .inr v}) h
    (W := [Sum.inl (pieceMark o c, i), Sum.inl (legMark o c, !j)])
    (s := s) (by simpa using hs') hP (by
      have := fun i => mark_mem_ports h.2.1 hc o i
      have := fun l => leg_mem_ports h.2.1 hv l
      simp [*]) rfl (isLocalWord_slide h hv hc hs h1 rfl) le_rfl
  exact ⟨_, w, l, row, by simpa [Layer.pass, Vertex.bot, coupon, placeEnd] using hK, h'⟩

end RefinedNotions.TrivalentIsotopy
