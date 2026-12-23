/-
Values on the two rows of the local pictures of the Reidemeister moves.
-/
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.FitsWord

/-!
# The local pictures of the Reidemeister moves

For each of the local pictures of the Reidemeister moves we say which values on the rows below and
above it fit: a triangle, from both sides, two crossings that cancel, the two curls of a strand, and
a vertex with a strand that passes above or below it.
-/

namespace RefinedNotions.TrivalentIsotopy

open WFoamB WFoamB.Diagram WFoamB.SKTG Published3 Diagram.Layered

variable {α : Type*} {ι : α → α} {F : Mark → Bool → α} {E : End → α} {n : ℕ} {u v : List α}
  {x y z : TangleEnd Label} {o : Bool}

/-- A triangle with the crossing of the first two strands below. -/
theorem fitsWord_triangle :
    FitsWord ι F E n [([], Piece.cross x y o, [z]), ([y], Piece.cross x z o, []),
      ([], Piece.cross y z o, [x])] u v ↔
    u = [F (pieceMark o n) (!x.2), F (legMark o n) (!y.2), F (legMark o (n + 1)) (!z.2)] ∧
      v = [ι (F (legMark o (n + 2)) z.2), ι (F (pieceMark o (n + 2)) y.2),
        ι (F (pieceMark o (n + 1)) x.2)] ∧
      F (pieceMark o (n + 1)) (!x.2) = ι (F (pieceMark o n) x.2) ∧
      F (pieceMark o (n + 2)) (!y.2) = ι (F (legMark o n) y.2) ∧
      F (legMark o (n + 2)) (!z.2) = ι (F (legMark o (n + 1)) z.2) := by
  simp only [fitsWord_cons, fitsWord_nil, Piece.cross, fitsLayer_cross, crossed,
    List.filterMap_cons, List.filterMap_nil, List.length_nil, List.length_singleton,
    List.length_eq_zero_iff, List.length_eq_one_iff]
  constructor
  · rintro ⟨m, ⟨_, _, rfl, ⟨r, rfl⟩, rfl, rfl⟩, m', ⟨_, _, ⟨r', rfl⟩, rfl, h1, rfl⟩, _,
      ⟨_, _, rfl, ⟨r'', rfl⟩, h2, rfl⟩, rfl⟩
    simp at h1 h2
    obtain ⟨rfl, h1, rfl⟩ := h1
    obtain ⟨h2, h3, rfl⟩ := h2
    simp [h1, h2, h3]
  · rintro ⟨rfl, rfl, h1, h2, h3⟩
    exact ⟨_, ⟨[], _, rfl, ⟨_, rfl⟩, rfl, rfl⟩, _,
      ⟨[ι (F (legMark o n) y.2)], [], ⟨_, rfl⟩, rfl, by simp [h1], rfl⟩, _,
      ⟨[], _, rfl, ⟨_, rfl⟩, by simp [h2, h3], rfl⟩, rfl⟩

/-- A triangle with the crossing of the last two strands below. -/
theorem fitsWord_triangle' :
    FitsWord ι F E n [([x], Piece.cross y z o, []), ([], Piece.cross x z o, [y]),
      ([z], Piece.cross x y o, [])] u v ↔
    u = [F (pieceMark o (n + 1)) (!x.2), F (pieceMark o n) (!y.2), F (legMark o n) (!z.2)] ∧
      v = [ι (F (legMark o (n + 1)) z.2), ι (F (legMark o (n + 2)) y.2),
        ι (F (pieceMark o (n + 2)) x.2)] ∧
      F (pieceMark o (n + 2)) (!x.2) = ι (F (pieceMark o (n + 1)) x.2) ∧
      F (legMark o (n + 2)) (!y.2) = ι (F (pieceMark o n) y.2) ∧
      F (legMark o (n + 1)) (!z.2) = ι (F (legMark o n) z.2) := by
  simp only [fitsWord_cons, fitsWord_nil, Piece.cross, fitsLayer_cross, crossed,
    List.filterMap_cons, List.filterMap_nil, List.length_nil, List.length_singleton,
    List.length_eq_zero_iff, List.length_eq_one_iff]
  constructor
  · rintro ⟨m, ⟨_, _, ⟨r, rfl⟩, rfl, rfl, rfl⟩, m', ⟨_, _, rfl, ⟨r', rfl⟩, h1, rfl⟩, _,
      ⟨_, _, ⟨r'', rfl⟩, rfl, h2, rfl⟩, rfl⟩
    simp at h1 h2
    obtain ⟨rfl, h1, rfl⟩ := h1
    obtain ⟨rfl, h2, h3⟩ := h2
    simp [h1, h2, h3]
  · rintro ⟨rfl, rfl, h1, h2, h3⟩
    exact ⟨_, ⟨_, [], ⟨_, rfl⟩, rfl, rfl, rfl⟩, _,
      ⟨[], [ι (F (pieceMark o n) y.2)], rfl, ⟨_, rfl⟩, by simp [h3], rfl⟩, _,
      ⟨_, [], ⟨_, rfl⟩, rfl, by simp [h1, h2], rfl⟩, rfl⟩

/-- A curl on the right of a strand. -/
theorem fitsWord_curl (hι : Function.Involutive ι) :
    FitsWord ι F E n [([x], Piece.cup x, []), ([], Piece.cross x x o, [x.flip]),
      ([x], Piece.cap x.flip, [])] u v ↔
    u = [F (pieceMark o n) (!x.2)] ∧ v = [ι (F (legMark o n) x.2)] ∧
      F (legMark o n) (!x.2) = ι (F (pieceMark o n) x.2) := by
  simp only [fitsWord_cons, fitsWord_nil, Piece.cross, Piece.cup, Piece.cap, fitsLayer_cross,
    fitsLayer_cup, fitsLayer_cap, crossed, List.filterMap_cons, List.filterMap_nil, List.length_nil,
    List.length_singleton, List.length_eq_zero_iff, List.length_eq_one_iff]
  constructor
  · rintro ⟨m, ⟨_, _, e, ⟨r, rfl⟩, rfl, rfl, rfl⟩, m', ⟨_, _, rfl, ⟨r', rfl⟩, h1, rfl⟩, _,
      ⟨_, _, e', ⟨r'', rfl⟩, rfl, h2, rfl⟩, rfl⟩
    simp at h1 h2
    obtain ⟨rfl, h1, rfl⟩ := h1
    obtain ⟨rfl, rfl, h2⟩ := h2
    have h3 := hι.injective h2
    simp [← h1, h3]
  · rintro ⟨rfl, rfl, h1⟩
    exact ⟨_, ⟨_, [], F (legMark o n) (!x.2), ⟨_, rfl⟩, rfl, rfl, rfl⟩, _,
      ⟨[], _, rfl, ⟨_, rfl⟩, rfl, rfl⟩, _,
      ⟨[ι (F (legMark o n) x.2)], [], ι (F (pieceMark o n) x.2), ⟨_, rfl⟩, rfl, by simp [h1], rfl⟩,
        rfl⟩

/-- A curl on the left of a strand. -/
theorem fitsWord_curl' (hι : Function.Involutive ι) :
    FitsWord ι F E n [([], Piece.cup x.flip, [x]), ([x.flip], Piece.cross x x o, []),
      ([], Piece.cap x, [x])] u v ↔
    u = [F (legMark o n) (!x.2)] ∧ v = [ι (F (pieceMark o n) x.2)] ∧
      F (pieceMark o n) (!x.2) = ι (F (legMark o n) x.2) := by
  simp only [fitsWord_cons, fitsWord_nil, Piece.cross, Piece.cup, Piece.cap, fitsLayer_cross,
    fitsLayer_cup, fitsLayer_cap, crossed, List.filterMap_cons, List.filterMap_nil, List.length_nil,
    List.length_singleton, List.length_eq_zero_iff, List.length_eq_one_iff]
  constructor
  · rintro ⟨m, ⟨_, _, e, rfl, ⟨r, rfl⟩, rfl, rfl⟩, m', ⟨_, _, ⟨r', rfl⟩, rfl, h1, rfl⟩, _,
      ⟨_, _, e', rfl, ⟨r'', rfl⟩, h2, rfl⟩, rfl⟩
    simp at h1 h2
    obtain ⟨rfl, h1, rfl⟩ := h1
    obtain ⟨rfl, h2, rfl⟩ := h2
    have h3 := hι.injective h2
    simp [← h1, h3]
  · rintro ⟨rfl, rfl, h1⟩
    exact ⟨_, ⟨[], _, F (legMark o n) x.2, rfl, ⟨_, rfl⟩, rfl, rfl⟩, _,
      ⟨[F (legMark o n) x.2], [], ⟨_, rfl⟩, rfl, by simp [h1], rfl⟩, _,
      ⟨[], _, F (legMark o n) x.2, rfl, ⟨_, rfl⟩, rfl, rfl⟩, rfl⟩

/-- Two crossings that cancel. -/
theorem fitsWord_bigon :
    FitsWord ι F E n [([], Piece.cross x y o, []), ([], Piece.cross y x (!o), [])] u v ↔
    u = [F (pieceMark o n) (!x.2), F (legMark o n) (!y.2)] ∧
      v = [ι (F (pieceMark o (n + 1)) x.2), ι (F (legMark o (n + 1)) y.2)] ∧
      F (pieceMark o (n + 1)) (!x.2) = ι (F (pieceMark o n) x.2) ∧
      F (legMark o (n + 1)) (!y.2) = ι (F (legMark o n) y.2) := by
  simp only [fitsWord_cons, fitsWord_nil, Piece.cross, fitsLayer_cross, crossed,
    List.filterMap_cons, List.filterMap_nil, List.length_nil, List.length_eq_zero_iff, legMark_eq,
    Bool.not_not]
  constructor
  · rintro ⟨m, ⟨_, _, rfl, rfl, rfl, rfl⟩, m', ⟨_, _, rfl, rfl, h1, rfl⟩, rfl⟩
    simp at h1
    simp [h1]
  · rintro ⟨rfl, rfl, h1, h2⟩
    exact ⟨_, ⟨[], [], rfl, rfl, rfl, rfl⟩, _, ⟨[], [], rfl, rfl, by simp [h1, h2], rfl⟩, rfl⟩

/-- A strand that crosses the two upper edges of a vertex. -/
theorem fitsWord_slide {k : Vertex} :
    FitsWord ι F E n (([z], Piece.node k, []) :: Layer.pass z o [] k.top) u v ↔
    u = [F (pieceMark o n) (!z.2), E (End.leg k.number 0)] ∧
      v = [ι (F (legMark o n) (k.away 2)), ι (F (legMark o (n + 1)) (k.away 1)),
        ι (F (pieceMark o (n + 1)) z.2)] ∧
      F (legMark o n) (!k.away 2) = ι (E (End.leg k.number 2)) ∧
      F (legMark o (n + 1)) (!k.away 1) = ι (E (End.leg k.number 1)) ∧
      F (pieceMark o (n + 1)) (!z.2) = ι (F (pieceMark o n) z.2) := by
  simp only [Vertex.top, Layer.pass, fitsWord_cons, fitsWord_nil, Piece.node, Piece.cross,
    fitsLayer_cross, fitsLayer_node, crossed, List.filterMap_cons, List.filterMap_nil,
    List.length_nil, List.length_singleton, List.nil_append, List.length_eq_zero_iff,
    List.length_eq_one_iff]
  constructor
  · rintro ⟨m, ⟨_, _, ⟨r, rfl⟩, rfl, rfl, rfl⟩, m', ⟨_, _, rfl, ⟨r', rfl⟩, h1, rfl⟩, _,
      ⟨_, _, ⟨r'', rfl⟩, rfl, h2, rfl⟩, rfl⟩
    simp at h1 h2
    simp [h1, h2]
  · rintro ⟨rfl, rfl, h1, h2, h3⟩
    exact ⟨_, ⟨[F (pieceMark o n) (!z.2)], [], ⟨_, rfl⟩, rfl, rfl, rfl⟩, _,
      ⟨[], [ι (E (End.leg k.number 1))], rfl, ⟨_, rfl⟩, by simp [h1], rfl⟩, _,
      ⟨[ι (F (legMark o n) (k.away 2))], [], ⟨_, rfl⟩, rfl, by simp [h2, h3], rfl⟩, rfl⟩

/-- A strand that crosses the lower edge of a vertex. -/
theorem fitsWord_slide' {k : Vertex} :
    FitsWord ι F E n (Layer.pass z o [] k.bot ++ [([], Piece.node k, [z])]) u v ↔
    u = [F (pieceMark o n) (!z.2), F (legMark o n) (k.away 0)] ∧
      v = [ι (E (End.leg k.number 2)), ι (E (End.leg k.number 1)), ι (F (pieceMark o n) z.2)] ∧
      E (End.leg k.number 0) = ι (F (legMark o n) (!k.away 0)) := by
  simp only [Vertex.bot, Layer.pass, List.cons_append, List.nil_append, fitsWord_cons, fitsWord_nil,
    Piece.node, Piece.cross, fitsLayer_cross, fitsLayer_node, crossed, List.filterMap_cons,
    List.filterMap_nil, List.length_nil, List.length_singleton, List.length_eq_zero_iff,
    List.length_eq_one_iff]
  constructor
  · rintro ⟨m, ⟨_, _, rfl, rfl, rfl, rfl⟩, m', ⟨_, _, rfl, ⟨r', rfl⟩, h1, rfl⟩, rfl⟩
    simp at h1
    simp [h1]
  · rintro ⟨rfl, rfl, h1⟩
    exact ⟨_, ⟨[], [], rfl, rfl, by simp, rfl⟩, _, ⟨[], _, rfl, ⟨_, rfl⟩, by simp [h1], rfl⟩, rfl⟩

end RefinedNotions.TrivalentIsotopy
