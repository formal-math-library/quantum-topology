/-
The values on the two rows of a picture of a trivalent tangle do not change under planar isotopies.
-/
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.FitsWord
import Canon.Published3.Tangle.CouponIsotopy

/-!
# Values and planar isotopies

The values on the lowest and on the highest row of a word of simple tangles fit or do not fit
whatever planar isotopy changes the word: two pieces side by side may be met in either order, a
strand that turns up and down again may be straightened, a crossing may be pushed through a turning
point, and a vertex may be turned by half a turn in either direction.

## Main results

The names are in the namespace `RefinedNotions.TrivalentIsotopy`.

* `fitsWord_interchange`: two elementary tangles side by side.
* `fitsWord_zigzag`, `fitsWord_zigzag'`: a strand that turns up and down again.
* `fitsWord_slide_cap`, `fitsWord_slide_cup`: a crossing at a turning point.
* `fitsWord_turned`: a vertex that is turned by half a turn.
-/

namespace RefinedNotions.TrivalentIsotopy

open WFoamB WFoamB.Diagram WFoamB.SKTG Published3 Diagram.Layered Function

variable {α : Type*} {ι : α → α} {F F' : Mark → Bool → α} {E : End → α} {u v : List α} {c : ℕ}

/-- The numbers of the strands below and above an elementary tangle. -/
theorem Fits.length_eq {g : ElementaryTangle Label Vertex} (h : Fits ι F E c g u v) :
    u.length = (Piece.dom TangleEnd.flip Vertex.bot g).length ∧
      v.length = (Piece.cod TangleEnd.flip Vertex.top g).length := by
  obtain k | a | a | ⟨a, b, o⟩ := g
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  · obtain ⟨e, rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  · obtain ⟨e, rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩

/-- Values beside an elementary tangle at the left end of a row. -/
theorem fitsLayer_left {g : ElementaryTangle Label Vertex} {q : List (TangleEnd Label)} :
    FitsLayer ι F E c ([], g, q) u v ↔
      ∃ y a b, y.length = q.length ∧ Fits ι F E c g a b ∧ u = a ++ y ∧ v = b ++ y := by
  constructor
  · rintro ⟨x, y, a, b, hx, hy, h, rfl, rfl⟩
    obtain rfl := List.length_eq_zero_iff.1 hx
    exact ⟨y, a, b, hy, h, rfl, rfl⟩
  · rintro ⟨y, a, b, hy, h, rfl, rfl⟩
    exact ⟨[], y, a, b, rfl, hy, h, rfl, rfl⟩

/-- Values beside an elementary tangle at the right end of a row. -/
theorem fitsLayer_right {g : ElementaryTangle Label Vertex} {p : List (TangleEnd Label)} :
    FitsLayer ι F E c (p, g, []) u v ↔
      ∃ x a b, x.length = p.length ∧ Fits ι F E c g a b ∧ u = x ++ a ∧ v = x ++ b := by
  constructor
  · rintro ⟨x, y, a, b, hx, hy, h, rfl, rfl⟩
    obtain rfl := List.length_eq_zero_iff.1 hy
    exact ⟨x, a, b, hx, h, List.append_nil _, List.append_nil _⟩
  · rintro ⟨x, a, b, hx, h, rfl, rfl⟩
    exact ⟨x, [], a, b, hx, rfl, h, (List.append_nil _).symm, (List.append_nil _).symm⟩

/-- Two elementary tangles side by side. -/
theorem fitsWord_beside {g h : ElementaryTangle Label Vertex} {m : List (TangleEnd Label)} :
    FitsWord ι F E c [([], g, m ++ Piece.dom TangleEnd.flip Vertex.bot h),
        (Piece.cod TangleEnd.flip Vertex.top g ++ m, h, [])] u v ↔
      ∃ a b x a' b', x.length = m.length ∧ Fits ι F E c g a b ∧
        Fits ι F E (c + (crossed [([], g, [])]).length) h a' b' ∧ u = a ++ x ++ a' ∧
          v = b ++ x ++ b' := by
  rw [fitsWord_cons]
  simp only [fitsWord_cons, fitsWord_nil, exists_eq_right, fitsLayer_left, fitsLayer_right]
  constructor
  · rintro ⟨_, ⟨y, a, b, hy, h1, rfl, rfl⟩, x, a', b', hx, h2, e, rfl⟩
    have hb := h1.length_eq.2
    obtain ⟨z, rfl⟩ : ∃ z, x = b ++ z := ⟨x.drop b.length, by
      have := congrArg (List.take b.length) e
      rw [List.take_left, List.take_append_of_le_length (by rw [hx, hb]; simp)] at this
      conv_lhs => rw [← List.take_append_drop b.length x, ← this]⟩
    rw [List.append_assoc, List.append_right_inj] at e
    subst e
    exact ⟨a, b, z, a', b', by simpa [hb] using hx, h1, h2, by simp, by simp⟩
  · rintro ⟨a, b, x, a', b', hx, h1, h2, rfl, rfl⟩
    exact ⟨_, ⟨x ++ a', a, b, by simp [hx, h2.length_eq.1], h1, by simp, rfl⟩, b ++ x, a', b',
      by simp [hx, h1.length_eq.2], h2, by simp, rfl⟩

/-- Two elementary tangles side by side, met in the other order. -/
theorem fitsWord_beside' {g h : ElementaryTangle Label Vertex} {m : List (TangleEnd Label)} :
    FitsWord ι F E c [(Piece.dom TangleEnd.flip Vertex.bot g ++ m, h, []),
        ([], g, m ++ Piece.cod TangleEnd.flip Vertex.top h)] u v ↔
      ∃ a b x a' b', x.length = m.length ∧
        Fits ι F E (c + (crossed [([], h, [])]).length) g a b ∧ Fits ι F E c h a' b' ∧
          u = a ++ x ++ a' ∧ v = b ++ x ++ b' := by
  rw [fitsWord_cons]
  simp only [fitsWord_cons, fitsWord_nil, exists_eq_right, fitsLayer_left, fitsLayer_right]
  constructor
  · rintro ⟨_, ⟨x, a', b', hx, h2, rfl, rfl⟩, y, a, b, hy, h1, e, rfl⟩
    have ha := h1.length_eq.1
    obtain ⟨z, rfl⟩ : ∃ z, x = a ++ z := ⟨x.drop a.length, by
      have := congrArg (List.take a.length) e
      rw [List.take_left, List.take_append_of_le_length (by rw [hx, ha]; simp)] at this
      conv_lhs => rw [← List.take_append_drop a.length x, this]⟩
    rw [List.append_assoc, List.append_right_inj] at e
    subst e
    exact ⟨a, b, z, a', b', by simpa [ha] using hx, h1, h2, by simp, by simp⟩
  · rintro ⟨a, b, x, a', b', hx, h1, h2, rfl, rfl⟩
    exact ⟨_, ⟨a ++ x, a', b', by simp [hx, h1.length_eq.1], h2, by simp, rfl⟩, x ++ b', a, b,
      by simp [hx, h2.length_eq.2], h1, by simp, by simp⟩

/-- **Two elementary tangles side by side may be met in either order**; their crossings exchange
their numbers. -/
theorem fitsWord_interchange {g h : ElementaryTangle Label Vertex} {m : List (TangleEnd Label)}
    (hg : (crossed [([], g, [])]).length = 1 → ∀ o,
      F' (pieceMark o (c + (crossed [([], h, [])]).length)) = F (pieceMark o c))
    (hh : (crossed [([], h, [])]).length = 1 → ∀ o,
      F' (pieceMark o c) = F (pieceMark o (c + (crossed [([], g, [])]).length))) :
    FitsWord ι F E c [([], g, m ++ Piece.dom TangleEnd.flip Vertex.bot h),
        (Piece.cod TangleEnd.flip Vertex.top g ++ m, h, [])] u v ↔
      FitsWord ι F' E c [(Piece.dom TangleEnd.flip Vertex.bot g ++ m, h, []),
        ([], g, m ++ Piece.cod TangleEnd.flip Vertex.top h)] u v := by
  rw [fitsWord_beside, fitsWord_beside']
  simp only [fits_congr hg fun _ _ _ => rfl, fits_congr hh fun _ _ _ => rfl]

/-- **A strand that turns up and down again** keeps its value. -/
theorem fitsWord_zigzag (hι : Involutive ι) {x : TangleEnd Label} :
    FitsWord ι F E c [([], .cup x, [x]), ([x], .cap x, [])] u v ↔ ∃ a, u = [a] ∧ v = [a] := by
  rw [fitsWord_cons]
  simp only [fitsWord_cons, fitsWord_nil, exists_eq_right]
  constructor
  · rintro ⟨_, h, h'⟩
    obtain ⟨x, y, e, hx, hy, rfl, rfl⟩ := fitsLayer_cup.1 h
    obtain ⟨x', y', e', hx', hy', h, rfl⟩ := fitsLayer_cap.1 h'
    obtain rfl := List.length_eq_zero_iff.1 hx
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hy
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 hx'
    obtain rfl := List.length_eq_zero_iff.1 hy'
    simp only [List.nil_append, List.cons_append, List.cons.injEq, and_true] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨_, rfl, by simp [hι e]⟩
  · rintro ⟨a, rfl, rfl⟩
    exact ⟨[a, ι a, a], fitsLayer_cup.2 ⟨[], [a], a, rfl, rfl, rfl, rfl⟩,
      fitsLayer_cap.2 ⟨[a], [], ι a, rfl, rfl, by simp [hι a], rfl⟩⟩

/-- The same for a strand that turns in the other direction. -/
theorem fitsWord_zigzag' (hι : Involutive ι) {x : TangleEnd Label} :
    FitsWord ι F E c [([x.flip], .cup x, []), ([], .cap x, [x.flip])] u v ↔
      ∃ a, u = [a] ∧ v = [a] := by
  rw [fitsWord_cons]
  simp only [fitsWord_cons, fitsWord_nil, exists_eq_right]
  constructor
  · rintro ⟨_, h, h'⟩
    obtain ⟨x, y, e, hx, hy, rfl, rfl⟩ := fitsLayer_cup.1 h
    obtain ⟨x', y', e', hx', hy', h, rfl⟩ := fitsLayer_cap.1 h'
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hx
    obtain rfl := List.length_eq_zero_iff.1 hy
    obtain rfl := List.length_eq_zero_iff.1 hx'
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 hy'
    simp only [List.nil_append, List.cons_append, List.cons.injEq, and_true] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨_, rfl, by simp [hι a]⟩
  · rintro ⟨a, rfl, rfl⟩
    exact ⟨[a, ι a, a], fitsLayer_cup.2 ⟨[a], [], ι a, rfl, rfl, rfl, by simp [hι a]⟩,
      fitsLayer_cap.2 ⟨[], [a], a, rfl, rfl, rfl, rfl⟩⟩

/-! ### A crossing that is pushed through a turning point -/

theorem fitsWord_cross_cap (hι : Involutive ι) {z x : TangleEnd Label} {o : Bool} :
    FitsWord ι F E c [([x.flip], .cross z x o, []), ([], .cap x, [z])] u v ↔
      u = [F (legMark o c) x.2, F (pieceMark o c) (!z.2), F (legMark o c) (!x.2)] ∧
        v = [ι (F (pieceMark o c) z.2)] := by
  simp only [fitsWord_cons, fitsWord_nil, exists_eq_right]
  constructor
  · rintro ⟨_, h, h'⟩
    obtain ⟨p, q, hp, hq, rfl, rfl⟩ := fitsLayer_cross.1 h
    obtain ⟨p', q', e, hp', hq', h, rfl⟩ := fitsLayer_cap.1 h'
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hp
    obtain rfl := List.length_eq_zero_iff.1 hq
    obtain rfl := List.length_eq_zero_iff.1 hp'
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h, rfl⟩ := h
    exact ⟨by simp [hι.injective h], rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, fitsLayer_cross.2 ⟨[F (legMark o c) x.2], [], rfl, rfl, rfl, rfl⟩,
      fitsLayer_cap.2 ⟨[], [ι (F (pieceMark o c) z.2)], _, rfl, rfl, rfl, rfl⟩⟩

theorem fitsWord_cross_cap' (hι : Involutive ι) {z x : TangleEnd Label} {o : Bool} :
    FitsWord ι F E c [([], .cross x.flip z (!o), [x]), ([z], .cap x, [])] u v ↔
      u = [F (legMark o c) x.2, F (pieceMark o c) (!z.2), F (legMark o c) (!x.2)] ∧
        v = [ι (F (pieceMark o c) z.2)] := by
  simp only [fitsWord_cons, fitsWord_nil, exists_eq_right]
  constructor
  · rintro ⟨_, h, h'⟩
    obtain ⟨p, q, hp, hq, rfl, rfl⟩ := fitsLayer_cross.1 h
    obtain ⟨p', q', e, hp', hq', h, rfl⟩ := fitsLayer_cap.1 h'
    obtain rfl := List.length_eq_zero_iff.1 hp
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 hq
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hp'
    obtain rfl := List.length_eq_zero_iff.1 hq'
    simp only [List.nil_append, List.cons_append, List.cons.injEq, and_true] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨by simp [legMark_eq, TangleEnd.flip, hι _], by simp [legMark_eq]⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, fitsLayer_cross.2 ⟨[], [F (legMark o c) (!x.2)], rfl, rfl,
      by simp [legMark_eq, TangleEnd.flip], rfl⟩, fitsLayer_cap.2 ⟨[ι (F (pieceMark o c) z.2)], [],
        ι (F (legMark o c) (!x.2)), rfl, rfl, by simp [legMark_eq, TangleEnd.flip, hι _], rfl⟩⟩

theorem fitsWord_cup_cross {z x : TangleEnd Label} {o : Bool} :
    FitsWord ι F E c [([z], .cup x, []), ([], .cross z x o, [x.flip])] u v ↔
      u = [F (pieceMark o c) (!z.2)] ∧
        v = [ι (F (legMark o c) x.2), ι (F (pieceMark o c) z.2), ι (F (legMark o c) (!x.2))] := by
  simp only [fitsWord_cons, fitsWord_nil, exists_eq_right]
  constructor
  · rintro ⟨_, h, h'⟩
    obtain ⟨p, q, e, hp, hq, rfl, rfl⟩ := fitsLayer_cup.1 h
    obtain ⟨p', q', hp', hq', h, rfl⟩ := fitsLayer_cross.1 h'
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hp
    obtain rfl := List.length_eq_zero_iff.1 hq
    obtain rfl := List.length_eq_zero_iff.1 hp'
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, fitsLayer_cup.2 ⟨[F (pieceMark o c) (!z.2)], [], F (legMark o c) (!x.2), rfl, rfl,
      rfl, rfl⟩, fitsLayer_cross.2 ⟨[], [ι (F (legMark o c) (!x.2))], rfl, rfl, rfl, rfl⟩⟩

theorem fitsWord_cup_cross' (hι : Involutive ι) {z x : TangleEnd Label} {o : Bool} :
    FitsWord ι F E c [([], .cup x, [z]), ([x], .cross x.flip z (!o), [])] u v ↔
      u = [F (pieceMark o c) (!z.2)] ∧
        v = [ι (F (legMark o c) x.2), ι (F (pieceMark o c) z.2), ι (F (legMark o c) (!x.2))] := by
  simp only [fitsWord_cons, fitsWord_nil, exists_eq_right]
  change (∃ m, FitsLayer ι F E c _ u m ∧ FitsLayer ι F E c _ m v) ↔ _
  constructor
  · rintro ⟨_, h, h'⟩
    obtain ⟨p, q, e, hp, hq, rfl, rfl⟩ := fitsLayer_cup.1 h
    obtain ⟨p', q', hp', hq', h, rfl⟩ := fitsLayer_cross.1 h'
    obtain rfl := List.length_eq_zero_iff.1 hp
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 hq
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hp'
    obtain rfl := List.length_eq_zero_iff.1 hq'
    simp only [List.nil_append, List.cons_append, List.cons.injEq, and_true] at h
    obtain ⟨rfl, h1, rfl⟩ := h
    rw [TangleEnd.flip, Bool.not_not] at h1
    exact ⟨by simp [legMark_eq], by simp [legMark_eq, TangleEnd.flip, ← h1, hι e]⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, fitsLayer_cup.2 ⟨[], [F (pieceMark o c) (!z.2)], ι (F (legMark o c) x.2), rfl, rfl,
      rfl, rfl⟩, fitsLayer_cross.2 ⟨[ι (F (legMark o c) x.2)], [], rfl, rfl,
        by simp [legMark_eq, TangleEnd.flip, hι _], by simp [legMark_eq, TangleEnd.flip]⟩⟩

/-- **A crossing may be pushed through a maximum.** -/
theorem fitsWord_slide_cap (hι : Involutive ι) {z x : TangleEnd Label} {o : Bool} :
    FitsWord ι F E c [([x.flip], .cross z x o, []), ([], .cap x, [z])] u v ↔
      FitsWord ι F E c [([], .cross x.flip z (!o), [x]), ([z], .cap x, [])] u v :=
  (fitsWord_cross_cap hι).trans (fitsWord_cross_cap' hι).symm

/-- **A crossing may be pushed through a minimum.** -/
theorem fitsWord_slide_cup (hι : Involutive ι) {z x : TangleEnd Label} {o : Bool} :
    FitsWord ι F E c [([z], .cup x, []), ([], .cross z x o, [x.flip])] u v ↔
      FitsWord ι F E c [([], .cup x, [z]), ([x], .cross x.flip z (!o), [])] u v :=
  fitsWord_cup_cross.trans (fitsWord_cup_cross' hι).symm

/-! ### A vertex that is turned by half a turn -/

theorem fitsWord_turnedLeft (hι : Involutive ι) {k : Vertex} :
    FitsWord ι F E c (couponTurnedLeft Vertex.bot Vertex.top k) u v ↔
      u = [E (End.leg k.number 1), E (End.leg k.number 2)] ∧ v = [ι (E (End.leg k.number 0))] := by
  have e : couponTurnedLeft Vertex.bot Vertex.top k =
      [([(.edge, !k.away 1), (.edge, !k.away 2)], .cup (.edge, !k.away 0), []),
        ([(.edge, !k.away 1), (.edge, !k.away 2)], .node k, [(.edge, !!k.away 0)]),
        ([(.edge, !k.away 1)], .cap (.edge, k.away 2), [(.edge, k.away 1), (.edge, !!k.away 0)]),
        ([], .cap (.edge, k.away 1), [(.edge, !!k.away 0)])] := rfl
  rw [e]
  simp only [fitsWord_cons, fitsWord_nil, exists_eq_right]
  constructor
  · rintro ⟨_, h1, _, h2, _, h3, h4⟩
    obtain ⟨p, q, a, hp, hq, rfl, rfl⟩ := fitsLayer_cup.1 h1
    obtain ⟨p', q', hp', hq', e₁, rfl⟩ := fitsLayer_node.1 h2
    obtain ⟨p'', q'', b, hp'', hq'', e₂, rfl⟩ := fitsLayer_cap.1 h3
    obtain ⟨p''', q''', d, hp''', hq''', e₃, rfl⟩ := fitsLayer_cap.1 h4
    obtain ⟨p₀, p₁, rfl⟩ := List.length_eq_two.1 hp
    obtain rfl := List.length_eq_zero_iff.1 hq
    obtain ⟨p₂, p₃, rfl⟩ := List.length_eq_two.1 hp'
    obtain ⟨p₄, rfl⟩ := List.length_eq_one_iff.1 hq'
    obtain ⟨p₅, rfl⟩ := List.length_eq_one_iff.1 hp''
    obtain ⟨p₆, p₇, rfl⟩ := List.length_eq_two.1 hq''
    obtain rfl := List.length_eq_zero_iff.1 hp'''
    obtain ⟨p₈, rfl⟩ := List.length_eq_one_iff.1 hq'''
    simp only [List.nil_append, List.cons_append, List.cons.injEq, and_true] at e₁ e₂ e₃
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e₁
    obtain ⟨rfl, rfl, e₄, rfl, rfl⟩ := e₂
    obtain ⟨rfl, e₅, rfl⟩ := e₃
    simp [hι.injective e₄, hι.injective e₅]
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, fitsLayer_cup.2 ⟨[_, _], [], E (End.leg k.number 0), rfl, rfl, rfl, rfl⟩,
      _, fitsLayer_node.2 ⟨[_, _], [_], rfl, rfl, rfl, rfl⟩,
      _, fitsLayer_cap.2 ⟨[_], [_, _], E (End.leg k.number 2), rfl, rfl, rfl, rfl⟩,
      fitsLayer_cap.2 ⟨[], [_], E (End.leg k.number 1), rfl, rfl, rfl, rfl⟩⟩

theorem fitsWord_turnedRight (hι : Involutive ι) {k : Vertex} :
    FitsWord ι F E c (couponTurnedRight Vertex.bot Vertex.top k) u v ↔
      u = [E (End.leg k.number 1), E (End.leg k.number 2)] ∧ v = [ι (E (End.leg k.number 0))] := by
  have e : couponTurnedRight Vertex.bot Vertex.top k =
      [([], .cup (.edge, !!k.away 0), [(.edge, !k.away 1), (.edge, !k.away 2)]),
        ([(.edge, !!k.away 0)], .node k, [(.edge, !k.away 1), (.edge, !k.away 2)]),
        ([(.edge, !!k.away 0), (.edge, !!k.away 2)], .cap (.edge, !k.away 1), [(.edge, !k.away 2)]),
        ([(.edge, !!k.away 0)], .cap (.edge, !k.away 2), [])] := rfl
  rw [e]
  simp only [fitsWord_cons, fitsWord_nil, exists_eq_right]
  constructor
  · rintro ⟨_, h1, _, h2, _, h3, h4⟩
    obtain ⟨p, q, a, hp, hq, rfl, rfl⟩ := fitsLayer_cup.1 h1
    obtain ⟨p', q', hp', hq', e₁, rfl⟩ := fitsLayer_node.1 h2
    obtain ⟨p'', q'', b, hp'', hq'', e₂, rfl⟩ := fitsLayer_cap.1 h3
    obtain ⟨p''', q''', d, hp''', hq''', e₃, rfl⟩ := fitsLayer_cap.1 h4
    obtain rfl := List.length_eq_zero_iff.1 hp
    obtain ⟨p₀, p₁, rfl⟩ := List.length_eq_two.1 hq
    obtain ⟨p₂, rfl⟩ := List.length_eq_one_iff.1 hp'
    obtain ⟨p₃, p₄, rfl⟩ := List.length_eq_two.1 hq'
    obtain ⟨p₅, p₆, rfl⟩ := List.length_eq_two.1 hp''
    obtain ⟨p₇, rfl⟩ := List.length_eq_one_iff.1 hq''
    obtain ⟨p₈, rfl⟩ := List.length_eq_one_iff.1 hp'''
    obtain rfl := List.length_eq_zero_iff.1 hq'''
    simp only [List.nil_append, List.cons_append, List.cons.injEq, and_true] at e₁ e₂ e₃
    obtain ⟨rfl, e₄, rfl, rfl⟩ := e₁
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e₂
    obtain ⟨rfl, rfl, rfl⟩ := e₃
    simp [← e₄, hι _]
  · rintro ⟨rfl, rfl⟩
    have h : ∀ j, ι (ι (E (End.leg k.number j))) = E (End.leg k.number j) := fun _ => hι _
    exact ⟨_, fitsLayer_cup.2 ⟨[], [E (End.leg k.number 1), E (End.leg k.number 2)],
        ι (E (End.leg k.number 0)), rfl, rfl, rfl, rfl⟩,
      _, fitsLayer_node.2 ⟨[ι (E (End.leg k.number 0))],
        [E (End.leg k.number 1), E (End.leg k.number 2)], rfl, rfl, by simp [h], rfl⟩,
      _, fitsLayer_cap.2 ⟨[ι (E (End.leg k.number 0)), ι (E (End.leg k.number 2))],
        [E (End.leg k.number 2)], ι (E (End.leg k.number 1)), rfl, rfl, by simp [h], rfl⟩,
      fitsLayer_cap.2 ⟨[ι (E (End.leg k.number 0))], [], ι (E (End.leg k.number 2)), rfl, rfl,
        by simp [h], rfl⟩⟩

/-- **A vertex may be turned by half a turn in either direction.** -/
theorem fitsWord_turned (hι : Involutive ι) {k : Vertex} :
    FitsWord ι F E c (couponTurnedLeft Vertex.bot Vertex.top k) u v ↔
      FitsWord ι F E c (couponTurnedRight Vertex.bot Vertex.top k) u v :=
  (fitsWord_turnedLeft hι).trans (fitsWord_turnedRight hι).symm

end RefinedNotions.TrivalentIsotopy
