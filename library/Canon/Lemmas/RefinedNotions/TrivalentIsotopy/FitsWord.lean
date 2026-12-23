/-
Values on the lowest and on the highest row of a word of simple tangles.
-/
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.Values

/-!
# Values on the two rows of a word

A word of simple tangles relates the values on the row below it to those on the row above it. The
relation for a product of words is the composite, and vertical strands beside a word keep their
values. So a local change of a picture is seen on the values at the rows where it takes place.

## Main definition

* `RefinedNotions.TrivalentIsotopy.FitsWord`: the values on the two rows of a word fit.
-/

namespace RefinedNotions.TrivalentIsotopy

open WFoamB WFoamB.Diagram WFoamB.SKTG Published3 Diagram.Layered

variable {α : Type*} {ι : α → α} {F : Mark → Bool → α} {E : End → α}
  {w w' : List (SimpleTangle Label Vertex)} {u v : List α} {c : ℕ} {l : SimpleTangle Label Vertex}

/-- The values `u` on the row below a word and `v` on the row above it **fit**: there are values on
the rows between them that fit as well. -/
def FitsWord (ι : α → α) (F : Mark → Bool → α) (E : End → α) (c : ℕ)
    (w : List (SimpleTangle Label Vertex)) (u v : List α) : Prop :=
  ∃ rs, FitsRows ι F E c w u rs ∧ rs.getLastD u = v

@[simp]
theorem fitsWord_nil : FitsWord ι F E c [] u v ↔ u = v := by
  simp [FitsWord, FitsRows]

theorem fitsWord_cons : FitsWord ι F E c (l :: w) u v ↔
    ∃ m, FitsLayer ι F E c l u m ∧ FitsWord ι F E (c + (crossed [l]).length) w m v := by
  constructor
  · rintro ⟨_, ⟨m, rs, rfl, h1, h2⟩, h3⟩
    exact ⟨m, h1, rs, h2, by rwa [List.getLastD_cons] at h3⟩
  · rintro ⟨m, h1, rs, h2, h3⟩
    exact ⟨m :: rs, ⟨m, rs, rfl, h1, h2⟩, by rwa [List.getLastD_cons]⟩

theorem fitsWord_append : FitsWord ι F E c (w ++ w') u v ↔
    ∃ m, FitsWord ι F E c w u m ∧ FitsWord ι F E (c + (crossed w).length) w' m v := by
  induction w generalizing c u with
  | nil => simp [crossed]
  | cons l w ih =>
    rw [crossed_cons]
    simp only [List.cons_append, fitsWord_cons, ih, List.length_append, ← add_assoc]
    exact ⟨fun ⟨m, h, m', h', h''⟩ => ⟨m', ⟨m, h, h'⟩, h''⟩,
      fun ⟨m', ⟨m, h, h'⟩, h''⟩ => ⟨m, h, m', h', h''⟩⟩

theorem fitsWord_congr {F' : Mark → Bool → α} {E' : End → α} {c' : ℕ}
    (hF : ∀ i < (crossed w).length, ∀ o, F' (pieceMark o (c' + i)) = F (pieceMark o (c + i)))
    (hE : ∀ k ∈ couponsOf w, ∀ i, E' (End.leg k.number i) = E (End.leg k.number i)) :
    FitsWord ι F' E' c' w u v ↔ FitsWord ι F E c w u v :=
  exists_congr fun _ => and_congr_left' (fitsRows_congr hF hE)

/-! ### Vertical strands beside a word -/

theorem fitsLayer_whisker {p q : List (TangleEnd Label)} :
    FitsLayer ι F E c (Layer.whisker p q l) u v ↔ ∃ x y u' v', x.length = p.length ∧
      y.length = q.length ∧ FitsLayer ι F E c l u' v' ∧ u = x ++ u' ++ y ∧ v = x ++ v' ++ y := by
  constructor
  · rintro ⟨x, y, a, b, hx, hy, h, rfl, rfl⟩
    rw [Layer.whisker, List.length_append] at hx hy
    refine ⟨x.take p.length, y.drop l.2.2.length, x.drop p.length ++ a ++ y.take l.2.2.length,
      x.drop p.length ++ b ++ y.take l.2.2.length, by simp [hx], by simp [hy],
      ⟨x.drop p.length, y.take l.2.2.length, a, b, by simp [hx], by simp [hy], h, rfl, rfl⟩, ?_, ?_⟩
    all_goals
      conv_lhs => rw [← List.take_append_drop p.length x, ← List.take_append_drop l.2.2.length y]
      simp only [List.append_assoc]
  · rintro ⟨x, y, _, _, hx, hy, ⟨x', y', a, b, hx', hy', h, rfl, rfl⟩, rfl, rfl⟩
    exact ⟨x ++ x', y' ++ y, a, b, by simp [Layer.whisker, hx, hx'],
      by simp [Layer.whisker, hy, hy'], h, by simp, by simp⟩

theorem crossed_whisker {p q : List (TangleEnd Label)} :
    crossed (w.map (Layer.whisker p q)) = crossed w := by
  rw [crossed, List.filterMap_map]
  rfl

/-- Vertical strands beside a word keep their values. -/
theorem fitsWord_whisker {p q : List (TangleEnd Label)} (hw : w ≠ []) :
    FitsWord ι F E c (w.map (Layer.whisker p q)) u v ↔ ∃ x y u' v', x.length = p.length ∧
      y.length = q.length ∧ FitsWord ι F E c w u' v' ∧ u = x ++ u' ++ y ∧ v = x ++ v' ++ y := by
  induction w generalizing c u with
  | nil => exact absurd rfl hw
  | cons l w ih =>
    rw [List.map_cons, fitsWord_cons]
    have e : crossed [Layer.whisker p q l] = crossed [l] := crossed_whisker (w := [l])
    simp only [fitsLayer_whisker, e]
    rcases w with _ | ⟨l', w⟩
    · simp only [List.map_nil, fitsWord_nil, fitsWord_cons]
      constructor
      · rintro ⟨m, ⟨x, y, u', v', hx, hy, h, rfl, rfl⟩, rfl⟩
        exact ⟨x, y, u', v', hx, hy, ⟨_, h, rfl⟩, rfl, rfl⟩
      · rintro ⟨x, y, u', v', hx, hy, ⟨_, h, rfl⟩, rfl, rfl⟩
        exact ⟨_, ⟨x, y, u', _, hx, hy, h, rfl, rfl⟩, rfl⟩
    · simp only [ih (List.cons_ne_nil _ _)]
      constructor
      · rintro ⟨m, ⟨x, y, u', m', hx, hy, h, rfl, rfl⟩, x', y', m'', v', hx', hy', h', e, rfl⟩
        obtain ⟨e, h1⟩ := List.append_inj' e (hy.trans hy'.symm)
        obtain ⟨rfl, rfl⟩ := List.append_inj e (hx.trans hx'.symm)
        exact ⟨x, y, u', v', hx, hy, fitsWord_cons.2 ⟨_, h, h'⟩, rfl, by rw [h1]⟩
      · rintro ⟨x, y, u', v', hx, hy, h, rfl, rfl⟩
        obtain ⟨m, h1, h2⟩ := fitsWord_cons.1 h
        exact ⟨_, ⟨x, y, u', m, hx, hy, h1, rfl, rfl⟩, x, y, m, v', hx, hy, h2, rfl, rfl⟩

theorem FitsWord.whisker {p q : List (TangleEnd Label)} {x y : List α}
    (h : FitsWord ι F E c w u v) (hx : x.length = p.length) (hy : y.length = q.length) :
    FitsWord ι F E c (w.map (Layer.whisker p q)) (x ++ u ++ y) (x ++ v ++ y) := by
  by_cases hw : w = []
  · subst hw
    simpa using h
  · exact (fitsWord_whisker hw).2 ⟨x, y, u, v, hx, hy, h, rfl, rfl⟩

/-- **A local change of a word is seen on the values at its two rows.** -/
theorem FitsWord.change {F' : Mark → Bool → α} {E' : End → α} {p q : List (TangleEnd Label)}
    {B C M M' : List (SimpleTangle Label Vertex)} (hM : M ≠ [])
    (hB : ∀ i < (crossed B).length, ∀ o, F' (pieceMark o i) = F (pieceMark o i))
    (hC : ∀ i < (crossed C).length, ∀ o,
      F' (pieceMark o ((crossed B).length + (crossed M').length + i)) =
        F (pieceMark o ((crossed B).length + (crossed M).length + i)))
    (hE : ∀ k ∈ couponsOf B ++ couponsOf C, ∀ i,
      E' (End.leg k.number i) = E (End.leg k.number i))
    (hMM : ∀ u v, FitsWord ι F E (crossed B).length M u v →
      FitsWord ι F' E' (crossed B).length M' u v)
    (h : FitsWord ι F E 0 (B ++ M.map (Layer.whisker p q) ++ C) u v) :
    FitsWord ι F' E' 0 (B ++ M'.map (Layer.whisker p q) ++ C) u v := by
  rw [fitsWord_append, crossed_append, List.length_append, crossed_whisker] at h ⊢
  obtain ⟨m, h, h3⟩ := h
  obtain ⟨m', h1, h2⟩ := fitsWord_append.1 h
  rw [Nat.zero_add] at h2 h3
  refine ⟨m, fitsWord_append.2 ⟨m', ?_, ?_⟩, ?_⟩
  · refine (fitsWord_congr (fun i hi o => ?_) fun k hk => hE k (List.mem_append_left _ hk)).2 h1
    simpa using hB i hi o
  · obtain ⟨x, y, u', v', hx, hy, h4, rfl, rfl⟩ := (fitsWord_whisker hM).1 h2
    rw [Nat.zero_add]
    exact (hMM _ _ h4).whisker hx hy
  · rw [Nat.zero_add]
    exact (fitsWord_congr hC fun k hk => hE k (List.mem_append_right _ hk)).2 h3

/-! ### The elementary tangles -/

theorem fitsLayer_cross {A B : List (TangleEnd Label)} {a b : TangleEnd Label} {o : Bool} :
    FitsLayer ι F E c (A, .inr (.inr (.inr (a, b, o))), B) u v ↔
      ∃ x y, x.length = A.length ∧ y.length = B.length ∧
        u = x ++ F (pieceMark o c) (!a.2) :: F (legMark o c) (!b.2) :: y ∧
        v = x ++ ι (F (legMark o c) b.2) :: ι (F (pieceMark o c) a.2) :: y := by
  constructor
  · rintro ⟨x, y, _, _, hx, hy, ⟨rfl, rfl⟩, rfl, rfl⟩
    exact ⟨x, y, hx, hy, by simp, by simp⟩
  · rintro ⟨x, y, hx, hy, rfl, rfl⟩
    exact ⟨x, y, _, _, hx, hy, ⟨rfl, rfl⟩, by simp, by simp⟩

theorem fitsLayer_cup {A B : List (TangleEnd Label)} {a : TangleEnd Label} :
    FitsLayer ι F E c (A, .inr (.inr (.inl a)), B) u v ↔
      ∃ x y e, x.length = A.length ∧ y.length = B.length ∧ u = x ++ y ∧ v = x ++ e :: ι e :: y := by
  constructor
  · rintro ⟨x, y, _, _, hx, hy, ⟨e, rfl, rfl⟩, rfl, rfl⟩
    exact ⟨x, y, e, hx, hy, by simp, by simp⟩
  · rintro ⟨x, y, e, hx, hy, rfl, rfl⟩
    exact ⟨x, y, _, _, hx, hy, ⟨e, rfl, rfl⟩, by simp, by simp⟩

theorem fitsLayer_cap {A B : List (TangleEnd Label)} {a : TangleEnd Label} :
    FitsLayer ι F E c (A, .inr (.inl a), B) u v ↔
      ∃ x y e, x.length = A.length ∧ y.length = B.length ∧ u = x ++ e :: ι e :: y ∧ v = x ++ y := by
  constructor
  · rintro ⟨x, y, _, _, hx, hy, ⟨e, rfl, rfl⟩, rfl, rfl⟩
    exact ⟨x, y, e, hx, hy, by simp, by simp⟩
  · rintro ⟨x, y, e, hx, hy, rfl, rfl⟩
    exact ⟨x, y, _, _, hx, hy, ⟨e, rfl, rfl⟩, by simp, by simp⟩

theorem fitsLayer_node {A B : List (TangleEnd Label)} {k : Vertex} :
    FitsLayer ι F E c (A, .inl k, B) u v ↔
      ∃ x y, x.length = A.length ∧ y.length = B.length ∧ u = x ++ E (End.leg k.number 0) :: y ∧
        v = x ++ ι (E (End.leg k.number 2)) :: ι (E (End.leg k.number 1)) :: y := by
  constructor
  · rintro ⟨x, y, _, _, hx, hy, ⟨rfl, rfl⟩, rfl, rfl⟩
    exact ⟨x, y, hx, hy, by simp, by simp⟩
  · rintro ⟨x, y, hx, hy, rfl, rfl⟩
    exact ⟨x, y, _, _, hx, hy, ⟨rfl, rfl⟩, by simp, by simp⟩

end RefinedNotions.TrivalentIsotopy
