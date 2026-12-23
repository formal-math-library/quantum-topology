/-
Closing a glued space of ideal triangles: a fan of triangles is glued to every boundary side, and
the free sides of the fans are glued to each other in pairs.
-/
import Canon.Lemmas.Surface.IdealRealization.Boundary
import Canon.Lemmas.Surface.IdealRealization.MapSmooth
import Mathlib.Data.Sym.Sym2

/-!
# The closure pattern of a glued space of ideal triangles

Let `side : F → Fin 3 → E` be a labelling of the sides of a family of ideal triangles, and let a
number `num b` be given for every boundary side `b` of the labelling, together with a matching
`partner` of the set of pairs `(b, j)`, `j < num b`, without fixed points.  (In the application
`num b` is the number of ends of a stated tangle on the boundary edge `b`, and the matching says
which two ends are joined when the tangle is closed up.)

The *closure* of the labelling is a new labelling, of the triangles of `side` together with
`num b + 1` new triangles for every boundary side `b`, the *fan* of `b`:

* the triangles `(b, j)`, `j < num b`, are the *ears*: the side `2` of the ear `(b, 0)` is glued
  to `b`, the side `2` of the ear `(b, j + 1)` to the side `0` of the ear `(b, j)` (a *spine*),
  and the side `1` of the ear `(b, j)` (its *final side*) to the final side of the ear
  `partner (b, j)`;
* the triangle `(b, num b)` is the *cap*: its side `2` is glued to the last spine, or to `b`
  itself if `num b = 0`, and its sides `0` and `1` are glued to each other.

Every side of the closure is glued to exactly one other side, so the glued space of the closure
has no boundary.  All the spines of the fan of `b` end at one vertex, the vertex `0` of its
triangles, which is glued to the first vertex of the side `b`.

## Main definitions

* `Surface.BoundarySide side`: the boundary sides of a labelling.
* `Surface.ClosurePattern side`: the numbers `num b` and the matching `partner`.
* `Surface.ClosurePattern.side`: the labelling of the closure.
* `Surface.ClosurePattern.cutSide`: the labelling of the closure cut open along the sides of the
  fans: the old triangles glued as before, and the triangles of the fans free.

## Main statements

* `Surface.ClosurePattern.sideLeTwo_side`: no label of the closure is carried by three sides.
* `Surface.ClosurePattern.not_isBoundarySide_side`: the closure has no boundary side.
* `Surface.ClosurePattern.side_surjective`: every label of the closure is the label of a side.
-/

universe u t

namespace Surface

open IdealRealization

variable {F : Type u} {E : Type t}

/-- The boundary sides of a labelling of the sides of a family of triangles: the sides which are
glued to no other side. -/
abbrev BoundarySide (side : F → Fin 3 → E) : Type u :=
  {p : F × Fin 3 // IsBoundarySide side p.1 p.2}

/-- A *closure pattern* for a labelling of the sides of a family of triangles: a number `num b`
for every boundary side `b`, and a matching `partner`, without fixed points, of the set of pairs
`(b, j)` with `j < num b`. -/
structure ClosurePattern (side : F → Fin 3 → E) where
  /-- The number of ears glued to the boundary side `b`. -/
  num : BoundarySide side → ℕ
  /-- The matching of the ears. -/
  partner : (Σ b : BoundarySide side, Fin (num b)) → Σ b : BoundarySide side, Fin (num b)
  /-- The matching is an involution. -/
  partner_partner : ∀ x, partner (partner x) = x
  /-- The matching has no fixed point. -/
  partner_ne : ∀ x, partner x ≠ x

namespace ClosurePattern

variable {side₀ : F → Fin 3 → E} (P : ClosurePattern side₀)

/-- The ears of a closure pattern: the pairs `(b, j)` with `j < num b`. -/
abbrev End : Type u :=
  Σ b : BoundarySide side₀, Fin (P.num b)

/-- The triangles of the fans of a closure pattern: the ears `(b, j)`, `j < num b`, and the caps
`(b, num b)`. -/
abbrev Ear : Type u :=
  Σ b : BoundarySide side₀, Fin (P.num b + 1)

/-- The triangles of the closure: the old ones and those of the fans. -/
abbrev Face : Type u :=
  F ⊕ P.Ear

/-- The labels of the sides of the closure: the old labels, the spines, the pairs of matched
final sides, and the folds of the caps. -/
inductive Label : Type (max u t)
  | old (e : E) : Label
  | spine (x : P.End) : Label
  | final (s : {s : Sym2 P.End // ∃ x, s = s(x, P.partner x)}) : Label
  | fold (b : BoundarySide side₀) : Label

/-- The label of the final side of the ear `x`: the pair formed by `x` and its partner. -/
def pair (x : P.End) : {s : Sym2 P.End // ∃ x, s = s(x, P.partner x)} :=
  ⟨s(x, P.partner x), x, rfl⟩

theorem pair_partner (x : P.End) : P.pair (P.partner x) = P.pair x := by
  apply Subtype.ext
  change s(P.partner x, P.partner (P.partner x)) = s(x, P.partner x)
  rw [P.partner_partner, Sym2.eq_swap]

theorem pair_eq_pair_iff {x y : P.End} : P.pair x = P.pair y ↔ y = x ∨ y = P.partner x := by
  constructor
  · intro h
    have h' : s(x, P.partner x) = s(y, P.partner y) := congrArg Subtype.val h
    rcases Sym2.eq_iff.1 h' with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact Or.inl h1.symm
    · exact Or.inr h2.symm
  · rintro (rfl | rfl)
    · rfl
    · exact (P.pair_partner x).symm

/-- The labels of the three sides of the triangle `(b, j)` of the fan of `b`. -/
def earSide (b : BoundarySide side₀) (j : Fin (P.num b + 1)) : Fin 3 → P.Label
  | 0 => if hj : (j : ℕ) < P.num b then Label.spine ⟨b, ⟨j, hj⟩⟩ else Label.fold b
  | 1 => if hj : (j : ℕ) < P.num b then Label.final (P.pair ⟨b, ⟨j, hj⟩⟩) else Label.fold b
  | 2 => if hj : (j : ℕ) = 0 then Label.old (side₀ b.1.1 b.1.2)
      else Label.spine ⟨b, ⟨(j : ℕ) - 1, by have := j.2; omega⟩⟩

/-- The labelling of the closure: the old triangles keep their labels, and the triangles of the
fans are labelled by `Surface.ClosurePattern.earSide`. -/
def side : P.Face → Fin 3 → P.Label
  | Sum.inl f, k => Label.old (side₀ f k)
  | Sum.inr x, k => P.earSide x.1 x.2 k

/-- The labelling of the closure cut open along all the sides of the triangles of the fans: the
old triangles keep their labels and every side of a triangle of a fan gets a label of its
own. -/
def cutSide : P.Face → Fin 3 → E ⊕ P.Ear × Fin 3
  | Sum.inl f, k => Sum.inl (side₀ f k)
  | Sum.inr x, k => Sum.inr (x, k)

/-- The map of labels under which the cut closure is glued back to the closure. -/
def cutLabel : E ⊕ P.Ear × Fin 3 → P.Label
  | Sum.inl e => Label.old e
  | Sum.inr p => P.earSide p.1.1 p.1.2 p.2

theorem side_eq_cutLabel (f : P.Face) (k : Fin 3) : P.side f k = P.cutLabel (P.cutSide f k) := by
  rcases f with f | x <;> rfl

@[simp]
theorem side_inl (f : F) (k : Fin 3) : P.side (Sum.inl f) k = Label.old (side₀ f k) :=
  rfl

@[simp]
theorem side_inr (x : P.Ear) (k : Fin 3) : P.side (Sum.inr x) k = P.earSide x.1 x.2 k :=
  rfl

/-! ### The sides carrying a given label -/

/-- The ear, or triangle of a fan, numbered by the ear `x` itself. -/
abbrev earOf (x : P.End) : P.Ear :=
  ⟨x.1, x.2.castSucc⟩

/-- The triangle of the fan that follows the ear `x`. -/
abbrev earNext (x : P.End) : P.Ear :=
  ⟨x.1, x.2.succ⟩

/-- The cap of the fan of the boundary side `b`. -/
abbrev cap (b : BoundarySide side₀) : P.Ear :=
  ⟨b, Fin.last _⟩

@[simp]
theorem earSide_earOf_zero (x : P.End) : P.earSide x.1 x.2.castSucc 0 = Label.spine x := by
  obtain ⟨b, i⟩ := x
  simp [earSide]

@[simp]
theorem earSide_earOf_one (x : P.End) :
    P.earSide x.1 x.2.castSucc 1 = Label.final (P.pair x) := by
  obtain ⟨b, i⟩ := x
  simp [earSide]

@[simp]
theorem earSide_earNext_two (x : P.End) : P.earSide x.1 x.2.succ 2 = Label.spine x := by
  obtain ⟨b, i⟩ := x
  simp [earSide]

@[simp]
theorem earSide_cap_zero (b : BoundarySide side₀) : P.earSide b (Fin.last _) 0 = Label.fold b := by
  simp [earSide]

@[simp]
theorem earSide_cap_one (b : BoundarySide side₀) : P.earSide b (Fin.last _) 1 = Label.fold b := by
  simp [earSide]

@[simp]
theorem earSide_zero_two (b : BoundarySide side₀) :
    P.earSide b 0 2 = Label.old (side₀ b.1.1 b.1.2) := by
  simp [earSide]

/-- The numbers of strands of the fans across the three sides of the triangle `(b, j)` of the
fan of `b`: of the `num b - j` strands which enter through the side `2`, one leaves through the
final side `1` and the others go on through the spine `0`; no strand meets the cap. -/
def earNum (y : P.Ear) : Fin 3 → ℕ :=
  ![P.num y.1 - y.2 - 1, if (y.2 : ℕ) < P.num y.1 then 1 else 0, P.num y.1 - y.2]

theorem earNum_earOf (x : P.End) :
    P.earNum (P.earOf x) = ![P.num x.1 - x.2 - 1, 1, P.num x.1 - x.2] := by
  simp [earNum]

theorem earNum_cap (b : BoundarySide side₀) : P.earNum (P.cap b) = ![0, 0, 0] := by
  simp [earNum]

theorem earNum_zero_two (b : BoundarySide side₀) : P.earNum ⟨b, 0⟩ 2 = P.num b := by
  simp [earNum]

/-- A triangle of a fan is an ear or the cap. -/
theorem ear_cases (y : P.Ear) : (∃ x : P.End, y = P.earOf x) ∨ y = P.cap y.1 := by
  obtain ⟨b, j⟩ := y
  rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
  · exact Or.inl ⟨⟨b, i⟩, rfl⟩
  · exact Or.inr rfl

/-- A triangle of a fan is the first one or follows an ear. -/
theorem ear_cases' (y : P.Ear) : y = ⟨y.1, 0⟩ ∨ ∃ x : P.End, y = P.earNext x := by
  obtain ⟨b, j⟩ := y
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨⟨b, i⟩, rfl⟩

/-- The sides of the closure with an old label. -/
theorem side_eq_old_iff {p : P.Face × Fin 3} {e : E} :
    P.side p.1 p.2 = Label.old e ↔
      (∃ f k, p = (Sum.inl f, k) ∧ side₀ f k = e) ∨
        ∃ b : BoundarySide side₀, p = (Sum.inr ⟨b, 0⟩, 2) ∧ side₀ b.1.1 b.1.2 = e := by
  obtain ⟨f | y, k⟩ := p
  · simp
  · simp only [side_inr, reduceCtorEq, false_and, exists_false, Prod.mk.injEq, Sum.inr.injEq,
      false_or]
    constructor
    · intro h
      rcases P.ear_cases' y with hy | ⟨x, hy⟩
      · rw [hy] at h ⊢
        fin_cases k
        · rcases P.ear_cases ⟨y.1, 0⟩ with ⟨x, hx⟩ | hx
          · rw [hx] at h; simp at h
          · rw [hx] at h; simp at h
        · rcases P.ear_cases ⟨y.1, 0⟩ with ⟨x, hx⟩ | hx
          · rw [hx] at h; simp at h
          · rw [hx] at h; simp at h
        · refine ⟨y.1, ⟨rfl, rfl⟩, ?_⟩
          simpa using h
      · rw [hy] at h
        fin_cases k
        · rcases P.ear_cases (P.earNext x) with ⟨x', hx⟩ | hx
          · rw [hx] at h; simp at h
          · rw [hx] at h; simp at h
        · rcases P.ear_cases (P.earNext x) with ⟨x', hx⟩ | hx
          · rw [hx] at h; simp at h
          · rw [hx] at h; simp at h
        · simp at h
    · rintro ⟨b, ⟨rfl, rfl⟩, rfl⟩
      simp

/-- The six kinds of sides of the triangles of the fans. -/
theorem earSide_cases (y : P.Ear) (k : Fin 3) :
    (∃ x : P.End, y = P.earOf x ∧ k = 0) ∨ (∃ x : P.End, y = P.earOf x ∧ k = 1) ∨
      (y = P.cap y.1 ∧ k = 0) ∨ (y = P.cap y.1 ∧ k = 1) ∨ (y = ⟨y.1, 0⟩ ∧ k = 2) ∨
        ∃ x : P.End, y = P.earNext x ∧ k = 2 := by
  fin_cases k
  · rcases P.ear_cases y with ⟨x, hx⟩ | hx
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hx, rfl⟩))
  · rcases P.ear_cases y with ⟨x, hx⟩ | hx
    · exact Or.inr (Or.inl ⟨x, hx, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, rfl⟩)))
  · rcases P.ear_cases' y with hy | ⟨x, hx⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hy, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨x, hx, rfl⟩))))

/-- The two sides of the closure on a spine. -/
theorem side_eq_spine_iff {p : P.Face × Fin 3} {x : P.End} :
    P.side p.1 p.2 = Label.spine x ↔
      p = (Sum.inr (P.earOf x), 0) ∨ p = (Sum.inr (P.earNext x), 2) := by
  obtain ⟨f | y, k⟩ := p
  · simp
  · constructor
    · intro h
      rcases P.earSide_cases y k with ⟨x', rfl, rfl⟩ | ⟨x', rfl, rfl⟩ | ⟨hy, rfl⟩ | ⟨hy, rfl⟩ |
        ⟨hy, rfl⟩ | ⟨x', rfl, rfl⟩
      · simp only [side_inr, earSide_earOf_zero, Label.spine.injEq] at h
        rw [h]
        exact Or.inl rfl
      · simp at h
      · rw [hy] at h
        simp at h
      · rw [hy] at h
        simp at h
      · rw [hy] at h
        simp at h
      · simp only [side_inr, earSide_earNext_two, Label.spine.injEq] at h
        rw [h]
        exact Or.inr rfl
    · rintro (h | h)
      · simp only [Prod.mk.injEq, Sum.inr.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp
      · simp only [Prod.mk.injEq, Sum.inr.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp

/-- The two sides of the closure on the fold of a cap. -/
theorem side_eq_fold_iff {p : P.Face × Fin 3} {b : BoundarySide side₀} :
    P.side p.1 p.2 = Label.fold b ↔
      p = (Sum.inr (P.cap b), 0) ∨ p = (Sum.inr (P.cap b), 1) := by
  obtain ⟨f | y, k⟩ := p
  · simp
  · constructor
    · intro h
      rcases P.earSide_cases y k with ⟨x', rfl, rfl⟩ | ⟨x', rfl, rfl⟩ | ⟨hy, rfl⟩ | ⟨hy, rfl⟩ |
        ⟨hy, rfl⟩ | ⟨x', rfl, rfl⟩
      · simp at h
      · simp at h
      · rw [hy] at h ⊢
        simp only [side_inr, earSide_cap_zero, Label.fold.injEq] at h
        rw [h]
        exact Or.inl rfl
      · rw [hy] at h ⊢
        simp only [side_inr, earSide_cap_one, Label.fold.injEq] at h
        rw [h]
        exact Or.inr rfl
      · rw [hy] at h
        simp at h
      · simp at h
    · rintro (h | h)
      · simp only [Prod.mk.injEq, Sum.inr.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp
      · simp only [Prod.mk.injEq, Sum.inr.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp

/-- The sides of the closure on a pair of matched final sides. -/
theorem side_eq_final_iff {p : P.Face × Fin 3}
    {s : {s : Sym2 P.End // ∃ x, s = s(x, P.partner x)}} :
    P.side p.1 p.2 = Label.final s ↔
      ∃ x : P.End, P.pair x = s ∧ p = (Sum.inr (P.earOf x), 1) := by
  obtain ⟨f | y, k⟩ := p
  · simp
  · constructor
    · intro h
      rcases P.earSide_cases y k with ⟨x', rfl, rfl⟩ | ⟨x', rfl, rfl⟩ | ⟨hy, rfl⟩ | ⟨hy, rfl⟩ |
        ⟨hy, rfl⟩ | ⟨x', rfl, rfl⟩
      · simp at h
      · simp only [side_inr, earSide_earOf_one, Label.final.injEq] at h
        exact ⟨x', h, rfl⟩
      · rw [hy] at h
        simp at h
      · rw [hy] at h
        simp at h
      · rw [hy] at h
        simp at h
      · simp at h
    · rintro ⟨x, rfl, h⟩
      simp only [Prod.mk.injEq, Sum.inr.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp

/-! ### The closure is a labelling without boundary sides -/

/-- **No label of the closure is carried by three sides**, if none of the given labelling is. -/
theorem sideLeTwo_side (hs : SideLeTwo side₀) : SideLeTwo P.side := by
  intro p q r hpq hqr
  cases hl : P.side q.1 q.2 with
  | old e =>
    rw [hl] at hpq
    rw [hl] at hqr
    rcases P.side_eq_old_iff.1 hpq with ⟨f, k, rfl, hp⟩ | ⟨b, rfl, hp⟩ <;>
    rcases P.side_eq_old_iff.1 hl with ⟨f', k', rfl, hq⟩ | ⟨b', rfl, hq⟩ <;>
    rcases P.side_eq_old_iff.1 hqr.symm with ⟨f'', k'', rfl, hr⟩ | ⟨b'', rfl, hr⟩
    · rcases hs (f, k) (f', k') (f'', k'') (hp.trans hq.symm) (hq.trans hr.symm) with h | h | h
      · exact Or.inl (by rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2])
      · exact Or.inr (Or.inl (by rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2]))
      · exact Or.inr (Or.inr (by rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2]))
    · have h1 := b''.2 (f, k) (hp.trans hr.symm)
      have h2 := b''.2 (f', k') (hq.trans hr.symm)
      exact Or.inl (by rw [(Prod.mk.inj h1).1, (Prod.mk.inj h1).2, (Prod.mk.inj h2).1,
        (Prod.mk.inj h2).2])
    · have h1 := b'.2 (f, k) (hp.trans hq.symm)
      have h2 := b'.2 (f'', k'') (hr.trans hq.symm)
      exact Or.inr (Or.inr (by rw [(Prod.mk.inj h1).1, (Prod.mk.inj h1).2, (Prod.mk.inj h2).1,
        (Prod.mk.inj h2).2]))
    · have h1 : b'' = b' := Subtype.ext (b'.2 b''.1 (hr.trans hq.symm))
      exact Or.inr (Or.inl (by rw [h1]))
    · have h1 := b.2 (f', k') (hq.trans hp.symm)
      have h2 := b.2 (f'', k'') (hr.trans hp.symm)
      exact Or.inr (Or.inl (by rw [(Prod.mk.inj h1).1, (Prod.mk.inj h1).2, (Prod.mk.inj h2).1,
        (Prod.mk.inj h2).2]))
    · have h1 : b'' = b := Subtype.ext (b.2 b''.1 (hr.trans hp.symm))
      exact Or.inr (Or.inr (by rw [h1]))
    · have h1 : b' = b := Subtype.ext (b.2 b'.1 (hq.trans hp.symm))
      exact Or.inl (by rw [h1])
    · have h1 : b' = b := Subtype.ext (b.2 b'.1 (hq.trans hp.symm))
      exact Or.inl (by rw [h1])
  | spine x =>
    rw [hl] at hpq
    rw [hl] at hqr
    rcases P.side_eq_spine_iff.1 hpq with rfl | rfl <;>
    rcases P.side_eq_spine_iff.1 hl with rfl | rfl <;>
    rcases P.side_eq_spine_iff.1 hqr.symm with rfl | rfl <;> simp
  | fold b =>
    rw [hl] at hpq
    rw [hl] at hqr
    rcases P.side_eq_fold_iff.1 hpq with rfl | rfl <;>
    rcases P.side_eq_fold_iff.1 hl with rfl | rfl <;>
    rcases P.side_eq_fold_iff.1 hqr.symm with rfl | rfl <;> simp
  | final s =>
    rw [hl] at hpq
    rw [hl] at hqr
    obtain ⟨x, hx, rfl⟩ := P.side_eq_final_iff.1 hpq
    obtain ⟨y, hy, rfl⟩ := P.side_eq_final_iff.1 hl
    obtain ⟨z, hz, rfl⟩ := P.side_eq_final_iff.1 hqr.symm
    rcases P.pair_eq_pair_iff.1 (hx.trans hy.symm) with rfl | rfl
    · exact Or.inl rfl
    · rcases P.pair_eq_pair_iff.1 (hy.trans hz.symm) with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · rw [P.partner_partner]
        exact Or.inr (Or.inr rfl)

/-- **The closure has no boundary side**: every side of the closure is glued to another one. -/
theorem not_isBoundarySide_side (f : P.Face) (k : Fin 3) : ¬ IsBoundarySide P.side f k := by
  intro hb
  rcases f with f | y
  · by_cases h : IsBoundarySide side₀ f k
    · have := hb (Sum.inr ⟨⟨(f, k), h⟩, 0⟩, 2) (by simp)
      simp at this
    · simp only [IsBoundarySide, not_forall] at h
      obtain ⟨p, hp, hne⟩ := h
      have := hb (Sum.inl p.1, p.2) (by simp [hp])
      simp only [Prod.mk.injEq, Sum.inl.injEq] at this
      exact hne (Prod.ext this.1 this.2)
  · rcases P.earSide_cases y k with ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨hy, rfl⟩ | ⟨hy, rfl⟩ |
      ⟨hy, rfl⟩ | ⟨x, rfl, rfl⟩
    · have := hb (Sum.inr (P.earNext x), 2) (by simp)
      simp at this
    · have := hb (Sum.inr (P.earOf (P.partner x)), 1) (by simp [P.pair_partner])
      simp only [Prod.mk.injEq, Sum.inr.injEq, and_true] at this
      have h2 : P.partner x = x := by
        obtain ⟨b, i⟩ := x
        generalize P.partner ⟨b, i⟩ = z at this
        obtain ⟨b', i'⟩ := z
        simp only [Sigma.mk.injEq] at this
        obtain ⟨rfl, h3⟩ := this
        rw [Fin.castSucc_inj.1 (eq_of_heq h3)]
      exact P.partner_ne x h2
    · rw [hy] at hb
      have := hb (Sum.inr (P.cap y.1), 1) (by simp)
      simp at this
    · rw [hy] at hb
      have := hb (Sum.inr (P.cap y.1), 0) (by simp)
      simp at this
    · rw [hy] at hb
      have := hb (Sum.inl y.1.1.1, y.1.1.2) (by simp)
      simp at this
    · have := hb (Sum.inr (P.earOf x), 0) (by simp)
      simp at this

/-- **Every label of the closure is the label of a side**, if every given label is. -/
theorem side_surjective (hsurj : ∀ e, ∃ f k, side₀ f k = e) (l : P.Label) :
    ∃ f k, P.side f k = l := by
  cases l with
  | old e =>
    obtain ⟨f, k, h⟩ := hsurj e
    exact ⟨Sum.inl f, k, by simp [h]⟩
  | spine x => exact ⟨Sum.inr (P.earOf x), 0, by simp⟩
  | final s =>
    obtain ⟨s, x, rfl⟩ := s
    exact ⟨Sum.inr (P.earOf x), 1, by simp [pair]⟩
  | fold b => exact ⟨Sum.inr (P.cap b), 0, by simp⟩

/-! ### The cut closure -/

/-- No label of the cut closure is carried by three sides, if none of the given labelling
is. -/
theorem sideLeTwo_cutSide (hs : SideLeTwo side₀) : SideLeTwo P.cutSide := by
  rintro ⟨f | x, k⟩ ⟨f' | x', k'⟩ ⟨f'' | x'', k''⟩ hpq hqr <;>
    simp only [cutSide, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq] at hpq hqr
  · rcases hs (f, k) (f', k') (f'', k'') hpq hqr with h | h | h
    · exact Or.inl (by rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2])
    · exact Or.inr (Or.inl (by rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2]))
    · exact Or.inr (Or.inr (by rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2]))
  · exact Or.inl (by rw [hpq.1, hpq.2])

/-- Every side of a triangle of a fan is a boundary side of the cut closure. -/
theorem isBoundarySide_cutSide_inr (x : P.Ear) (k : Fin 3) :
    IsBoundarySide P.cutSide (Sum.inr x) k := by
  rintro ⟨f | x', k'⟩ h <;> simp only [cutSide, reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq] at h
  rw [h.1, h.2]

/-- A side of an old triangle is a boundary side of the cut closure exactly when it is a
boundary side of the given labelling. -/
theorem isBoundarySide_cutSide_inl_iff (f : F) (k : Fin 3) :
    IsBoundarySide P.cutSide (Sum.inl f) k ↔ IsBoundarySide side₀ f k := by
  constructor
  · intro h p hp
    have := h (Sum.inl p.1, p.2) (by simp [cutSide, hp])
    simp only [Prod.mk.injEq, Sum.inl.injEq] at this
    exact Prod.ext this.1 this.2
  · rintro h ⟨f' | x', k'⟩ hp <;> simp only [cutSide, reduceCtorEq, Sum.inl.injEq] at hp
    have := h (f', k') hp
    rw [(Prod.mk.inj this).1, (Prod.mk.inj this).2]

end ClosurePattern

end Surface
