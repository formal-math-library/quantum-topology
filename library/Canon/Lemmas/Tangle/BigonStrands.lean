/-
The strands that close up when the two crossings of a bigon of a tangle diagram code are erased.
-/
import Canon.Lemmas.Diagram.ResolveCommute
import Canon.Lemmas.Tangle.MarkingPoints

/-!
# Closed strands at a bigon of a tangle diagram code

Let two crossings of a code `D : TangleB.RawPD a b` be joined by two arcs that bound a face with two
sides, as in `TangleB.RawPD.AddsOrientedBigon`: the arc leaving at the end after `p` ends at `q`,
and the arc leaving at the end after `q` ends at `p`.  When the strands are pulled straight through
the two crossings, the strands that close up into circles are read off the four arcs that leave the
bigon, at the ends opposite to `p`, to `q` and to the ends after them
(`TangleB.RawPD.closedStrands_pair_of_bigon`).

The number `TangleB.RawPD.closedStrands` is defined with the labels `0`, …, `3` of the ends at a
crossing; `TangleB.RawPD.closed_ends_eq` states it with any end `y` at the crossing, its
opposite end and the end after it.
-/

open Diagram

namespace Diagram

variable {α : Type*} [DecidableEq α] {e : α → α}

/-- The two pairs of opposite points of four points can be cut out of a pairing starting from any
of the four points: the number of pairs that are pairs already does not depend on the start. -/
theorem detach_closed_rotate (he : Function.Involutive e) (hne : ∀ x, e x ≠ x) {A B C E : α}
    (hd : [A, B, C, E].Nodup) :
    (if e A = C then 1 else 0) + (if detach e A C B = E then 1 else 0) =
      (if e B = E then 1 else 0) + (if detach e B E C = A then 1 else 0) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hd
  obtain ⟨⟨a1, a2, a3⟩, ⟨b2, b3⟩, c3⟩ := hd
  simp only [detach_apply_eq_ite he hne a2, detach_apply_eq_ite he hne b3]
  have inv : ∀ p q, e p = q → e q = p := fun p q h => by rw [← h, he]
  grind

/-- The two pairs of opposite points of four points can be cut out of a pairing starting from any
of the four points: the resulting pairing does not depend on the start. -/
theorem detach_detach_rotate (he : Function.Involutive e) (hne : ∀ x, e x ≠ x) {A B C E : α}
    (hd : [A, B, C, E].Nodup) :
    detach (detach e A C) B E = detach (detach e B E) C A := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hd
  obtain ⟨⟨a1, a2, a3⟩, ⟨b2, b3⟩, c3⟩ := hd
  rw [detach_detach_comm he hne a2 b3 a1 a3 (Ne.symm b2) c3,
    detach_comm (detach_involutive he B E) (detach_ne hne B E) a2]

/-- **Closed strands at a bigon.**  Let `e` be a pairing in which `R` is joined to `Q` and `S` to
`P`, and let `P'`, `R'`, `Q'`, `S'` be four more points.  When the pairs `Q Q'`, `S S'`, `P P'`,
`R R'` are cut out one after the other, the pairs that are pairs already are counted by the
partners of `P'`, `R'`, `Q'`, `S'`: the strand through `P`, `S` closes up if `S'` is joined to
`P'`, the strand through `R`, `Q` if `Q'` is joined to `R'`, and the two together form one closed
strand if `Q'` and `P'` are joined to `S'` and `R'`, or `Q'` and `S'` to `P'` and `R'`. -/
theorem detach_closed_bigon (he : Function.Involutive e) (hne : ∀ x, e x ≠ x)
    {P P' R R' Q Q' S S' : α} (hd : [P, R, P', R', Q, S, Q', S'].Nodup)
    (h1 : e R = Q) (h2 : e S = P) :
    (if e Q = Q' then 1 else 0) + (if detach e Q Q' S = S' then 1 else 0) +
        (if detach (detach e Q Q') S S' P = P' then 1 else 0) +
        (if detach (detach (detach e Q Q') S S') P P' R = R' then 1 else 0) =
      (if e S' = P' then 1 else 0) + (if e Q' = R' then 1 else 0) +
        (if e Q' = S' ∧ e P' = R' then 1 else 0) + (if e Q' = P' ∧ e S' = R' then 1 else 0) := by
  have he1 := detach_involutive he Q Q'
  have hne1 := detach_ne hne Q Q'
  have he2 := detach_involutive he1 S S'
  have hne2 := detach_ne hne1 S S'
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hd
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, ⟨b2, b3, b4, b5, b6, b7⟩, ⟨c3, c4, c5, c6, c7⟩,
    ⟨d4, d5, d6, d7⟩, ⟨e5, e6, e7⟩, ⟨f6, f7⟩, g7⟩ := hd
  simp only [detach_apply_eq_ite he2 hne2 a2, detach_apply_eq_ite he1 hne1 f7,
    detach_apply_eq_ite he hne e6]
  have inv : ∀ p q, e p = q → e q = p := fun p q h => by rw [← h, he]
  grind

end Diagram

namespace TangleB

namespace RawPD

variable {a b : ℕ} (D : RawPD a b)

/-- The four ends at a crossing, starting from any of them, are four different darts. -/
theorem nodup_ends (y : D.Crossing × ZMod 4) :
    ([Sum.inl y, Sum.inl (D.rot y), Sum.inl (D.opp y), Sum.inl (D.opp (D.rot y))] :
      List D.Dart).Nodup := by
  obtain ⟨c, j⟩ := y
  have h : ∀ i k : ZMod 4, i ≠ k → (Sum.inl (c, j + i) : D.Dart) ≠ Sum.inl (c, j + k) :=
    fun i k hik h => hik (add_left_cancel (congrArg Prod.snd (Sum.inl_injective h)))
  have h0 : (Sum.inl (c, j) : D.Dart) = Sum.inl (c, j + 0) := by rw [add_zero]
  have h3 : (Sum.inl (D.opp (D.rot (c, j))) : D.Dart) = Sum.inl (c, j + 3) := by
    show (Sum.inl (c, j + 1 + 2) : D.Dart) = _
    rw [add_assoc]
    rfl
  rw [h0, h3]
  simp only [rot, opp, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true]
  exact ⟨⟨h 0 1 (by decide), h 0 2 (by decide), h 0 3 (by decide)⟩,
    ⟨h 1 2 (by decide), h 1 3 (by decide)⟩, h 2 3 (by decide)⟩

/-- A dart at a crossing is none of the four ends at another crossing. -/
theorem disjoint_ends {y z : D.Crossing × ZMod 4} (h : y.1 ≠ z.1) :
    List.Disjoint
      ([Sum.inl y, Sum.inl (D.rot y), Sum.inl (D.opp y), Sum.inl (D.opp (D.rot y))] : List D.Dart)
      [Sum.inl z, Sum.inl (D.rot z), Sum.inl (D.opp z), Sum.inl (D.opp (D.rot z))] := by
  have hy : ∀ d ∈ ([Sum.inl y, Sum.inl (D.rot y), Sum.inl (D.opp y),
      Sum.inl (D.opp (D.rot y))] : List D.Dart), ∃ i, d = Sum.inl (y.1, i) := by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  have hz : ∀ d ∈ ([Sum.inl z, Sum.inl (D.rot z), Sum.inl (D.opp z),
      Sum.inl (D.opp (D.rot z))] : List D.Dart), ∃ i, d = Sum.inl (z.1, i) := by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  intro d hd hd'
  obtain ⟨i, rfl⟩ := hy d hd
  obtain ⟨i', hi'⟩ := hz _ hd'
  exact h (Prod.mk.inj (Sum.inl.inj hi')).1

variable {D}

/-- Sums of two labels of ends at a crossing. -/
private theorem zmod_four_add : ((1 : ZMod 4) + 1 = 2) ∧ ((1 : ZMod 4) + 2 = 3) ∧
    ((2 : ZMod 4) + 1 = 3) ∧ ((2 : ZMod 4) + 2 = 0) ∧ ((3 : ZMod 4) + 1 = 0) ∧
    ((3 : ZMod 4) + 2 = 1) ∧ ((0 : ZMod 4) + 2 = 2) := by
  decide

/-- The strands that close up when a pairing of the darts is cut at the two pairs of opposite
ends of a crossing, counted from the end with the label `0`, are counted as well from any end `y`
at this crossing. -/
theorem closed_ends_eq {e : D.Dart → D.Dart} (he : Function.Involutive e) (hne : ∀ x, e x ≠ x)
    (y : D.Crossing × ZMod 4) :
    (if e (Sum.inl (y.1, 0)) = Sum.inl (y.1, 2) then 1 else 0) +
        (if detach e (Sum.inl (y.1, 0)) (Sum.inl (y.1, 2)) (Sum.inl (y.1, 1)) = Sum.inl (y.1, 3)
          then 1 else 0) =
      (if e (Sum.inl y) = Sum.inl (D.opp y) then 1 else 0) +
        (if detach e (Sum.inl y) (Sum.inl (D.opp y)) (Sum.inl (D.rot y)) =
          Sum.inl (D.opp (D.rot y)) then 1 else 0) := by
  obtain ⟨c, j⟩ := y
  have r0 := detach_closed_rotate he hne (D.nodup_ends (c, 0))
  have r1 := detach_closed_rotate he hne (D.nodup_ends (c, 1))
  have r2 := detach_closed_rotate he hne (D.nodup_ends (c, 2))
  simp only [opp, rot, zero_add, zmod_four_add] at r0 r1 r2
  rcases zmod_four_cases j with rfl | rfl | rfl | rfl <;>
    simp only [opp, rot, zero_add, zmod_four_add]
  · exact r0
  · exact r0.trans r1
  · exact r0.trans (r1.trans r2)

/-- The pairing obtained by cutting a pairing of the darts at the two pairs of opposite ends of a
crossing, starting from the end with the label `0`, is obtained as well starting from any end `y`
at this crossing. -/
theorem detach_detach_ends_eq {e : D.Dart → D.Dart} (he : Function.Involutive e)
    (hne : ∀ x, e x ≠ x) (y : D.Crossing × ZMod 4) :
    detach (detach e (Sum.inl (y.1, 0)) (Sum.inl (y.1, 2))) (Sum.inl (y.1, 1)) (Sum.inl (y.1, 3)) =
      detach (detach e (Sum.inl y) (Sum.inl (D.opp y))) (Sum.inl (D.rot y))
        (Sum.inl (D.opp (D.rot y))) := by
  obtain ⟨c, j⟩ := y
  have r0 := detach_detach_rotate he hne (D.nodup_ends (c, 0))
  have r1 := detach_detach_rotate he hne (D.nodup_ends (c, 1))
  have r2 := detach_detach_rotate he hne (D.nodup_ends (c, 2))
  simp only [opp, rot, zero_add, zmod_four_add] at r0 r1 r2
  rcases zmod_four_cases j with rfl | rfl | rfl | rfl <;>
    simp only [opp, rot, zero_add, zmod_four_add]
  · exact r0
  · exact r0.trans r1
  · exact r0.trans (r1.trans r2)

/-- **Closed strands at a bigon.**  Let the arc of `D` that leaves at the end after `p` end at
`q`, and the arc that leaves at the end after `q` end at `p`, at two different crossings.  When
the strands are pulled straight through these two crossings, the strand through `p` closes up if
the ends opposite to `p` and to the end after `q` are joined by an arc; the strand through `q`
closes up if the ends opposite to `q` and to the end after `p` are joined by an arc; and the two
strands form one closed strand if the four arcs that leave the bigon join these four ends in one
of the two other ways. -/
theorem closedStrands_pair_of_bigon {p q : D.Crossing × ZMod 4} (hpq : p.1 ≠ q.1)
    (h1 : D.edge (Sum.inl (D.rot p)) = Sum.inl q) (h2 : D.edge (Sum.inl (D.rot q)) = Sum.inl p) :
    D.closedStrands [p.1, q.1] =
      (if D.edge (Sum.inl (D.opp (D.rot q))) = Sum.inl (D.opp p) then 1 else 0) +
        (if D.edge (Sum.inl (D.opp q)) = Sum.inl (D.opp (D.rot p)) then 1 else 0) +
        (if D.edge (Sum.inl (D.opp q)) = Sum.inl (D.opp (D.rot q)) ∧
            D.edge (Sum.inl (D.opp p)) = Sum.inl (D.opp (D.rot p)) then 1 else 0) +
        (if D.edge (Sum.inl (D.opp q)) = Sum.inl (D.opp p) ∧
            D.edge (Sum.inl (D.opp (D.rot q))) = Sum.inl (D.opp (D.rot p)) then 1 else 0) := by
  have he : Function.Involutive D.edge := D.edge_edge
  have hne := D.edge_ne
  have he1 := detach_involutive (detach_involutive he (Sum.inl (q.1, 0)) (Sum.inl (q.1, 2)))
    (Sum.inl (q.1, 1)) (Sum.inl (q.1, 3))
  have hne1 := detach_ne (detach_ne hne (Sum.inl (q.1, 0)) (Sum.inl (q.1, 2)))
    (Sum.inl (q.1, 1)) (Sum.inl (q.1, 3))
  have hd := (D.nodup_ends p).append (D.nodup_ends q) (D.disjoint_ends hpq)
  rw [← detach_closed_bigon he hne hd h1 h2, ← closed_ends_eq he hne q,
    ← detach_detach_ends_eq he hne q, add_assoc, ← closed_ends_eq he1 hne1 p, ← add_assoc]
  simp only [closedStrands, straightened, zero_add]
  rfl

end RawPD

end TangleB
