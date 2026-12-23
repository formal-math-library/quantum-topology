import Canon.Lemmas.Tangle.CodeMoves
import Canon.Lemmas.Diagram.StraightenedPath

/-!
# Pulling strands straight in a tangle diagram code: the path description

`TangleB.RawPD.straightened D cs` is defined by cutting pairs out of the pairing of the darts of
`D`, one crossing of the list `cs` after the other.  This file describes the result by paths, as
`Canon.Lemmas.Diagram.StraightenedPath` does for link diagram codes: the partner of a dart away
from the crossings of `cs` is found by following its arc and then passing straight through the
crossings of `cs`, along arcs of `D`, until a dart away from these crossings, possibly an end
point, is reached.

## Main results

* `Diagram.detach_four_of_away`, `Diagram.detach_four_of_through`, `Diagram.detach_four_of_twice`:
  the partner of a point after two pairs out of four given points are cut out of a pairing.
* `TangleB.RawPD.straightened_involutive`, `TangleB.RawPD.straightened_ne`: the straightened arcs
  are a pairing.
* `TangleB.RawPD.Exits`, `TangleB.RawPD.straightened_eq_of_exits`: the path description.
* `TangleB.RawPD.closedStrands_singleton`: the strands that close up when one crossing is erased.
-/

namespace Diagram

section Four

variable {α : Type*} [DecidableEq α] {g : α → α} {q : ZMod 4 → α}

/-- A point away from the four points `q k` whose partner is away from them keeps its partner
when the pairs `q 0`, `q 2` and `q 1`, `q 3` are cut out. -/
theorem detach_four_of_away (h2 : ∀ x, g (g x) = x) {d : α} (hd : ∀ k, d ≠ q k)
    (hg : ∀ k, g d ≠ q k) : detach (detach g (q 0) (q 2)) (q 1) (q 3) d = g d := by
  have h1 : detach g (q 0) (q 2) d = g d :=
    detach_apply_of_ne_of_ne h2 (hd _) (hd _) (hg _) (hg _)
  rw [detach_apply_of_ne_of_ne (detach_detach h2 _ _) (hd _) (hd _) (by rw [h1]; exact hg _)
    (by rw [h1]; exact hg _), h1]

/-- A point away from the four points `q k` whose partner is `q k`, while the partner of the
opposite point `q (k + 2)` is away from them, gets the latter as its partner when the pairs
`q 0`, `q 2` and `q 1`, `q 3` are cut out. -/
theorem detach_four_of_through (hq : Function.Injective q) (h2 : ∀ x, g (g x) = x)
    (h : ∀ x, g x ≠ x) {d : α} (hd : ∀ k, d ≠ q k) {k : ZMod 4} (hgd : g d = q k)
    (hg' : ∀ j, g (q (k + 2)) ≠ q j) :
    detach (detach g (q 0) (q 2)) (q 1) (q 3) d = g (q (k + 2)) := by
  have i1 : ∀ x, detach g (q 0) (q 2) (detach g (q 0) (q 2) x) = x := detach_detach h2 _ _
  have f1 : ∀ x, detach g (q 0) (q 2) x ≠ x := detach_ne h _ _
  have hk : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  rcases hk k with rfl | rfl | rfl | rfl
  · change ∀ j, g (q 2) ≠ q j at hg'
    change _ = g (q 2)
    exact detach_detach_of_exit h2 h (hq.ne (by decide)) hgd (hd _) (hd _) (hg' _) (hg' _)
  · change ∀ j, g (q 3) ≠ q j at hg'
    change _ = g (q 3)
    exact detach_detach_of_exit' h2 h (hq.ne (by decide)) (hq.ne (by decide))
      (hq.ne (by decide)) (hq.ne (by decide)) (hq.ne (by decide)) hgd (hd _) (hd _) (hg' _)
      (hg' _)
  · change ∀ j, g (q 0) ≠ q j at hg'
    change _ = g (q 0)
    rw [detach_comm h2 h (a := q 0) (b := q 2) (hq.ne (by decide))]
    exact detach_detach_of_exit h2 h (hq.ne (by decide)) hgd (hd _) (hd _) (hg' _) (hg' _)
  · change ∀ j, g (q 1) ≠ q j at hg'
    change _ = g (q 1)
    rw [detach_comm i1 f1 (a := q 1) (b := q 3) (hq.ne (by decide))]
    exact detach_detach_of_exit' h2 h (hq.ne (by decide)) (hq.ne (by decide))
      (hq.ne (by decide)) (hq.ne (by decide)) (hq.ne (by decide)) hgd (hd _) (hd _) (hg' _)
      (hg' _)

omit [DecidableEq α] in
/-- A path that enters the four points from outside and passes through both pairs leaves them
afterwards: if the partner of a point `d` away from the four points is `q k` and the partner of
the opposite point is `q k'`, then the partner of the point opposite to `q k'` is away from the
four points. -/
theorem four_third_away (hq : Function.Injective q) (h2 : ∀ x, g (g x) = x) (h : ∀ x, g x ≠ x)
    {d : α} (hd : ∀ k, d ≠ q k) {k k' : ZMod 4} (hgd : g d = q k) (hk' : g (q (k + 2)) = q k')
    (j : ZMod 4) : g (q (k' + 2)) ≠ q j := by
  intro hk''
  have hgk : g (q k) = d := by rw [← hgd, h2]
  have hgk' : g (q k') = q (k + 2) := by rw [← hk', h2]
  have key : ∀ k k' k'' : ZMod 4, k' = k ∨ k' = k + 2 ∨ k'' = k ∨ k'' = k + 2 ∨ k'' = k' ∨
      k'' = k' + 2 := by decide
  have two : ∀ j : ZMod 4, j + 2 ≠ j := by decide
  have F1 : k' ≠ k := by
    rintro rfl
    have : g (g (q (k' + 2))) = d := by rw [hk', hgk]
    rw [h2] at this
    exact hd _ this.symm
  rcases key k k' j with rfl | rfl | rfl | rfl | rfl | rfl
  · exact F1 rfl
  · exact h _ hk'
  · have : g (g (q (k' + 2))) = d := by rw [hk'', hgk]
    rw [h2] at this
    exact hd _ this.symm
  · have : g (g (q (k' + 2))) = q k' := by rw [hk'', hk']
    rw [h2] at this
    exact two k' (hq this)
  · have : g (g (q (j + 2))) = q (k + 2) := by rw [hk'', hgk']
    rw [h2] at this
    exact F1 (add_right_cancel (hq this))
  · exact h _ hk''

/-- A point away from the four points `q k` whose partner is `q k`, while the partner of the
opposite point is `q k'`, gets as its partner the partner of the point opposite to `q k'`, when
the pairs `q 0`, `q 2` and `q 1`, `q 3` are cut out. -/
theorem detach_four_of_twice (hq : Function.Injective q) (h2 : ∀ x, g (g x) = x)
    (h : ∀ x, g x ≠ x) {d : α} (hd : ∀ k, d ≠ q k) {k k' : ZMod 4} (hgd : g d = q k)
    (hk' : g (q (k + 2)) = q k') :
    detach (detach g (q 0) (q 2)) (q 1) (q 3) d = g (q (k' + 2)) := by
  have i1 : ∀ x, detach g (q 0) (q 2) (detach g (q 0) (q 2) x) = x := detach_detach h2 _ _
  have f1 : ∀ x, detach g (q 0) (q 2) x ≠ x := detach_ne h _ _
  have hk : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  have hgk : g (q k) = d := by rw [← hgd, h2]
  have F1 : k' ≠ k := by
    rintro rfl
    have : g (g (q (k' + 2))) = d := by rw [hk', hgk]
    rw [h2] at this
    exact hd _ this.symm
  have F2 : k' ≠ k + 2 := by
    rintro rfl
    exact h _ hk'
  rcases hk k with rfl | rfl | rfl | rfl
  · rcases hk k' with rfl | rfl | rfl | rfl
    · exact absurd rfl F1
    · exact detach_detach_of_cross h2 h (hq.ne (by decide)) (hq.ne (by decide))
        (hq.ne (by decide)) (hq.ne (by decide)) hgd (hd _) hk'
    · exact absurd rfl F2
    · rw [detach_comm i1 f1 (a := q 1) (b := q 3) (hq.ne (by decide))]
      exact detach_detach_of_cross h2 h (hq.ne (by decide)) (hq.ne (by decide))
        (hq.ne (by decide)) (hq.ne (by decide)) hgd (hd _) hk'
  · rcases hk k' with rfl | rfl | rfl | rfl
    · exact detach_detach_of_cross' h2 h (hq.ne (by decide)) (hq.ne (by decide))
        (hq.ne (by decide)) (hq.ne (by decide)) hgd (hd _) (hd _) hk'
    · exact absurd rfl F1
    · rw [detach_comm h2 h (a := q 0) (b := q 2) (hq.ne (by decide))]
      exact detach_detach_of_cross' h2 h (hq.ne (by decide)) (hq.ne (by decide))
        (hq.ne (by decide)) (hq.ne (by decide)) hgd (hd _) (hd _) hk'
    · exact absurd rfl F2
  · rw [detach_comm h2 h (a := q 0) (b := q 2) (hq.ne (by decide))]
    have i1' : ∀ x, detach g (q 2) (q 0) (detach g (q 2) (q 0) x) = x := detach_detach h2 _ _
    have f1' : ∀ x, detach g (q 2) (q 0) x ≠ x := detach_ne h _ _
    rcases hk k' with rfl | rfl | rfl | rfl
    · exact absurd rfl F2
    · exact detach_detach_of_cross h2 h (hq.ne (by decide)) (hq.ne (by decide))
        (hq.ne (by decide)) (hq.ne (by decide)) hgd (hd _) hk'
    · exact absurd rfl F1
    · rw [detach_comm i1' f1' (a := q 1) (b := q 3) (hq.ne (by decide))]
      exact detach_detach_of_cross h2 h (hq.ne (by decide)) (hq.ne (by decide))
        (hq.ne (by decide)) (hq.ne (by decide)) hgd (hd _) hk'
  · rw [detach_comm i1 f1 (a := q 1) (b := q 3) (hq.ne (by decide))]
    rcases hk k' with rfl | rfl | rfl | rfl
    · exact detach_detach_of_cross' h2 h (hq.ne (by decide)) (hq.ne (by decide))
        (hq.ne (by decide)) (hq.ne (by decide)) hgd (hd _) (hd _) hk'
    · exact absurd rfl F2
    · rw [detach_comm h2 h (a := q 0) (b := q 2) (hq.ne (by decide))]
      exact detach_detach_of_cross' h2 h (hq.ne (by decide)) (hq.ne (by decide))
        (hq.ne (by decide)) (hq.ne (by decide)) hgd (hd _) (hd _) hk'
    · exact absurd rfl F1

end Four

end Diagram

namespace TangleB

namespace RawPD

variable {a b : ℕ} (D : RawPD a b)

/-- The four darts at a crossing are different. -/
theorem inl_mk_injective (c : D.Crossing) :
    Function.Injective fun k : ZMod 4 => (Sum.inl (c, k) : D.Dart) := fun _ _ h =>
  congrArg Prod.snd (Sum.inl_injective h)

/-- Pulling strands straight keeps the arcs an involution. -/
theorem straightened_involutive (cs : List D.Crossing) :
    Function.Involutive (D.straightened cs) := by
  induction cs with
  | nil => exact D.edge_edge
  | cons c cs ih => exact Diagram.detach_involutive (Diagram.detach_involutive ih _ _) _ _

/-- After pulling strands straight no dart is joined to itself. -/
theorem straightened_ne (cs : List D.Crossing) (d : D.Dart) : D.straightened cs d ≠ d := by
  induction cs generalizing d with
  | nil => exact D.edge_ne d
  | cons c cs ih => exact Diagram.detach_ne (fun x => Diagram.detach_ne ih _ _ x) _ _ d

variable {D}

/-- The dart `d` is away from the crossings of the list `cs`: it is an end point or an end of a
strand at a crossing outside the list. -/
def Away (D : RawPD a b) (cs : List D.Crossing) (d : D.Dart) : Prop :=
  ∀ x : D.Crossing × ZMod 4, d = Sum.inl x → x.1 ∉ cs

/-- `D.Exits cs x y` says that the dart `y` is reached from the dart `x` by passing straight
through the crossings of the list `cs`: if `x` is away from the crossings of the list then
`y = x`; otherwise one passes to the opposite dart at the crossing of `x`, follows its arc, and
goes on from the dart at the other end of this arc. -/
inductive Exits (D : RawPD a b) (cs : List D.Crossing) : D.Dart → D.Dart → Prop
  | done {x : D.Dart} (hx : D.Away cs x) : Exits D cs x x
  | step {x : D.Crossing × ZMod 4} {y : D.Dart} (hx : x.1 ∈ cs)
      (h : Exits D cs (D.edge (Sum.inl (D.opp x))) y) : Exits D cs (Sum.inl x) y

/-- A path through the crossings of the list `c :: cs` starts with a path through the crossings
of `cs`, which either is the whole path or ends at the crossing `c`, and then the path goes on
from the arc of the opposite dart. -/
theorem Exits.decompose {c : D.Crossing} {cs : List D.Crossing} (hc : c ∉ cs) {z y : D.Dart}
    (h : D.Exits (c :: cs) z y) :
    ∃ u, D.Exits cs z u ∧
      ((D.Away [c] u ∧ u = y) ∨
        ∃ k, u = Sum.inl (c, k) ∧ D.Exits (c :: cs) (D.edge (Sum.inl (c, k + 2))) y) := by
  induction h with
  | @done x hx =>
    exact ⟨x, Exits.done fun w hw hm => hx w hw (List.mem_cons_of_mem _ hm),
      Or.inl ⟨fun w hw hm => hx w hw (List.mem_cons.2 (Or.inl (List.mem_singleton.1 hm))), rfl⟩⟩
  | @step x y hx h ih =>
    by_cases hxc : x.1 = c
    · refine ⟨Sum.inl x, Exits.done fun w hw => ?_, Or.inr ⟨x.2, ?_, ?_⟩⟩
      · rw [← Sum.inl_injective hw, hxc]
        exact hc
      · rw [← hxc]
      · have : D.opp x = (c, x.2 + 2) := Prod.ext hxc rfl
        rw [← this]
        exact h
    · obtain ⟨u, hu, hu'⟩ := ih
      exact ⟨u, Exits.step ((List.mem_cons.1 hx).resolve_left hxc) hu, hu'⟩

/-- **Path description of the straightened arcs.**  Let `cs` be a list of different crossings and
`d` a dart away from them.  If the dart `d'` is reached from the other end of the arc of `d` by
passing straight through the crossings of `cs`, then `d` and `d'` are joined by a straightened
arc. -/
theorem straightened_eq_of_exits {cs : List D.Crossing} (hcs : cs.Nodup) {d d' : D.Dart}
    (hd : D.Away cs d) (h : D.Exits cs (D.edge d) d') : D.straightened cs d = d' := by
  induction cs generalizing d d' with
  | nil =>
    have key : ∀ z, D.Exits [] z d' → z = d' := by
      intro z hz
      cases hz with
      | done _ => rfl
      | step hx _ => exact absurd hx List.not_mem_nil
    exact key _ h
  | cons c cs ih =>
    have hc : c ∉ cs := (List.nodup_cons.1 hcs).1
    have ih' := fun {d d' : D.Dart} => ih (d := d) (d' := d') (List.nodup_cons.1 hcs).2
    have h2 := D.straightened_involutive cs
    have h1 := D.straightened_ne cs
    have hq := D.inl_mk_injective c
    have hdc : ∀ k, d ≠ Sum.inl (c, k) := fun k e => hd _ e List.mem_cons_self
    have hdcs : D.Away cs d := fun w hw hm => hd w hw (List.mem_cons_of_mem _ hm)
    have haw : ∀ {u : D.Dart}, D.Away [c] u → ∀ k, u ≠ Sum.inl (c, k) := fun hu k e =>
      hu _ e (List.mem_singleton.2 rfl)
    have hin : ∀ k, D.Away cs (Sum.inl (c, k)) := fun k w hw => by
      rw [← Sum.inl_injective hw]
      exact hc
    obtain ⟨u₁, hu₁, hu₁'⟩ := h.decompose hc
    have e1 : D.straightened cs d = u₁ := ih' hdcs hu₁
    change Diagram.detach (Diagram.detach (D.straightened cs) (Sum.inl (c, 0)) (Sum.inl (c, 2)))
      (Sum.inl (c, 1)) (Sum.inl (c, 3)) d = d'
    rcases hu₁' with ⟨hne, rfl⟩ | ⟨k₁, rfl, h'⟩
    · rw [Diagram.detach_four_of_away (q := fun k => Sum.inl (c, k)) h2 hdc
        (by rw [e1]; exact haw hne), e1]
    · obtain ⟨u₂, hu₂, hu₂'⟩ := h'.decompose hc
      have e2 : D.straightened cs (Sum.inl (c, k₁ + 2)) = u₂ := ih' (hin _) hu₂
      rcases hu₂' with ⟨hne, rfl⟩ | ⟨k₂, rfl, h''⟩
      · rw [Diagram.detach_four_of_through (q := fun k => Sum.inl (c, k)) hq h2 h1 hdc e1
          (by rw [e2]; exact haw hne), e2]
      · obtain ⟨u₃, hu₃, hu₃'⟩ := h''.decompose hc
        have e3 : D.straightened cs (Sum.inl (c, k₂ + 2)) = u₃ := ih' (hin _) hu₃
        have haway := Diagram.four_third_away (q := fun k => Sum.inl (c, k)) hq h2 h1 hdc e1 e2
        rw [e3] at haway
        rcases hu₃' with ⟨_, rfl⟩ | ⟨k₃, rfl, _⟩
        · rw [Diagram.detach_four_of_twice (q := fun k => Sum.inl (c, k)) hq h2 h1 hdc e1 e2, e3]
        · exact absurd rfl (haway k₃)

/-- The strand through the darts `(c, 1)` and `(c, 3)` closes up, after the strand through
`(c, 0)` and `(c, 2)` is cut out of a pairing, exactly if its two ends are partners, or each of
them is the partner of an end of the other strand. -/
theorem detach_closes_iff {g : D.Dart → D.Dart} (h2 : ∀ x, g (g x) = x) (h : ∀ x, g x ≠ x)
    (c : D.Crossing) :
    Diagram.detach g (Sum.inl (c, 0)) (Sum.inl (c, 2)) (Sum.inl (c, 1)) = Sum.inl (c, 3) ↔
      g (Sum.inl (c, 1)) = Sum.inl (c, 3) ∨
        (g (Sum.inl (c, 1)) = Sum.inl (c, 0) ∧ g (Sum.inl (c, 2)) = Sum.inl (c, 3)) ∨
        (g (Sum.inl (c, 1)) = Sum.inl (c, 2) ∧ g (Sum.inl (c, 0)) = Sum.inl (c, 3)) := by
  have hq := D.inl_mk_injective c
  have n03 : (Sum.inl (c, 0) : D.Dart) ≠ Sum.inl (c, 3) := hq.ne (by decide)
  have n23 : (Sum.inl (c, 2) : D.Dart) ≠ Sum.inl (c, 3) := hq.ne (by decide)
  have n02 : (Sum.inl (c, 0) : D.Dart) ≠ Sum.inl (c, 2) := hq.ne (by decide)
  by_cases h10 : g (Sum.inl (c, 1)) = Sum.inl (c, 0)
  · rw [Diagram.detach_apply_of_eq_left h2 h n02 h10]
    constructor
    · exact fun h' => Or.inr (Or.inl ⟨h10, h'⟩)
    · rintro (h' | ⟨_, h'⟩ | ⟨h', _⟩)
      · exact absurd (h10.symm.trans h') n03
      · exact h'
      · exact absurd (h10.symm.trans h') n02
  by_cases h12 : g (Sum.inl (c, 1)) = Sum.inl (c, 2)
  · rw [Diagram.detach_apply_of_eq_right h2 h n02 h12]
    constructor
    · exact fun h' => Or.inr (Or.inr ⟨h12, h'⟩)
    · rintro (h' | ⟨h', _⟩ | ⟨_, h'⟩)
      · exact absurd (h12.symm.trans h') n23
      · exact absurd h' h10
      · exact h'
  · rw [Diagram.detach_apply_of_ne_of_ne h2 (hq.ne (by decide)) (hq.ne (by decide)) h10 h12]
    constructor
    · exact fun h' => Or.inl h'
    · rintro (h' | ⟨h', _⟩ | ⟨h', _⟩)
      · exact h'
      · exact absurd h' h10
      · exact absurd h' h12

/-- The number of strands that close up when one crossing is erased. -/
theorem closedStrands_singleton (D : RawPD a b) (c : D.Crossing) {P Q : Prop} [Decidable P]
    [Decidable Q] (hP : D.edge (Sum.inl (c, 0)) = Sum.inl (c, 2) ↔ P)
    (hQ : Diagram.detach D.edge (Sum.inl (c, 0)) (Sum.inl (c, 2)) (Sum.inl (c, 1)) =
      Sum.inl (c, 3) ↔ Q) :
    D.closedStrands [c] = (if P then 1 else 0) + (if Q then 1 else 0) := by
  change 0 + (if D.edge (Sum.inl (c, 0)) = Sum.inl (c, 2) then 1 else 0) +
    (if Diagram.detach D.edge (Sum.inl (c, 0)) (Sum.inl (c, 2)) (Sum.inl (c, 1)) =
      Sum.inl (c, 3) then 1 else 0) = _
  rw [if_congr hP rfl rfl, if_congr hQ rfl rfl, Nat.zero_add]

end RawPD

end TangleB
