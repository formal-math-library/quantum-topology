import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.Fintype.Card

open Function

noncomputable section

namespace TangleStacking

namespace ChainWalk

universe u

variable {P : Type u} (next : P → Option P)

/-- `next` is injective where it is defined. -/
def PartialInj : Prop := ∀ p q r, next p = some r → next q = some r → p = q

/-- One step along `next`, on optional points. -/
def step (o : Option P) : Option P := o.bind next

/-- The point reached from `p` after `n` steps, if the path from `p` is that long. -/
def walk (p : P) (n : ℕ) : Option P := (step next)^[n] (some p)

/-- `p` is a start: no point has `p` as its successor. -/
def IsStart (p : P) : Prop := ∀ q, next q ≠ some p

variable {next}

/-- The walk of length zero stays at the point. -/
@[simp] theorem walk_zero (p : P) : walk next p 0 = some p := rfl

/-- One more step of a walk is one step of `next`. -/
theorem walk_succ (p : P) (n : ℕ) : walk next p (n + 1) = (walk next p n).bind next := by
  unfold walk
  rw [iterate_succ_apply']
  rfl

/-- A walk is the first step followed by a walk. -/
theorem walk_succ' (p : P) (n : ℕ) :
    walk next p (n + 1) = (step next)^[n] (next p) := by
  unfold walk
  rw [iterate_succ_apply]
  rfl

/-- Nothing comes after the end of a walk. -/
theorem step_iterate_none (n : ℕ) : (step next)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply]; exact ih

/-- A walk that has stopped stays stopped. -/
theorem walk_eq_none_of_le {p : P} {n m : ℕ} (h : walk next p n = none) (hnm : n ≤ m) :
    walk next p m = none := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  unfold walk at h ⊢
  rw [add_comm, iterate_add_apply, h, step_iterate_none]

/-- From a start, a walk never comes back to a point it has passed. -/
theorem walk_injective (hinj : PartialInj next) {p : P} (hs : IsStart next p) :
    ∀ {i j : ℕ} {q : P}, walk next p i = some q → walk next p j = some q → i = j := by
  intro i
  induction i with
  | zero =>
    intro j q hi hj
    cases j with
    | zero => rfl
    | succ j =>
      simp only [walk_zero, Option.some.injEq] at hi
      subst hi
      rw [walk_succ] at hj
      cases h : walk next p j with
      | none => rw [h] at hj; cases hj
      | some a => rw [h] at hj; exact absurd hj (hs a)
  | succ i ih =>
    intro j q hi hj
    cases j with
    | zero =>
      simp only [walk_zero, Option.some.injEq] at hj
      subst hj
      rw [walk_succ] at hi
      cases h : walk next p i with
      | none => rw [h] at hi; cases hi
      | some a => rw [h] at hi; exact absurd hi (hs a)
    | succ j =>
      rw [walk_succ] at hi hj
      cases ha : walk next p i with
      | none => rw [ha] at hi; cases hi
      | some a =>
        cases hb : walk next p j with
        | none => rw [hb] at hj; cases hj
        | some b =>
          rw [ha] at hi
          rw [hb] at hj
          have hab : a = b := hinj a b q hi hj
          subst hab
          rw [ih ha hb]

/-- From a start, every walk of a finite type stops. -/
theorem exists_walk_eq_none [Finite P] (hinj : PartialInj next) {p : P} (hs : IsStart next p) :
    ∃ n, walk next p n = none := by
  by_contra hne
  push Not at hne
  have hsome : ∀ n, (walk next p n).isSome := fun n => Option.ne_none_iff_isSome.1 (hne n)
  let f : ℕ → P := fun n => (walk next p n).get (hsome n)
  have hf : Injective f := fun i j hij =>
    walk_injective hinj hs (Option.eq_some_of_isSome (hsome i))
      (by rw [Option.eq_some_of_isSome (hsome j)]; exact congrArg some hij.symm)
  exact not_injective_infinite_finite f hf

open Classical in
variable (next) in
/-- The number of points on the path from `p` (the least `n` at which the walk stops; `0` if it
never stops). -/
def chainLen (p : P) : ℕ := if h : ∃ n, walk next p n = none then Nat.find h else 0

/-- The walk from a start stops at the length of its path. -/
theorem walk_chainLen [Finite P] (hinj : PartialInj next) {p : P} (hs : IsStart next p) :
    walk next p (chainLen next p) = none := by
  have h := exists_walk_eq_none hinj hs
  unfold chainLen
  rw [dif_pos h]
  exact Nat.find_spec h

/-- Before its length, the walk from a start goes on. -/
theorem walk_isSome_of_lt [Finite P] (hinj : PartialInj next) {p : P} (hs : IsStart next p)
    {i : ℕ} (hi : i < chainLen next p) : (walk next p i).isSome := by
  have h := exists_walk_eq_none hinj hs
  unfold chainLen at hi
  rw [dif_pos h] at hi
  exact Option.ne_none_iff_isSome.1 (Nat.find_min h hi)

/-- The path from a start has at least one point. -/
theorem chainLen_pos [Finite P] (hinj : PartialInj next) {p : P} (hs : IsStart next p) :
    0 < chainLen next p := by
  rcases Nat.eq_zero_or_pos (chainLen next p) with h | h
  · have := walk_chainLen hinj hs
    rw [h, walk_zero] at this
    cases this
  · exact h

variable (next) in
/-- The `i`-th point of the path from `p` (`p` itself past its end). -/
def piece (p : P) (i : ℕ) : P := (walk next p i).getD p

/-- Before its length, the walk from a start is at its `i`-th point. -/
theorem walk_eq_piece [Finite P] (hinj : PartialInj next) {p : P} (hs : IsStart next p)
    {i : ℕ} (hi : i < chainLen next p) : walk next p i = some (piece next p i) := by
  unfold piece
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (walk_isSome_of_lt hinj hs hi)
  rw [ha]
  rfl

/-- Consecutive points of a path are joined by `next`. -/
theorem next_piece [Finite P] (hinj : PartialInj next) {p : P} (hs : IsStart next p)
    {i : ℕ} (hi : i + 1 < chainLen next p) :
    next (piece next p i) = some (piece next p (i + 1)) := by
  have h1 := walk_eq_piece hinj hs hi
  rw [walk_succ, walk_eq_piece hinj hs (Nat.lt_of_succ_lt hi)] at h1
  exact h1

/-- The last point of a path has no successor. -/
theorem next_piece_last [Finite P] (hinj : PartialInj next) {p : P} (hs : IsStart next p) :
    next (piece next p (chainLen next p - 1)) = none := by
  have hpos := chainLen_pos hinj hs
  have h := walk_chainLen hinj hs
  obtain ⟨k, hk⟩ : ∃ k, chainLen next p = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  rw [hk, walk_succ, walk_eq_piece hinj hs (by omega)] at h
  rw [hk, Nat.add_sub_cancel]
  exact h

/-- A point of a path without successor is its last point. -/
theorem chainLen_eq_of_walk [Finite P] (hinj : PartialInj next) {p q : P} (hs : IsStart next p)
    {i : ℕ} (hi : walk next p i = some q) (hq : next q = none) : chainLen next p = i + 1 := by
  have hnone : walk next p (i + 1) = none := by rw [walk_succ, hi]; exact hq
  have h := exists_walk_eq_none hinj hs
  unfold chainLen
  rw [dif_pos h]
  refine le_antisymm (Nat.find_min' h hnone) ?_
  by_contra hlt
  push Not at hlt
  have := walk_eq_none_of_le (Nat.find_spec h) (Nat.lt_succ_iff.1 hlt)
  rw [hi] at this
  cases this

/-- The points of one path are distinct. -/
theorem piece_injective [Finite P] (hinj : PartialInj next) {p : P} (hs : IsStart next p)
    {i j : ℕ} (hi : i < chainLen next p) (hj : j < chainLen next p)
    (h : piece next p i = piece next p j) : i = j :=
  walk_injective hinj hs (walk_eq_piece hinj hs hi) (h ▸ walk_eq_piece hinj hs hj)

/-- Two paths from starts that meet are the same path, met at the same place. -/
theorem eq_of_walk_eq (hinj : PartialInj next) {p p' q : P} (hs : IsStart next p)
    (hs' : IsStart next p') :
    ∀ {i j : ℕ}, walk next p i = some q → walk next p' j = some q → p = p' ∧ i = j := by
  intro i
  induction i generalizing q with
  | zero =>
    intro j hi hj
    simp only [walk_zero, Option.some.injEq] at hi
    subst hi
    cases j with
    | zero => simp only [walk_zero, Option.some.injEq] at hj; exact ⟨hj.symm, rfl⟩
    | succ j =>
      rw [walk_succ] at hj
      cases h : walk next p' j with
      | none => rw [h] at hj; cases hj
      | some a => rw [h] at hj; exact absurd hj (hs a)
  | succ i ih =>
    intro j hi hj
    rw [walk_succ] at hi
    cases ha : walk next p i with
    | none => rw [ha] at hi; cases hi
    | some a =>
      rw [ha] at hi
      cases j with
      | zero =>
        simp only [walk_zero, Option.some.injEq] at hj
        subst hj
        exact absurd hi (hs' a)
      | succ j =>
        rw [walk_succ] at hj
        cases hb : walk next p' j with
        | none => rw [hb] at hj; cases hj
        | some b =>
          rw [hb] at hj
          have hab : a = b := hinj a b q hi hj
          subst hab
          obtain ⟨h1, h2⟩ := ih ha hb
          exact ⟨h1, by rw [h2]⟩

variable (next) in
/-- `q` lies on a path that begins at a start. -/
def OnPath (q : P) : Prop := ∃ p, IsStart next p ∧ ∃ i, walk next p i = some q

open Classical in
variable (next) in
/-- The predecessor of `q`, if there is one. -/
def prev (q : P) : Option P := if h : ∃ p, next p = some q then some h.choose else none

/-- The predecessor map is the inverse of `next`. -/
theorem prev_eq_some {q r : P} (h : prev next q = some r) : next r = some q := by
  unfold prev at h
  split_ifs at h with hq
  · simp only [Option.some.injEq] at h
    rw [← h]
    exact hq.choose_spec

/-- A point without predecessor is a start. -/
theorem isStart_of_prev_eq_none {q : P} (h : prev next q = none) : IsStart next q := by
  intro p hp
  unfold prev at h
  rw [dif_pos ⟨p, hp⟩] at h
  cases h

/-- The predecessor map is injective where it is defined. -/
theorem partialInj_prev : PartialInj (prev next) := fun _ _ _ hp hq =>
  Option.some.inj ((prev_eq_some hp).symm.trans (prev_eq_some hq))

/-- A backward walk is a forward walk read backwards. -/
theorem walk_of_walk_prev :
    ∀ (k : ℕ) {q s : P}, walk (prev next) q k = some s → walk next s k = some q := by
  intro k
  induction k with
  | zero =>
    intro q s h
    simp only [walk_zero, Option.some.injEq] at h ⊢
    exact h.symm
  | succ k ih =>
    intro q s h
    rw [walk_succ'] at h
    cases hq : prev next q with
    | none => rw [hq, step_iterate_none] at h; cases h
    | some q' =>
      rw [hq] at h
      have h' := ih h
      rw [walk_succ, h']
      exact prev_eq_some hq

/-- A point with no successor lies on a path from a start. -/
theorem onPath_of_next_eq_none [Finite P] {q : P}
    (hq : next q = none) : OnPath next q := by
  have hs : IsStart (prev next) q := fun r hr => by
    rw [prev_eq_some hr] at hq
    cases hq
  have hpos := chainLen_pos (partialInj_prev (next := next)) hs
  have hend := walk_chainLen (partialInj_prev (next := next)) hs
  obtain ⟨k, hk⟩ : ∃ k, chainLen (prev next) q = k + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  have hw := walk_eq_piece (partialInj_prev (next := next)) hs (i := k) (by omega)
  rw [hk, walk_succ, hw] at hend
  exact ⟨_, isStart_of_prev_eq_none hend, k, walk_of_walk_prev k hw⟩

/-- Off the paths, a successor exists. -/
theorem next_isSome_of_not_onPath [Finite P] {q : P}
    (hq : ¬ OnPath next q) : (next q).isSome :=
  Option.ne_none_iff_isSome.1 fun h => hq (onPath_of_next_eq_none h)

/-- Off the paths, the successor is off the paths. -/
theorem not_onPath_next [Finite P] (hinj : PartialInj next) {q r : P} (hqr : next q = some r)
    (hq : ¬ OnPath next q) : ¬ OnPath next r := by
  rintro ⟨p, hs, i, hi⟩
  cases i with
  | zero =>
    simp only [walk_zero, Option.some.injEq] at hi
    subst hi
    exact hs q hqr
  | succ i =>
    rw [walk_succ] at hi
    cases ha : walk next p i with
    | none => rw [ha] at hi; cases hi
    | some a =>
      rw [ha] at hi
      have : a = q := hinj a q r hi hqr
      subst this
      exact hq ⟨p, hs, i, ha⟩

variable (next) in
/-- The points off the paths: they lie on cycles. -/
def CyclePoint : Type u := {q : P // ¬ OnPath next q}

/-- `next` on the points off the paths. -/
def cycleNext [Finite P] (hinj : PartialInj next) (q : CyclePoint next) : CyclePoint next :=
  ⟨(next q.1).get (next_isSome_of_not_onPath q.2),
    not_onPath_next hinj (Option.eq_some_of_isSome _) q.2⟩

/-- `cycleNext` is `next`. -/
theorem next_cycleNext [Finite P] (hinj : PartialInj next) (q : CyclePoint next) :
    next q.1 = some (cycleNext hinj q).1 :=
  Option.eq_some_of_isSome _

/-- `cycleNext` is injective. -/
theorem cycleNext_injective [Finite P] (hinj : PartialInj next) :
    Injective (cycleNext hinj) := fun a b h =>
  Subtype.ext (hinj a.1 b.1 _ (next_cycleNext hinj a)
    ((next_cycleNext hinj b).trans (congrArg (fun x : CyclePoint next => some x.1) h.symm)))

/-- The points off the paths form a finite type. -/
instance [Finite P] : Finite (CyclePoint next) := Subtype.finite

/-- Off the paths, `next` is a permutation. -/
def cyclePerm [Finite P] (hinj : PartialInj next) : Equiv.Perm (CyclePoint next) :=
  Equiv.ofBijective (cycleNext hinj) (Finite.injective_iff_bijective.1 (cycleNext_injective hinj))

/-- The permutation off the paths is `next`. -/
theorem next_cyclePerm [Finite P] (hinj : PartialInj next) (q : CyclePoint next) :
    next q.1 = some (cyclePerm hinj q).1 :=
  next_cycleNext hinj q

/-- The length of the cycle through `q`. -/
def cycleLen [Finite P] (hinj : PartialInj next) (q : CyclePoint next) : ℕ :=
  minimalPeriod (cyclePerm hinj) q

/-- Every cycle has at least one point. -/
theorem cycleLen_pos [Finite P] (hinj : PartialInj next) (q : CyclePoint next) :
    0 < cycleLen hinj q :=
  minimalPeriod_pos_of_mem_periodicPts ((cyclePerm hinj).injective.mem_periodicPts q)

/-- Going once around a cycle comes back. -/
theorem cyclePerm_iterate_cycleLen [Finite P] (hinj : PartialInj next) (q : CyclePoint next) :
    (cyclePerm hinj)^[cycleLen hinj q] q = q :=
  iterate_minimalPeriod

end ChainWalk

end TangleStacking
