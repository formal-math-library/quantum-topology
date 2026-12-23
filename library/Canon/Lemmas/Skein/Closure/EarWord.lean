/-
The states of a closed-up stated tangle on the sides of the fans, and the words of the ears.
-/
import Canon.Lemmas.Skein.Closure.Pattern
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Data.Int.Basic

/-!
# The states on the wall of a closure and the words of the ears

Let `P` be a closure pattern (`Surface.ClosurePattern`).  A stated tangle of the surface with
`num b` ends on the boundary side `b` is closed up in the fans: its `i`-th end on `b` (the
*strand* `(b, i)`) runs through the ears `(b, 0), …, (b, i - 1)`, from the base of each to its
spine, and leaves the ear `(b, i)` through its final side.  So the closed-up tangle crosses the
sides of the fans

* at the boundary sides, once for every strand (`Sum.inl x`);
* at the spine `x = (b, j)`, once for every strand `(b, i)` with `j < i`, a *thread*
  (`Sum.inr (Sum.inl ⟨x, i⟩)`);
* at every pair of matched final sides, once (`Sum.inr (Sum.inr s)`).

A lift of the closed-up tangle carries a state at each of these crossings
(`Surface.ClosurePattern.Crossing`).  In the ear `x = (b, j)` the lift is then one arc at the
corner `1`, from the base with the state of the strand `(b, j)` there to the final side, lying
above arcs at the corner `2`, from the spine to the base, one for every strand `(b, i)` with
`j < i`: the states of these arcs are listed by `Surface.ClosurePattern.earTail`.

## Main definitions

* `Surface.ClosurePattern.Thread`, `Surface.ClosurePattern.Crossing`: the crossings.
* `Surface.ClosurePattern.baseState κ x i`: the state of the strand `i` at the base of the ear
  `x`.
* `Surface.ClosurePattern.earTail κ x`: the pairs of states, at the spine and at the base, of
  the strands which run through the ear `x`.
* `Surface.ClosurePattern.stateOf s`: the states on the wall which repeat the states `s` of the
  ends along the strands and are `+` on the final sides.

## Main statements

* `Surface.ClosurePattern.eq_stateOf_iff`: the states on the wall are `stateOf s` exactly when in
  every ear the strand which leaves has the state given by `s` at the base and `+` on the final
  side, and every strand which runs through has equal states at the base and at the spine.
-/

universe u t

namespace Surface

namespace ClosurePattern

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E} (P : ClosurePattern side₀)

/-- The crossings of the spines by the strands: `⟨x, i⟩` is the crossing of the spine of the ear
`x = (b, j)` by the strand `(b, i)`, where `j < i`. -/
abbrev Thread : Type u :=
  Σ x : P.End, {i : Fin (P.num x.1) // x.2 < i}

/-- The crossings of the sides of the fans by a closed-up tangle: the ends on the boundary
sides, the threads on the spines, and one crossing for every pair of matched final sides. -/
abbrev Crossing : Type u :=
  P.End ⊕ P.Thread ⊕ {s : Sym2 P.End // ∃ x, s = s(x, P.partner x)}

/-- The state of the strand `i` at the base of the ear `x = (b, j)`, for `j ≤ i`, in the states
`κ` on the wall: the state at the boundary side if `j = 0`, and at the spine of the ear
`(b, j - 1)` otherwise. -/
def baseState (κ : P.Crossing → ℤˣ) (x : P.End) (i : Fin (P.num x.1)) : ℤˣ :=
  if h : 0 < (x.2 : ℕ) ∧ x.2 ≤ i then
    κ (Sum.inr (Sum.inl ⟨⟨x.1, ⟨(x.2 : ℕ) - 1, by have := x.2.2; omega⟩⟩,
      ⟨i, by
        have h2 : (x.2 : ℕ) ≤ i := h.2
        exact Fin.lt_def.2 (by change (x.2 : ℕ) - 1 < i; omega)⟩⟩))
  else κ (Sum.inl ⟨x.1, i⟩)

/-- The states of the strands which run through the ear `x = (b, j)`: for every strand `(b, i)`
with `j < i`, in the order of the `i`, the pair of its state at the spine of `x` and of its state
at the base of `x`. -/
def earTail (κ : P.Crossing → ℤˣ) (x : P.End) : List (ℤˣ × ℤˣ) :=
  (List.finRange (P.num x.1)).filterMap fun i =>
    if hi : x.2 < i then some (κ (Sum.inr (Sum.inl ⟨x, ⟨i, hi⟩⟩)), P.baseState κ x i) else none

/-- The states on the wall given by the states `s` of the ends: every strand keeps its state
along the spines, and the states on the final sides are `+`. -/
def stateOf (s : P.End → ℤˣ) : P.Crossing → ℤˣ
  | Sum.inl x => s x
  | Sum.inr (Sum.inl w) => s ⟨w.1.1, w.2.1⟩
  | Sum.inr (Sum.inr _) => 1

theorem mem_earTail_iff {κ : P.Crossing → ℤˣ} {x : P.End} {p : ℤˣ × ℤˣ} :
    p ∈ P.earTail κ x ↔ ∃ (i : Fin (P.num x.1)) (hi : x.2 < i),
      p = (κ (Sum.inr (Sum.inl ⟨x, ⟨i, hi⟩⟩)), P.baseState κ x i) := by
  simp only [earTail, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, hi⟩
    split_ifs at hi with h
    exact ⟨i, h, (Option.some.inj hi).symm⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by rw [dif_pos hi]⟩

theorem baseState_stateOf (s : P.End → ℤˣ) (x : P.End) (i : Fin (P.num x.1)) :
    P.baseState (P.stateOf s) x i = s ⟨x.1, i⟩ := by
  unfold baseState
  split_ifs <;> rfl

/-- **The states which the ear forms select.**  The states `κ` on the wall are the states
`stateOf s` exactly when, in every ear `x`, the strand which leaves the ear has the state
`s x` at the base and `+` on the final side, and every strand which runs through the ear has
the same state at the spine and at the base. -/
theorem eq_stateOf_iff (κ : P.Crossing → ℤˣ) (s : P.End → ℤˣ) :
    κ = P.stateOf s ↔ ∀ x : P.End, P.baseState κ x x.2 = s x ∧
      κ (Sum.inr (Sum.inr (P.pair x))) = 1 ∧ ∀ p ∈ P.earTail κ x, p.1 = p.2 := by
  constructor
  · rintro rfl x
    refine ⟨P.baseState_stateOf s x x.2, rfl, fun p hp => ?_⟩
    obtain ⟨i, hi, rfl⟩ := P.mem_earTail_iff.1 hp
    rw [P.baseState_stateOf]
    rfl
  · intro h
    -- the state of a strand at the base of an ear is its state at the boundary side
    have key : ∀ (b : BoundarySide side₀) (j : ℕ) (hj : j < P.num b) (i : Fin (P.num b)),
        j ≤ i → P.baseState κ ⟨b, ⟨j, hj⟩⟩ i = κ (Sum.inl ⟨b, i⟩) := by
      intro b j
      induction j with
      | zero =>
        intro hj i _
        unfold baseState
        rw [dif_neg]
        simp
      | succ j ih =>
        intro hj i hji
        have hj' : j < P.num b := by omega
        have hlt : (⟨j, hj'⟩ : Fin (P.num b)) < i := Fin.lt_def.2 (by change j < i; omega)
        have h1 := (h ⟨b, ⟨j, hj'⟩⟩).2.2 _ (P.mem_earTail_iff.2 ⟨i, hlt, rfl⟩)
        change κ _ = P.baseState κ ⟨b, ⟨j, hj'⟩⟩ i at h1
        rw [← ih hj' i (by omega), ← h1]
        unfold baseState
        rw [dif_pos ⟨by simp, by exact Fin.le_def.2 hji⟩]
        rfl
    funext c
    rcases c with x | w | s'
    · obtain ⟨b, j⟩ := x
      rw [← key b j j.2 j le_rfl]
      exact (h ⟨b, j⟩).1
    · obtain ⟨⟨b, j⟩, i, hi⟩ := w
      have h1 := (h ⟨b, j⟩).2.2 _ (P.mem_earTail_iff.2 ⟨i, hi, rfl⟩)
      change κ _ = P.baseState κ ⟨b, j⟩ i at h1
      rw [h1, key b j j.2 i (Fin.le_def.1 hi.le)]
      have h2 := (h ⟨b, i⟩).1
      rw [key b i i.2 i le_rfl] at h2
      exact h2
    · obtain ⟨s', x, rfl⟩ := s'
      exact (h x).2.1

end ClosurePattern

end Surface
