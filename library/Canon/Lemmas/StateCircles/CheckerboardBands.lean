import Canon.Lemmas.StateCircles.Oriented
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Bands between the black regions of a checkerboard coloured code

The darts of a code are pairs `(c, i)` of a double point and a position `i : ZMod 4` in
counterclockwise order, `α` pairs the two ends of every arc, and `virt` marks the double points
that are virtual.  The corner named by `(c, i)` lies between the ends `i - 1` and `i`.  The walk
around a region of the surface of the code follows an arc and then turns to the next end at a
classical crossing and passes straight on at a virtual one.  No planarity is assumed.

For a colouring of the regions, the black ones are discs and each classical crossing gives a band
between its two black corners.  The boundary circles of the discs with the bands of a set `F` of
crossings are the circles of the smoothing that joins the black corners at the crossings of `F`
and separates them at the other classical crossings.

* `StateCircles.col_succ`, `StateCircles.col_across`: how the colour changes at a double point.
* `StateCircles.card_sameCycle_blackBands`: the boundary circles are the circles of that smoothing.
* `StateCircles.blackState`: the state of that smoothing, read off the labels of the over strands.
* `StateCircles.card_sameCycle_blackBands_state`: the same count for this state.
-/

namespace StateCircles

variable {C : Type*} {α : C × ZMod 4 → C × ZMod 4} {col : C × ZMod 4 → Bool} {virt : C → Bool}

/-- In a checkerboard colouring the colour changes from each corner at a classical crossing to
the next one. -/
theorem col_succ (hα : ∀ d, α (α d) = d)
    (h1 : ∀ d, col ((α d).1, (α d).2 + if virt (α d).1 then 2 else 1) = col d)
    (h2 : ∀ d, col (α d) = !col d) {c : C} (hc : virt c = false) (i : ZMod 4) :
    col (c, i + 1) = !col (c, i) := by
  have h := h1 (α (c, i))
  rw [hα] at h
  simpa [hc, h2] using h

/-- In a checkerboard colouring the two ends opposite at a virtual double point have different
colours. -/
theorem col_across (hα : ∀ d, α (α d) = d)
    (h1 : ∀ d, col ((α d).1, (α d).2 + if virt (α d).1 then 2 else 1) = col d)
    (h2 : ∀ d, col (α d) = !col d) {c : C} (hc : virt c = true) (i : ZMod 4) :
    col (c, i + 2) = !col (c, i) := by
  have h := h1 (α (c, i))
  rw [hα] at h
  simpa [hc, h2] using h

/-- In a checkerboard colouring the colour changes from each corner at a classical crossing to
the one before it. -/
theorem col_pred (hα : ∀ d, α (α d) = d)
    (h1 : ∀ d, col ((α d).1, (α d).2 + if virt (α d).1 then 2 else 1) = col d)
    (h2 : ∀ d, col (α d) = !col d) {c : C} (hc : virt c = false) (i : ZMod 4) :
    col (c, i - 1) = !col (c, i) := by
  have h := col_succ hα h1 h2 hc (i - 1)
  rw [sub_add_cancel] at h
  rw [h, Bool.not_not]

variable [Finite C]

/-- **Boundary circles of discs and bands.**  Let `next` run along an arc and then to the next
corner of the region, on the ends of colour `v`, and let `flip` pass to the opposite corner at the
crossings in `F`, all classical, and fix the other ends.  If a smoothing `τ` turns an end of the
other colour back at the crossings in `F` and goes on as `next` does elsewhere, then the cycles
of `next * flip` are as many as the closed curves made of arcs and smoothing arcs. -/
theorem card_sameCycle_blackBands (hα : ∀ d, α (α d) = d) (h2 : ∀ d, col (α d) = !col d)
    {v : Bool} (F : C → Prop) [DecidablePred F] (hF : ∀ c, F c → virt c = false)
    (τ : C × ZMod 4 → C × ZMod 4) (hτ : Function.Involutive τ) (hcτ : ∀ d, col (τ d) = !col d)
    (hτF : ∀ d, col d = !v → τ d =
      if F d.1 then (d.1, d.2 - 1) else (d.1, d.2 + if virt d.1 then 2 else 1))
    (next flip : Equiv.Perm {d : C × ZMod 4 // col d = v})
    (hnext : ∀ d, (next d).1 = ((α d.1).1, (α d.1).2 + if virt (α d.1).1 then 2 else 1))
    (hflip : ∀ d, (flip d).1 = if F d.1.1 then (d.1.1, d.1.2 + 2) else d.1) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (next * flip))) = numCircles α τ := by
  have hρ : ∀ d, ((flip * next) d).1 = τ (α d.1) := by
    intro d
    have hd : col (α d.1) = !v := by rw [h2, d.2]
    rw [Equiv.Perm.mul_apply, hflip, hnext, hτF _ hd]
    by_cases h : F (α d.1).1
    · rw [if_pos h, if_pos h, hF _ h]
      simp only [Bool.false_eq_true, if_false]
      rw [add_assoc, show (1 : ZMod 4) + 2 = -1 by decide, sub_eq_add_neg]
    · rw [if_neg h, if_neg h]
  rw [← card_sameCycle_eq_numCircles hα h2 hcτ hτ (flip * next) hρ]
  refine Nat.card_congr (Quotient.congr flip fun a b => ?_)
  show (next * flip).SameCycle a b ↔ (flip * next).SameCycle (flip a) (flip b)
  rw [show flip * next = flip * (next * flip) * flip⁻¹ by group, Equiv.Perm.sameCycle_conj]
  simp

/-- The state of a set `F` of bands between the black (`true`) corners, `true` for the
`B`-smoothing: at a crossing in `F` it is the label `over` of a black end, outside `F` the
opposite of it. -/
def blackState (isOver col : C × ZMod 4 → Bool) (F : C → Prop) [DecidablePred F] (c : C) : Bool :=
  (isOver (c, 0) == col (c, 0)) == decide (F c)

omit [Finite C] in
/-- The state of a set of bands at a classical crossing, read at any of its corners. -/
theorem blackState_eq (hα : ∀ d, α (α d) = d)
    (h1 : ∀ d, col ((α d).1, (α d).2 + if virt (α d).1 then 2 else 1) = col d)
    (h2 : ∀ d, col (α d) = !col d)
    {isOver : C × ZMod 4 → Bool} (hov : ∀ c i, isOver (c, i + 1) = !isOver (c, i))
    (F : C → Prop) [DecidablePred F] {c : C} (hc : virt c = false) (i : ZMod 4) :
    blackState isOver col F c = ((isOver (c, i) == col (c, i)) == decide (F c)) := by
  have key : ∀ n : ℕ, (isOver (c, (n : ZMod 4)) == col (c, (n : ZMod 4))) =
      (isOver (c, 0) == col (c, 0)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← ih, Nat.cast_succ, hov, col_succ hα h1 h2 hc]
      cases isOver (c, (n : ZMod 4)) <;> cases col (c, (n : ZMod 4)) <;> rfl
  have h := key i.val
  rw [ZMod.natCast_rightInverse i] at h
  rw [blackState, h]

omit [Finite C] in
/-- At a crossing of `F` the state of the bands is the label of a black end. -/
theorem blackState_of_mem (hα : ∀ d, α (α d) = d)
    (h1 : ∀ d, col ((α d).1, (α d).2 + if virt (α d).1 then 2 else 1) = col d)
    (h2 : ∀ d, col (α d) = !col d)
    {isOver : C × ZMod 4 → Bool} (hov : ∀ c i, isOver (c, i + 1) = !isOver (c, i))
    (F : C → Prop) [DecidablePred F] {c : C} (hc : virt c = false) (i : ZMod 4)
    (hi : col (c, i) = true) (hF : F c) : blackState isOver col F c = isOver (c, i) := by
  rw [blackState_eq hα h1 h2 hov F hc i, hi, decide_eq_true hF]
  cases isOver (c, i) <;> rfl

/-- **Circles of a state as boundary circles.**  For the state of a set `F` of bands between the
black corners, the smoothing that passes straight on at the virtual double points and, at a
classical crossing, joins an end to the next one counterclockwise exactly when its label equals
the state has as many circles as the walk with the bands of `F` has cycles. -/
theorem card_sameCycle_blackBands_state (hα : ∀ d, α (α d) = d)
    (h1 : ∀ d, col ((α d).1, (α d).2 + if virt (α d).1 then 2 else 1) = col d)
    (h2 : ∀ d, col (α d) = !col d)
    {isOver : C × ZMod 4 → Bool} (hov : ∀ c i, isOver (c, i + 1) = !isOver (c, i))
    (F : C → Prop) [DecidablePred F] (hF : ∀ c, F c → virt c = false)
    (τ : C × ZMod 4 → C × ZMod 4) (hτ : Function.Involutive τ)
    (hτs : ∀ d, τ d = if virt d.1 then (d.1, d.2 + 2)
      else if isOver d = blackState isOver col F d.1 then (d.1, d.2 + 1) else (d.1, d.2 - 1))
    (next flip : Equiv.Perm {d : C × ZMod 4 // col d = true})
    (hnext : ∀ d, (next d).1 = ((α d.1).1, (α d.1).2 + if virt (α d.1).1 then 2 else 1))
    (hflip : ∀ d, (flip d).1 = if F d.1.1 then (d.1.1, d.1.2 + 2) else d.1) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (next * flip))) = numCircles α τ := by
  refine card_sameCycle_blackBands hα h2 F hF τ hτ ?_ ?_ next flip hnext hflip
  · rintro ⟨c, i⟩
    rw [hτs]
    cases hc : virt c
    · simp only [Bool.false_eq_true, if_false]
      split
      · exact col_succ hα h1 h2 hc i
      · exact col_pred hα h1 h2 hc i
    · exact col_across hα h1 h2 hc i
  · rintro ⟨c, i⟩ hd
    rw [hτs]
    cases hc : virt c
    · simp only [Bool.false_eq_true, if_false]
      rw [blackState_eq hα h1 h2 hov F hc i, hd]
      by_cases h : F c <;> cases isOver (c, i) <;> simp [h]
    · have hn : ¬ F c := fun h => by simp [hF c h] at hc
      simp [hn]

end StateCircles
