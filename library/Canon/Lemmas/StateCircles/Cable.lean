import Canon.Lemmas.Perm.CycleTransfer
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The blackboard cable of a diagram, on darts

A link diagram is recorded here by a set `H` of darts (ends of strands at crossings), the
involution `α` exchanging the two ends of every arc, and the two pairings `a`, `b` of the four
darts at each crossing given by its two smoothings; `a (b d)` is the dart opposite to `d`.  One
more bit `t d` per dart says on which side of `d` the corner cut off by the `a`-arc through `d`
lies: `t d` is true when that corner is counterclockwise from `d`.

The `m`-th blackboard cable replaces every strand by `m` parallel strands and every crossing by an
`m × m` grid of crossings.  Its darts are the triples `(d, r, s)`: the dart pointing in the
direction of `d` at the grid crossing in row `r` and column `s`, rows and columns being counted
from the corner between `d` and `a d`, rows along the strand through `a d`.  This file defines the
arcs and the two smoothings of the cable and shows that the smoothing of the cable by `a` has
exactly `m` closed curves for every closed curve of the smoothing of the diagram by `a`, counted
as cycles of the permutation "follow an arc, then the smoothing".

* `StateCircles.Cable.edge`, `StateCircles.Cable.pairA`, `StateCircles.Cable.pairB`: the cable.
* `StateCircles.Cable.sameCycle_iff`: when two darts of the cable lie on the same oriented curve.
* `StateCircles.Cable.card_cycles`: the count.
-/

namespace StateCircles

namespace Cable

open Equiv

variable {H : Type*}

/-- The hypotheses on a diagram recorded by darts: `α`, `a` and `b` are involutions without fixed
points, `a` and `b` commute and never agree, and both reverse the side bit `t`. -/
structure IsBase (α a b : H → H) (t : H → Bool) : Prop where
  α_α : ∀ d, α (α d) = d
  α_ne : ∀ d, α d ≠ d
  a_a : ∀ d, a (a d) = d
  a_ne : ∀ d, a d ≠ d
  b_b : ∀ d, b (b d) = d
  b_ne : ∀ d, b d ≠ d
  a_b : ∀ d, a (b d) = b (a d)
  a_ne_b : ∀ d, a d ≠ b d
  t_a : ∀ d, t (a d) = !t d
  t_b : ∀ d, t (b d) = !t d

section Defs

variable (α a b : H → H) (t : H → Bool) (m : ℕ)

/-- The position, counted from the corner at the far end of the arc, of the strand that leaves
through `d` in position `r`: positions are reversed when the two corners lie on the same side of
the arc. -/
def flip (d : H) (r : Fin m) : Fin m := if t d = t (α d) then r.rev else r

/-- The arcs of the cable.  Inside a grid the arc leaving `(d, r, s)` with `s > 0` leads to the
neighbouring crossing of the same row; on the side of the grid (`s = 0`) it leads to the grid at
the other end of the arc of `d`. -/
def edge (x : H × Fin m × Fin m) : H × Fin m × Fin m :=
  if h : (x.2.2 : ℕ) = 0 then (α x.1, flip α t m x.1 x.2.1, x.2.2)
  else (a (b x.1), x.2.1.rev, ⟨m - x.2.2, Nat.sub_lt x.2.2.pos (Nat.pos_of_ne_zero h)⟩)

/-- The smoothing of the cable by `a` at every crossing. -/
def pairA (x : H × Fin m × Fin m) : H × Fin m × Fin m := (a x.1, x.2.2, x.2.1)

/-- The smoothing of the cable by `b` at every crossing. -/
def pairB (x : H × Fin m × Fin m) : H × Fin m × Fin m := (b x.1, x.2.2.rev, x.2.1.rev)

/-- The position of a strand among the `m` parallel copies, counted from a fixed side of the
oriented curve it lies on. -/
def lam (d : H) (r : Fin m) : Fin m := if t d then r else r.rev

/-- The curve of the base diagram, with the number of the parallel copy, on which a dart of the
cable lies. -/
def phi (x : H × Fin m × Fin m) : H × Fin m :=
  if h : (x.2.1 : ℕ) + x.2.2 < m then (x.1, lam t m x.1 ⟨x.2.1 + x.2.2, h⟩)
  else (b x.1, lam t m (b x.1) ⟨2 * m - 1 - x.2.1 - x.2.2, by omega⟩)

/-- The dart on the side of a grid that lies on a given copy of a given curve. -/
def iota (y : H × Fin m) : H × Fin m × Fin m := (y.1, lam t m y.1 y.2, ⟨0, y.2.pos⟩)

end Defs

section Lemmas

variable {α a b : H → H} {t : H → Bool} (h : IsBase α a b t) (m : ℕ)

include h

theorem a_a_b (d : H) : a (a (b d)) = b d := h.a_a (b d)

theorem b_a_b (d : H) : b (a (b d)) = a d := by rw [h.a_b, h.b_b]

theorem ab_ab (d : H) : a (b (a (b d))) = d := by rw [b_a_b h, h.a_a]

theorem ab_ne (d : H) : a (b d) ≠ d := fun e => h.a_ne_b d (by rw [← e, h.a_a, e])

theorem t_ab (d : H) : t (a (b d)) = t d := by rw [h.t_a, h.t_b, Bool.not_not]

theorem flip_flip (d : H) (r : Fin m) : flip α t m (α d) (flip α t m d r) = r := by
  unfold flip
  rw [h.α_α]
  by_cases e : t d = t (α d)
  · rw [if_pos e, if_pos e.symm, Fin.rev_rev]
  · rw [if_neg e, if_neg fun e' => e e'.symm]

omit h in
theorem lam_lam (d : H) (r : Fin m) : lam t m d (lam t m d r) = r := by
  unfold lam
  cases t d <;> simp

/-- The number of the parallel copy does not change along an arc followed by an `a`-arc. -/
theorem lam_flip (d : H) (r : Fin m) : lam t m (a (α d)) (flip α t m d r) = lam t m d r := by
  unfold lam flip
  rw [h.t_a]
  cases t d <;> cases t (α d) <;> simp

theorem edge_edge (x : H × Fin m × Fin m) : edge α a b t m (edge α a b t m x) = x := by
  obtain ⟨d, r, s⟩ := x
  by_cases hs : (s : ℕ) = 0
  · have e1 : edge α a b t m (d, r, s) = (α d, flip α t m d r, s) := dif_pos hs
    rw [e1]
    have e2 : edge α a b t m (α d, flip α t m d r, s) =
        (α (α d), flip α t m (α d) (flip α t m d r), s) := dif_pos hs
    rw [e2, h.α_α, flip_flip h]
  · have e1 : edge α a b t m (d, r, s) =
        (a (b d), r.rev, ⟨m - s, Nat.sub_lt s.pos (Nat.pos_of_ne_zero hs)⟩) := dif_neg hs
    rw [e1]
    have hs' : ((⟨m - s, Nat.sub_lt s.pos (Nat.pos_of_ne_zero hs)⟩ : Fin m) : ℕ) ≠ 0 := by
      have := s.isLt
      simp only
      omega
    have e2 : edge α a b t m (a (b d), r.rev, ⟨m - s, Nat.sub_lt s.pos (Nat.pos_of_ne_zero hs)⟩) =
        (a (b (a (b d))), r.rev.rev, ⟨m - (m - s), Nat.sub_lt s.pos (Nat.pos_of_ne_zero hs')⟩) :=
      dif_neg hs'
    rw [e2, ab_ab h, Fin.rev_rev]
    refine Prod.ext rfl (Prod.ext rfl (Fin.ext ?_))
    have := s.isLt
    simp only
    omega

theorem edge_ne (x : H × Fin m × Fin m) : edge α a b t m x ≠ x := by
  obtain ⟨d, r, s⟩ := x
  by_cases hs : (s : ℕ) = 0
  · have e1 : edge α a b t m (d, r, s) = (α d, flip α t m d r, s) := dif_pos hs
    rw [e1]
    intro e
    exact h.α_ne d (congrArg Prod.fst e)
  · have e1 : edge α a b t m (d, r, s) =
        (a (b d), r.rev, ⟨m - s, Nat.sub_lt s.pos (Nat.pos_of_ne_zero hs)⟩) := dif_neg hs
    rw [e1]
    intro e
    exact ab_ne h d (congrArg Prod.fst e)

theorem pairA_pairA (x : H × Fin m × Fin m) : pairA a m (pairA a m x) = x := by
  obtain ⟨d, r, s⟩ := x
  simp [pairA, h.a_a]

theorem pairA_ne (x : H × Fin m × Fin m) : pairA a m x ≠ x := fun e =>
  h.a_ne x.1 (congrArg Prod.fst e)

theorem pairB_pairB (x : H × Fin m × Fin m) : pairB b m (pairB b m x) = x := by
  obtain ⟨d, r, s⟩ := x
  simp [pairB, h.b_b]

theorem pairB_ne (x : H × Fin m × Fin m) : pairB b m x ≠ x := fun e =>
  h.b_ne x.1 (congrArg Prod.fst e)

theorem pairA_pairB (x : H × Fin m × Fin m) :
    pairA a m (pairB b m x) = pairB b m (pairA a m x) := by
  obtain ⟨d, r, s⟩ := x
  simp [pairA, pairB, h.a_b]

theorem pairA_ne_pairB (x : H × Fin m × Fin m) : pairA a m x ≠ pairB b m x := fun e =>
  h.a_ne_b x.1 (congrArg Prod.fst e)

/-- The passage straight across a crossing is an involution of the darts of the cable. -/
theorem pairA_pairB_pairA_pairB (x : H × Fin m × Fin m) :
    pairA a m (pairB b m (pairA a m (pairB b m x))) = x := by
  rw [pairA_pairB h, pairA_pairA h, pairB_pairB h]

end Lemmas

section Dynamics

variable {α a b : H → H} {t : H → Bool} (h : IsBase α a b t) (m : ℕ)

/-- The arcs of the cable, as a permutation of its darts. -/
def edgePerm : Perm (H × Fin m × Fin m) :=
  Function.Involutive.toPerm (edge α a b t m) (edge_edge h m)

/-- The smoothing of the cable by `a`, as a permutation of its darts. -/
def pairAPerm : Perm (H × Fin m × Fin m) :=
  Function.Involutive.toPerm (pairA a m) (pairA_pairA h m)

/-- The smoothing of the cable by `b`, as a permutation of its darts. -/
def pairBPerm : Perm (H × Fin m × Fin m) :=
  Function.Involutive.toPerm (pairB b m) (pairB_pairB h m)

/-- The arcs of the base diagram, as a permutation of its darts. -/
def baseEdgePerm : Perm H := Function.Involutive.toPerm α h.α_α

/-- The smoothing of the base diagram by `a`, as a permutation of its darts. -/
def baseAPerm : Perm H := Function.Involutive.toPerm a h.a_a

/-- One step along a curve of the smoothing of the cable by `a`: an arc, then an `a`-arc. -/
def stepPerm : Perm (H × Fin m × Fin m) := pairAPerm h m * edgePerm h m

/-- One step along a curve of the smoothing of the base diagram by `a`. -/
def baseStepPerm : Perm H := baseAPerm h * baseEdgePerm h

theorem stepPerm_apply (x : H × Fin m × Fin m) :
    stepPerm h m x = pairA a m (edge α a b t m x) := rfl

theorem baseStepPerm_apply (d : H) : baseStepPerm h d = a (α d) := rfl

/-- A step from the side of a grid crosses to the next grid and turns along the `a`-arc. -/
theorem stepPerm_of_eq_zero (d : H) (r s : Fin m) (hs : (s : ℕ) = 0) :
    stepPerm h m (d, r, s) = (a (α d), s, flip α t m d r) := by
  rw [stepPerm_apply]
  have e1 : edge α a b t m (d, r, s) = (α d, flip α t m d r, s) := dif_pos hs
  rw [e1]
  rfl

/-- A step from inside a grid. -/
theorem stepPerm_of_ne_zero (d : H) (r s : Fin m) (hs : (s : ℕ) ≠ 0) :
    stepPerm h m (d, r, s) =
      (b d, ⟨m - s, Nat.sub_lt s.pos (Nat.pos_of_ne_zero hs)⟩, r.rev) := by
  rw [stepPerm_apply]
  have e1 : edge α a b t m (d, r, s) =
      (a (b d), r.rev, ⟨m - s, Nat.sub_lt s.pos (Nat.pos_of_ne_zero hs)⟩) := dif_neg hs
  rw [e1]
  show (a (a (b d)), _, _) = _
  rw [a_a_b h]

/-- Two steps inside a grid move one row further and one column back. -/
theorem stepPerm_stepPerm (d : H) (r s : Fin m) (hs : (s : ℕ) ≠ 0) (hrs : (r : ℕ) + s < m) :
    stepPerm h m (stepPerm h m (d, r, s)) =
      (d, ⟨r + 1, by omega⟩, ⟨s - 1, by omega⟩) := by
  rw [stepPerm_of_ne_zero h m d r s hs]
  have hr : ((r.rev : Fin m) : ℕ) ≠ 0 := by
    rw [Fin.val_rev]
    omega
  rw [stepPerm_of_ne_zero h m _ _ _ hr, h.b_b]
  refine Prod.ext rfl (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
  · simp only [Fin.val_rev]
    omega
  · simp only [Fin.val_rev]
    omega

/-- From a dart whose row and column numbers add up to less than `m`, the curve reaches the side
of the grid in row `r + s`. -/
theorem stepPerm_pow (d : H) : ∀ (n : ℕ) (r s : Fin m) (_ : (s : ℕ) = n) (hrs : (r : ℕ) + s < m),
    (stepPerm h m ^ (2 * n)) (d, r, s) = (d, ⟨r + s, hrs⟩, ⟨0, s.pos⟩) := by
  intro n
  induction n with
  | zero =>
    intro r s hs hrs
    simp only [Nat.mul_zero, pow_zero, Perm.one_apply]
    refine Prod.ext rfl (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
    · simp only
      omega
    · simp only
      omega
  | succ n ih =>
    intro r s hs hrs
    have hs0 : (s : ℕ) ≠ 0 := by omega
    have e : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
    rw [e, pow_succ, pow_succ, Perm.mul_apply, Perm.mul_apply,
      stepPerm_stepPerm h m d r s hs0 hrs]
    rw [ih ⟨r + 1, by omega⟩ ⟨s - 1, by omega⟩ (by simp only; omega) (by simp only; omega)]
    refine Prod.ext rfl (Prod.ext (Fin.ext ?_) rfl)
    simp only
    omega

theorem sameCycle_side (d : H) (r s : Fin m) (hrs : (r : ℕ) + s < m) :
    (stepPerm h m).SameCycle (d, r, s) (d, ⟨r + s, hrs⟩, ⟨0, s.pos⟩) :=
  ⟨(2 * (s : ℕ) : ℕ), by rw [zpow_natCast]; exact stepPerm_pow h m d s r s rfl hrs⟩

/-- The step of the cable followed through `phi`: either the curve and the copy are unchanged, or
one step is made on the base diagram with the same copy. -/
theorem phi_stepPerm (x : H × Fin m × Fin m) :
    phi b t m (stepPerm h m x) = phi b t m x ∨
      phi b t m (stepPerm h m x) = ((baseStepPerm h) (phi b t m x).1, (phi b t m x).2) := by
  obtain ⟨d, r, s⟩ := x
  by_cases hs : (s : ℕ) = 0
  · right
    rw [stepPerm_of_eq_zero h m d r s hs]
    have h1 : ((s : ℕ) + (flip α t m d r : ℕ) < m) := by
      have := (flip α t m d r).isLt
      omega
    have h2 : (r : ℕ) + s < m := by
      have := r.isLt
      omega
    have e1 : phi b t m (a (α d), s, flip α t m d r) =
        (a (α d), lam t m (a (α d)) ⟨s + flip α t m d r, h1⟩) := dif_pos h1
    have e2 : phi b t m (d, r, s) = (d, lam t m d ⟨r + s, h2⟩) := dif_pos h2
    rw [e1, e2, baseStepPerm_apply]
    have e3 : (⟨s + flip α t m d r, h1⟩ : Fin m) = flip α t m d r := Fin.ext (by simp only; omega)
    have e4 : (⟨r + s, h2⟩ : Fin m) = r := Fin.ext (by simp only; omega)
    rw [e3, e4, lam_flip h]
  · left
    rw [stepPerm_of_ne_zero h m d r s hs]
    by_cases hrs : (r : ℕ) + s < m
    · have h1 : ¬ ((m - (s : ℕ)) + (r.rev : ℕ) < m) := by
        rw [Fin.val_rev]
        omega
      have e1 : phi b t m (b d, ⟨m - s, Nat.sub_lt s.pos (Nat.pos_of_ne_zero hs)⟩, r.rev) =
          (b (b d), lam t m (b (b d)) ⟨2 * m - 1 - (m - s) - r.rev, by omega⟩) := dif_neg h1
      have e2 : phi b t m (d, r, s) = (d, lam t m d ⟨r + s, hrs⟩) := dif_pos hrs
      rw [e1, e2]
      have e3 : (⟨2 * m - 1 - (m - s) - r.rev, by omega⟩ : Fin m) = ⟨r + s, hrs⟩ :=
        Fin.ext (by simp only [Fin.val_rev]; omega)
      rw [e3, h.b_b]
    · have h1 : (m - (s : ℕ)) + (r.rev : ℕ) < m := by
        rw [Fin.val_rev]
        have := r.isLt
        omega
      have e1 : phi b t m (b d, ⟨m - s, Nat.sub_lt s.pos (Nat.pos_of_ne_zero hs)⟩, r.rev) =
          (b d, lam t m (b d) ⟨(m - s) + r.rev, h1⟩) := dif_pos h1
      have e2 : phi b t m (d, r, s) =
          (b d, lam t m (b d) ⟨2 * m - 1 - r - s, by omega⟩) := dif_neg hrs
      rw [e1, e2]
      have e3 : (⟨(m - s) + r.rev, h1⟩ : Fin m) = ⟨2 * m - 1 - r - s, by omega⟩ :=
        Fin.ext (by simp only [Fin.val_rev]; have := r.isLt; omega)
      rw [e3]

theorem phi_iota (y : H × Fin m) : phi b t m (iota t m y) = y := by
  obtain ⟨d, j⟩ := y
  have h1 : ((lam t m d j : Fin m) : ℕ) + ((⟨0, j.pos⟩ : Fin m) : ℕ) < m := by
    have := (lam t m d j).isLt
    simp only
    omega
  have e1 : phi b t m (d, lam t m d j, ⟨0, j.pos⟩) =
      (d, lam t m d ⟨(lam t m d j : ℕ) + ((⟨0, j.pos⟩ : Fin m) : ℕ), h1⟩) := dif_pos h1
  show phi b t m (d, lam t m d j, ⟨0, j.pos⟩) = (d, j)
  rw [e1]
  have e2 : (⟨(lam t m d j : ℕ) + ((⟨0, j.pos⟩ : Fin m) : ℕ), h1⟩ : Fin m) = lam t m d j :=
    Fin.ext (by simp only; omega)
  rw [e2, lam_lam]

/-- Every dart of the cable lies on the curve through the side dart given by `phi`. -/
theorem sameCycle_iota_phi (x : H × Fin m × Fin m) :
    (stepPerm h m).SameCycle x (iota t m (phi b t m x)) := by
  obtain ⟨d, r, s⟩ := x
  by_cases hrs : (r : ℕ) + s < m
  · have e2 : phi b t m (d, r, s) = (d, lam t m d ⟨r + s, hrs⟩) := dif_pos hrs
    rw [e2]
    show (stepPerm h m).SameCycle (d, r, s) (d, lam t m d (lam t m d ⟨r + s, hrs⟩), ⟨0, _⟩)
    rw [lam_lam]
    exact sameCycle_side h m d r s hrs
  · have e2 : phi b t m (d, r, s) =
        (b d, lam t m (b d) ⟨2 * m - 1 - r - s, by omega⟩) := dif_neg hrs
    rw [e2]
    show (stepPerm h m).SameCycle (d, r, s)
      (b d, lam t m (b d) (lam t m (b d) ⟨2 * m - 1 - r - s, _⟩), ⟨0, _⟩)
    rw [lam_lam]
    have hs : (s : ℕ) ≠ 0 := by
      have := r.isLt
      omega
    have h1 : (stepPerm h m).SameCycle (d, r, s) (stepPerm h m (d, r, s)) :=
      ⟨1, by rw [zpow_one]⟩
    refine h1.trans ?_
    rw [stepPerm_of_ne_zero h m d r s hs]
    have h2 : (m - (s : ℕ)) + (r.rev : ℕ) < m := by
      rw [Fin.val_rev]
      have := r.isLt
      omega
    have h3 := sameCycle_side h m (b d) ⟨m - s, Nat.sub_lt s.pos (Nat.pos_of_ne_zero hs)⟩ r.rev h2
    have e3 : (⟨((⟨m - s, Nat.sub_lt s.pos (Nat.pos_of_ne_zero hs)⟩ : Fin m) : ℕ) + r.rev, h2⟩ :
        Fin m) = ⟨2 * m - 1 - r - s, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_rev]; have := r.isLt; omega)
    rw [e3] at h3
    exact h3

/-- One step on the base diagram, with the copy unchanged, is followed by the cable. -/
theorem sameCycle_iota_step (y : H × Fin m) :
    (stepPerm h m).SameCycle (iota t m y) (iota t m ((baseStepPerm h) y.1, y.2)) := by
  obtain ⟨d, j⟩ := y
  have h1 : (stepPerm h m).SameCycle (iota t m (d, j)) (stepPerm h m (iota t m (d, j))) :=
    ⟨1, by rw [zpow_one]⟩
  refine h1.trans ?_
  show (stepPerm h m).SameCycle (stepPerm h m (d, lam t m d j, ⟨0, j.pos⟩))
    (a (α d), lam t m (a (α d)) j, ⟨0, j.pos⟩)
  rw [stepPerm_of_eq_zero h m d (lam t m d j) ⟨0, j.pos⟩ rfl]
  have h2 : ((⟨0, j.pos⟩ : Fin m) : ℕ) + (flip α t m d (lam t m d j) : ℕ) < m := by
    have := (flip α t m d (lam t m d j)).isLt
    simp only
    omega
  have h3 := sameCycle_side h m (a (α d)) ⟨0, j.pos⟩ (flip α t m d (lam t m d j)) h2
  have e3 : (⟨((⟨0, j.pos⟩ : Fin m) : ℕ) + (flip α t m d (lam t m d j) : ℕ), h2⟩ : Fin m) =
      lam t m (a (α d)) j := by
    have e4 : (⟨((⟨0, j.pos⟩ : Fin m) : ℕ) + (flip α t m d (lam t m d j) : ℕ), h2⟩ : Fin m) =
        flip α t m d (lam t m d j) := Fin.ext (by simp only; omega)
    rw [e4]
    have e5 := lam_flip h m d (lam t m d j)
    rw [lam_lam] at e5
    calc flip α t m d (lam t m d j)
        = lam t m (a (α d)) (lam t m (a (α d)) (flip α t m d (lam t m d j))) :=
          (lam_lam m (a (α d)) _).symm
      _ = lam t m (a (α d)) j := by rw [e5]
  rw [e3] at h3
  exact h3

/-- **Curves of the cable.**  Two darts of the cable lie on the same oriented curve of its
smoothing by `a` exactly when `phi` assigns them the same copy of the same oriented curve of the
base diagram. -/
theorem sameCycle_iff (x x' : H × Fin m × Fin m) :
    (stepPerm h m).SameCycle x x' ↔
      (baseStepPerm h).SameCycle (phi b t m x).1 (phi b t m x').1 ∧
        (phi b t m x).2 = (phi b t m x').2 := by
  rw [← Perm.sameCycle_prodCongr_refl]
  refine Perm.sameCycle_iff_of_semiconj (stepPerm h m)
    ((baseStepPerm h).prodCongr (Equiv.refl (Fin m))) (phi b t m) (iota t m) ?_ ?_ ?_ x x'
  · intro x
    rcases phi_stepPerm h m x with e | e
    · rw [e]
    · rw [e]
      exact ⟨1, by rw [zpow_one]; rfl⟩
  · intro y
    exact sameCycle_iota_step h m y
  · intro x
    exact sameCycle_iota_phi h m x

/-- **The number of curves of the cable.**  The smoothing of the `m`-th cable by `a` has `m`
oriented curves for every oriented curve of the smoothing of the base diagram by `a`. -/
theorem card_cycles [Finite H] :
    Nat.card (Quotient (Perm.SameCycle.setoid (stepPerm h m))) =
      Nat.card (Quotient (Perm.SameCycle.setoid (baseStepPerm h))) * m := by
  have key := Perm.card_cycles_eq_of_semiconj (stepPerm h m)
    ((baseStepPerm h).prodCongr (Equiv.refl (Fin m))) (phi b t m) (iota t m) ?_ ?_ ?_ ?_
  · rw [key, Perm.card_cycles_prodCongr_refl, Nat.card_eq_fintype_card (α := Fin m),
      Fintype.card_fin]
  · intro x
    rcases phi_stepPerm h m x with e | e
    · rw [e]
    · rw [e]
      exact ⟨1, by rw [zpow_one]; rfl⟩
  · intro y
    exact sameCycle_iota_step h m y
  · intro y
    rw [phi_iota]
  · intro x
    exact sameCycle_iota_phi h m x

end Dynamics

end Cable

end StateCircles
