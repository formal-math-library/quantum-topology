/-
The twist of the two alternations of a grid diagram.
-/
import Canon.Lemmas.Grid.Diagram
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.GridRim
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The tilt of a grid diagram

In a column with decorations at rows `a < b` the tilt is `1` if only the arc at `a` goes right,
`-1` if only the arc at `b` does, and `0` otherwise.  A surface which stops at each vertex within
one turn twists round the knot by the writhe plus the tilts of the columns at which it passes
through the last level.  Here the latter sum is half of all tilts, for either alternation; the
total tilt is at most the grid number less twice the number of cap rows, and has its parity.  So a
drawing with many caps needs few stabilisations to lose its twist.

Vertical segments lie over horizontal ones and run from `X` to `O`.

## Main definitions

* `LowDimensionalTopology.GridTilt.writhe`, `tilt`, `doubleTwist`, `caps`.

## Main results

* `LowDimensionalTopology.GridTilt.abs_tilt_le`, `even_tilt_sub`, `abs_doubleTwist_le`.
* `LowDimensionalTopology.GridTilt.two_mul_sum_wrapped_eq`: both alternations have the same twist.
-/

open Finset Grid

namespace LowDimensionalTopology.GridTilt

variable {n : ℕ} (G : Diagram n)

/-- `1` if the `O` is the lower decoration of its column, `-1` if it is the upper one. -/
def endSign (s : Fin n) : ℤ := if G.O s < G.X s then 1 else -1

/-- The crossings: a column and the `O` column of a row whose segment crosses it. -/
def crossings : Finset (Fin n × Fin n) :=
  univ.filter fun p => min p.2 (G.next p.2) < p.1 ∧ p.1 < max p.2 (G.next p.2) ∧
    min (G.O p.1) (G.X p.1) < G.O p.2 ∧ G.O p.2 < max (G.O p.1) (G.X p.1)

/-- The writhe of the picture with vertical segments over horizontal ones. -/
def writhe : ℤ :=
  ∑ p ∈ crossings G, if p.2 < G.next p.2 then endSign G p.1 else -endSign G p.1

/-- The arc at the lower decoration goes right, less the same for the upper one. -/
def columnTilt (s : Fin n) : ℤ :=
  endSign G s * ((if s < G.next s then 1 else 0) - if s < G.next.symm s then 1 else 0)

/-- The sum of the tilts of the columns. -/
def tilt : ℤ := ∑ s, columnTilt G s

/-- Twice the twist of an alternation. -/
def doubleTwist : ℤ := 2 * writhe G + tilt G

/-- The rows, named by the column of their `O`, with both decorations on top of their columns. -/
def caps : Finset (Fin n) :=
  univ.filter fun s => G.X s < G.O s ∧ G.O (G.next s) < G.X (G.next s)

/-- The writhe is at most the number of crossings. -/
theorem abs_writhe_le : |writhe G| ≤ (crossings G).card := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [card_eq_sum_ones, Nat.cast_sum]
  refine sum_le_sum fun p _ => ?_
  unfold endSign
  split_ifs <;> simp

/-- A sum over the columns does not change on going on along the link. -/
private theorem sum_next (f : Fin n → ℤ) : ∑ s, f (G.next s) = ∑ s, f s :=
  Equiv.sum_comp G.next f

/-- The tilt, counted along the rows. -/
theorem two_mul_tilt : 2 * tilt G = ∑ s, (if s < G.next s then (1 : ℤ) else -1) *
    (endSign G s + endSign G (G.next s)) := by
  have key : ∀ s, (if s < G.next s then (1 : ℤ) else -1) * (endSign G s + endSign G (G.next s)) =
      2 * (endSign G s * if s < G.next s then 1 else 0) -
        2 * (endSign G (G.next s) * if G.next s < s then 1 else 0) +
          (endSign G (G.next s) - endSign G s) := fun s => by
    rcases (G.next_ne s).lt_or_gt with h | h <;> simp [h, h.not_gt] <;> ring
  simp only [key, sum_add_distrib, sum_sub_distrib, sum_next G (endSign G), sub_self, add_zero,
    ← mul_sum]
  rw [← mul_sub, tilt]
  simp only [columnTilt, mul_sub, sum_sub_distrib]
  congr 2
  exact (sum_next G fun s => endSign G s * if s < G.next.symm s then 1 else 0).symm.trans (by simp)

/-- There are as many rows with both decorations at the bottom of their columns as caps. -/
theorem card_cups : (univ.filter fun s : Fin n => endSign G s = 1 ∧ endSign G (G.next s) = -1).card
    = (caps G).card := by
  have h : ∑ s, (endSign G s - endSign G (G.next s)) = 0 := by
    rw [sum_sub_distrib, sum_next, sub_self]
  have key : ∀ s, endSign G s - endSign G (G.next s) =
      2 * (if endSign G s = 1 ∧ endSign G (G.next s) = -1 then 1 else 0) -
        2 * (if G.X s < G.O s ∧ G.O (G.next s) < G.X (G.next s) then 1 else 0) := fun s => by
    rcases (G.O_ne_X s).lt_or_gt with h | h <;>
      rcases (G.O_ne_X (G.next s)).lt_or_gt with h' | h' <;>
      simp [endSign, h, h', h.not_gt, h'.not_gt]
  simp only [key, sum_sub_distrib, ← mul_sum, sum_boole] at h
  simp only [caps]
  omega

/-- The tilt is at most the number of rows less twice the number of caps. -/
theorem abs_tilt_le : |tilt G| + 2 * (caps G).card ≤ n := by
  have h : |2 * tilt G| ≤ ∑ s, (2 - 2 * (if G.X s < G.O s ∧ G.O (G.next s) < G.X (G.next s) then
      (1 : ℤ) else 0) - 2 * if endSign G s = 1 ∧ endSign G (G.next s) = -1 then 1 else 0) := by
    rw [two_mul_tilt]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
    rcases (G.O_ne_X s).lt_or_gt with h | h <;>
      rcases (G.O_ne_X (G.next s)).lt_or_gt with h' | h' <;> split_ifs <;>
      simp_all [endSign, h.not_gt, h'.not_gt]
  simp only [sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  rw [card_cups, abs_mul, abs_two, show caps G = univ.filter fun s : Fin n =>
    G.X s < G.O s ∧ G.O (G.next s) < G.X (G.next s) from rfl] at h
  rw [show caps G = univ.filter fun s : Fin n =>
    G.X s < G.O s ∧ G.O (G.next s) < G.X (G.next s) from rfl]
  omega

/-- The tilt has the parity of the grid number. -/
theorem even_tilt_sub : Even (tilt G - n) := by
  have h : ∀ s, Even (columnTilt G s - (if s < G.next s then 1 else 0) +
      if s < G.next.symm s then 1 else 0) := fun s => by
    unfold columnTilt endSign
    split_ifs <;> decide
  have hsum := even_sum (s := univ) _ fun s _ => h s
  have key : ∀ s, (if s < G.next s then (1 : ℤ) else 0) + (if G.next s < s then 1 else 0) = 1 :=
    fun s => by rcases (G.next_ne s).lt_or_gt with h | h <;> simp [h, h.not_gt]
  have hn := sum_congr (s₁ := (univ : Finset (Fin n))) rfl fun s _ => key s
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hn
  simp only [sum_add_distrib, sum_sub_distrib] at hsum
  rw [← sum_next G fun s => if s < G.next.symm s then (1 : ℤ) else 0] at hsum
  simp only [Equiv.symm_apply_apply] at hsum
  rw [Int.even_iff] at hsum ⊢
  unfold tilt
  omega

/-- The double twist has the parity of the grid number. -/
theorem even_doubleTwist_sub : Even (doubleTwist G - n) := by
  rw [doubleTwist, add_sub_assoc]
  exact (even_two_mul _).add (even_tilt_sub G)

/-- The stabilisations that a diagram needs to lose its twist are few when it has many caps. -/
theorem abs_doubleTwist_le :
    |doubleTwist G| + 2 * (caps G).card ≤ 2 * (crossings G).card + n := by
  have h := abs_add_le (2 * writhe G) (tilt G)
  rw [abs_mul, abs_two] at h
  have := abs_writhe_le G
  have := abs_tilt_le G
  simp only [doubleTwist]
  omega

/-- In an alternation, `startAtO` says whether the surface starts at the `O` of a column; the
tilts of the columns where it starts at the upper decoration are half of all tilts. -/
theorem two_mul_sum_upper_start_eq (startAtO : Fin n → Bool)
    (h : ∀ s, startAtO (G.next s) = !startAtO s) :
    2 * ∑ s with (if startAtO s then G.X s < G.O s else G.O s < G.X s), columnTilt G s =
      tilt G := by
  set ε : Fin n → ℤ := fun s => if startAtO s then -1 else 1 with hε
  have key : ∀ s, 2 * (if (if startAtO s then G.X s < G.O s else G.O s < G.X s) then
      columnTilt G s else 0) - columnTilt G s =
      ε s * (if s < G.next s then 1 else 0) - ε s * (if s < G.next.symm s then 1 else 0) :=
      fun s => by
    rcases (G.O_ne_X s).lt_or_gt with h | h <;> cases hb : startAtO s <;>
      simp [hε, hb, columnTilt, endSign, h, h.not_gt] <;> split_ifs <;> omega
  have hback : ∀ s, ε (G.next s) = -ε s := fun s => by
    cases hb : startAtO s <;> simp [hε, h, hb]
  have hzero : ∑ s, ε s = 0 := by
    have := sum_next G ε
    simp only [hback, sum_neg_distrib] at this
    omega
  have hsum := sum_congr (s₁ := (univ : Finset (Fin n))) rfl fun s _ => key s
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← sum_filter,
    ← sum_next G fun s => ε s * if s < G.next.symm s then (1 : ℤ) else 0, ← sum_sub_distrib] at hsum
  have hone : ∀ s, ε s * (if s < G.next s then 1 else 0) -
      ε (G.next s) * (if G.next s < G.next.symm (G.next s) then 1 else 0) = ε s := fun s => by
    rw [Equiv.symm_apply_apply, hback]
    rcases (G.next_ne s).lt_or_gt with h | h <;> simp [h, h.not_gt]
  rw [sum_congr rfl fun s _ => hone s, hzero] at hsum
  unfold tilt
  omega

/-- **Both alternations have the same twist.**  On a rim of the diagram the tilts of the columns at
which the surface passes through the last level are half of all tilts. -/
theorem two_mul_sum_wrapped_eq {R : Matching.Rim n} (hR : R.IsRimOf G) :
    2 * ∑ s with (R.hi s : ZMod n).val < (R.lo s : ZMod n).val, columnTilt G s = tilt G := by
  have hval : ∀ r : Fin n, ((r.val : ℕ) : ZMod n).val = r.val := fun r =>
    ZMod.val_natCast_of_lt r.isLt
  have hinj : ∀ {a b : Fin n}, ((a.val : ℕ) : ZMod n) = ((b.val : ℕ) : ZMod n) → a = b :=
    fun h => Matching.Rim.natCast_val_injective h
  convert two_mul_sum_upper_start_eq G
    (fun s => decide ((R.lo s : ZMod n) = ((G.O s).val : ℕ))) (fun s => ?_) using 4
  · rename_i s _
    rcases hR.rows s with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · simp [h₁, h₂, hval]
    · have hne : ((G.X s).val : ZMod n) ≠ ((G.O s).val : ℕ) := fun e => G.O_ne_X s (hinj e).symm
      simp [h₁, h₂, hval, hne]
  · rw [Bool.eq_not, Ne, decide_eq_decide]
    have hX : G.X (G.next s) = G.O s := by simp [Diagram.next_apply]
    intro hiff
    rcases hR.rows (G.next s) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [hX] at h₂
      exact R.lo_ne_hi s (G.next s) ((hiff.1 h₁).trans h₂.symm)
    · rw [hX] at h₁
      rcases hR.rows s with ⟨h₃, -⟩ | ⟨-, h₄⟩
      · exact G.O_ne_X (G.next s) (hinj ((hiff.2 h₃).symm.trans (h₁.trans (by rw [hX]))))
      · exact R.lo_ne_hi (G.next s) s (h₁.trans h₄.symm)

end LowDimensionalTopology.GridTilt
