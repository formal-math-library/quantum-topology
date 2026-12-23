/-
The numbers of positive and negative crossings of an oriented tangle diagram code with a crossing
added at two neighbouring bottom end points.
-/
import Canon.Lemmas.Tangle.ClosureCode
import Canon.Lemmas.Tangle.Raw.KauffmanBracket
import Mathlib.Data.Fintype.Fin

/-!
# The orientation counts of a diagram with one more crossing

The diagram `D.swap k hk front` has the crossings of `D` and one more, the last one, placed
between the strands that end at the bottom end points `k` and `k + 1`.  For the orientation
`o.swap k hk front` the old crossings keep their type, and the new crossing is counted by `x`
exactly when `front` equals the truth value of "the end points `k` and `k + 1` of `D` have the
same direction", and by `y` otherwise.

## Main results

* `TangleB.RawPD.Orientation.swap_out_end`: the directions of the end points of the new diagram.
* `TangleB.RawPD.xCount_swap`, `TangleB.RawPD.yCount_swap`: the counts `x` and `y` of the new
  diagram.
-/

namespace TangleB

namespace RawPD

variable {a b : ℕ}

/-- The direction of every end point of the diagram with a crossing added at the bottom end points
`k` and `k + 1`: these two exchange their directions, the others keep theirs. -/
theorem Orientation.swap_out_end {D : RawPD a b} (o : D.Orientation) (k : ℕ) (hk : k + 1 < a)
    (front : Bool) (p : Fin a ⊕ Fin b) :
    (o.swap k hk front).out (Sum.inr p) =
      o.out (Sum.inr (Equiv.swap (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩) (Sum.inl ⟨k + 1, hk⟩) p)) := by
  by_cases h0 : p = Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩
  · rw [h0, Equiv.swap_apply_left, Orientation.swap_out_left]
  by_cases h1 : p = Sum.inl ⟨k + 1, hk⟩
  · rw [h1, Equiv.swap_apply_right, Orientation.swap_out_right]
  rw [Equiv.swap_apply_of_ne_of_ne h0 h1, Orientation.swap_out_inr o k hk front p h0 h1]

/-- A resolution of the diagram with one more crossing joins the ends at an old crossing as the
resolution of `D` with the same choices does. -/
theorem swap_smooth_castSucc (D : RawPD a b) (k : ℕ) (hk : k + 1 < a) (front : Bool)
    (s' : (D.swap k hk front).State) (s : D.State) (h : ∀ c : D.Crossing, s' c.castSucc = s c)
    (x : D.Crossing × ZMod 4) :
    (D.swap k hk front).smooth s' (x.1.castSucc, x.2) =
      ((D.smooth s x).1.castSucc, (D.smooth s x).2) := by
  unfold smooth isOver
  rw [swap_oddOver_castSucc, h]
  by_cases hx : (decide (x.2 = 1 ∨ x.2 = 3) == D.oddOver x.1) = s x.1
  · rw [if_pos hx, if_pos hx]
    rfl
  · rw [if_neg hx, if_neg hx]
    rfl

/-- A resolution of the diagram with one more crossing at the new crossing: an end is joined to
the next one counterclockwise or clockwise according to the strand in front. -/
theorem swap_smooth_last (D : RawPD a b) (k : ℕ) (hk : k + 1 < a) (front : Bool)
    (s : (D.swap k hk front).State) (i : ZMod 4) :
    (D.swap k hk front).smooth s (Fin.last D.numCrossings, i) =
      (Fin.last D.numCrossings,
        if (decide (i = 1 ∨ i = 3) == front) = s (Fin.last D.numCrossings) then i + 1
        else i - 1) := by
  simp only [smooth, isOver, swap_oddOver_last]
  split_ifs <;> rfl

/-- The directions of the four ends at the new crossing. -/
theorem Orientation.swap_out_last {D : RawPD a b} (o : D.Orientation) (k : ℕ) (hk : k + 1 < a)
    (front : Bool) (i : ZMod 4) :
    (o.swap k hk front).out (Sum.inl (Fin.last D.numCrossings, i)) =
      if i = 0 then !o.out (Sum.inr (Sum.inl ⟨k + 1, hk⟩))
      else if i = 1 then !o.out (Sum.inr (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩))
      else if i = 2 then o.out (Sum.inr (Sum.inl ⟨k + 1, hk⟩))
      else o.out (Sum.inr (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩)) := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
  rcases hi with rfl | rfl | rfl | rfl
  · rw [Orientation.swap_out_last_zero, if_pos rfl]
  · rw [Orientation.swap_out_last_one, if_neg (by decide), if_pos rfl]
  · rw [Orientation.swap_out_last_two, if_neg (by decide), if_neg (by decide), if_pos rfl]
  · rw [Orientation.swap_out_last_three, if_neg (by decide), if_neg (by decide),
      if_neg (by decide)]

/-- The number of elements of `Fin (n + 1)` with a property: those below the last one, and the
last one. -/
theorem card_filter_univ_castSucc {n : ℕ} (P : Fin (n + 1) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter fun c : Fin n => P c.castSucc).card + if P (Fin.last n) then 1 else 0 := by
  rw [Fin.univ_castSuccEmb, Finset.filter_cons, apply_ite Finset.card, Finset.card_cons,
    Finset.filter_map, Finset.card_map]
  split_ifs <;> rfl

/-- At an old crossing, a resolution of the diagram with one more crossing respects the
orientation exactly when the same resolution of `D` does. -/
theorem Orientation.swap_out_smooth_castSucc {D : RawPD a b} (o : D.Orientation) (k : ℕ)
    (hk : k + 1 < a) (front r : Bool) (c : D.Crossing) :
    (∀ i : ZMod 4,
        (o.swap k hk front).out
            (Sum.inl ((D.swap k hk front).smooth (fun _ => r) (c.castSucc, i))) =
          !(o.swap k hk front).out (Sum.inl (c.castSucc, i))) ↔
      ∀ i : ZMod 4, o.out (Sum.inl (D.smooth (fun _ => r) (c, i))) = !o.out (Sum.inl (c, i)) := by
  refine forall_congr' fun i => ?_
  have h1 : (D.swap k hk front).smooth (fun _ => r) (c.castSucc, i) =
      ((D.smooth (fun _ => r) (c, i)).1.castSucc, (D.smooth (fun _ => r) (c, i)).2) :=
    swap_smooth_castSucc D k hk front (fun _ => r) (fun _ => r) (fun _ => rfl) (c, i)
  exact Eq.congr
    ((congrArg (fun y => (o.swap k hk front).out (Sum.inl y)) h1).trans
      (Orientation.swap_out_castSucc o k hk front (D.smooth (fun _ => r) (c, i))))
    (congrArg not (Orientation.swap_out_castSucc o k hk front (c, i)))

/-- At the new crossing, the resolution `r` respects the orientation exactly when `r` tells
whether `front` agrees with "the end points `k` and `k + 1` of `D` have the same direction". -/
theorem Orientation.swap_out_smooth_last {D : RawPD a b} (o : D.Orientation) (k : ℕ)
    (hk : k + 1 < a) (front r : Bool) :
    (∀ i : ZMod 4,
        (o.swap k hk front).out
            (Sum.inl ((D.swap k hk front).smooth (fun _ => r) (Fin.last D.numCrossings, i))) =
          !(o.swap k hk front).out (Sum.inl (Fin.last D.numCrossings, i))) ↔
      (front == (o.out (Sum.inr (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩)) ==
        o.out (Sum.inr (Sum.inl ⟨k + 1, hk⟩)))) = r := by
  have key : ∀ p q front r : Bool,
      (∀ i : ZMod 4,
        (if (if (decide (i = 1 ∨ i = 3) == front) = r then i + 1 else i - 1) = 0 then !q
          else if (if (decide (i = 1 ∨ i = 3) == front) = r then i + 1 else i - 1) = 1 then !p
          else if (if (decide (i = 1 ∨ i = 3) == front) = r then i + 1 else i - 1) = 2 then q
          else p) =
        !(if i = 0 then !q else if i = 1 then !p else if i = 2 then q else p)) ↔
      (front == (p == q)) = r := by decide
  rw [← key]
  refine forall_congr' fun i => ?_
  have h1 : (D.swap k hk front).smooth (fun _ => r) (Fin.last D.numCrossings, i) =
      (Fin.last D.numCrossings,
        if (decide (i = 1 ∨ i = 3) == front) = r then i + 1 else i - 1) :=
    swap_smooth_last D k hk front (fun _ => r) i
  exact Eq.congr
    ((congrArg (fun y => (o.swap k hk front).out (Sum.inl y)) h1).trans
      (Orientation.swap_out_last o k hk front _))
    (congrArg not (Orientation.swap_out_last o k hk front i))

/-- The number of crossings of the diagram with one more crossing at which the resolution `r`
respects the orientation: those of `D`, and the new crossing when the strand in front and the
directions of the two end points say so. -/
theorem card_filter_smooth_swap (D : RawPD a b) (o : D.Orientation) (k : ℕ) (hk : k + 1 < a)
    (front r : Bool) :
    (Finset.univ.filter fun c : (D.swap k hk front).Crossing => ∀ i : ZMod 4,
        (o.swap k hk front).out (Sum.inl ((D.swap k hk front).smooth (fun _ => r) (c, i))) =
          !(o.swap k hk front).out (Sum.inl (c, i))).card =
      (Finset.univ.filter fun c : D.Crossing => ∀ i : ZMod 4,
        o.out (Sum.inl (D.smooth (fun _ => r) (c, i))) = !o.out (Sum.inl (c, i))).card +
      if (front == (o.out (Sum.inr (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩)) ==
        o.out (Sum.inr (Sum.inl ⟨k + 1, hk⟩)))) = r then 1 else 0 := by
  refine (card_filter_univ_castSucc (n := D.numCrossings) _).trans ?_
  congr 1
  · exact congrArg Finset.card
      (Finset.filter_congr fun c _ => Orientation.swap_out_smooth_castSucc o k hk front r c)
  · exact if_congr (Orientation.swap_out_smooth_last o k hk front r) rfl rfl

/-- The number `x` of the diagram with a crossing added at the bottom end points `k` and `k + 1`:
the new crossing is counted when `front` tells whether the two end points have the same
direction. -/
theorem xCount_swap (D : RawPD a b) (o : D.Orientation) (k : ℕ) (hk : k + 1 < a) (front : Bool) :
    (D.swap k hk front).xCount (o.swap k hk front) = D.xCount o +
      if front = (o.out (Sum.inr (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩)) ==
        o.out (Sum.inr (Sum.inl ⟨k + 1, hk⟩))) then 1 else 0 := by
  rw [xCount, card_filter_smooth_swap, xCount]
  congr 1
  exact if_congr beq_iff_eq rfl rfl

/-- The number `y` of the diagram with a crossing added at the bottom end points `k` and `k + 1`:
the new crossing is counted when it is not counted by `x`. -/
theorem yCount_swap (D : RawPD a b) (o : D.Orientation) (k : ℕ) (hk : k + 1 < a) (front : Bool) :
    (D.swap k hk front).yCount (o.swap k hk front) = D.yCount o +
      if front = (o.out (Sum.inr (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩)) ==
        o.out (Sum.inr (Sum.inl ⟨k + 1, hk⟩))) then 0 else 1 := by
  rw [yCount, card_filter_smooth_swap, yCount]
  congr 1
  by_cases h : front = (o.out (Sum.inr (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩)) ==
      o.out (Sum.inr (Sum.inl ⟨k + 1, hk⟩)))
  · rw [if_pos h, if_neg]
    rw [beq_iff_eq.mpr h]
    decide
  · rw [if_neg h, if_pos]
    exact beq_eq_false_iff_ne.mpr h

end RawPD

end TangleB
