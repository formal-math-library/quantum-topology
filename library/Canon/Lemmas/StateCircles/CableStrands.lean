import Canon.Lemmas.StateCircles.Cable

/-!
# The strands of the blackboard cable

In the setting of `Canon.Lemmas.StateCircles.Cable`, following an arc of the cable and then
passing straight across the crossing at its end follows a strand of the cable.  When the base
diagram is oriented, every oriented strand of the base diagram gives exactly `m` oriented strands
of its `m`-th cable, one for each parallel copy.

* `StateCircles.Cable.strandPerm`: one step along a strand of the cable.
* `StateCircles.Cable.card_cycles_strandPerm`: the count.
-/

namespace StateCircles

namespace Cable

open Equiv

variable {H : Type*}

/-- The position of a strand among the `m` parallel copies, counted from a fixed side of the
oriented strand it belongs to; `out d` says whether the strand leaves its crossing at `d`. -/
def strandIdx (t out : H → Bool) (m : ℕ) (d : H) (r : Fin m) : Fin m :=
  if xor (out d) (t d) then r else r.rev

/-- The strand of the base diagram, with the number of the parallel copy, on which a dart of the
cable lies. -/
def strandOf (t out : H → Bool) (m : ℕ) (x : H × Fin m × Fin m) : H × Fin m :=
  (x.1, strandIdx t out m x.1 x.2.1)

/-- The dart on the side of a grid that lies on a given copy of a given strand. -/
def strandDart (t out : H → Bool) (m : ℕ) (y : H × Fin m) : H × Fin m × Fin m :=
  (y.1, strandIdx t out m y.1 y.2, ⟨0, y.2.pos⟩)

/-- Counting the copies from a fixed side is an involution of the positions. -/
theorem strandIdx_strandIdx (t out : H → Bool) (m : ℕ) (d : H) (r : Fin m) :
    strandIdx t out m d (strandIdx t out m d r) = r := by
  unfold strandIdx
  cases xor (out d) (t d) <;> simp

variable {α a b : H → H} {t : H → Bool} (h : IsBase α a b t) (m : ℕ)

/-- The smoothing of the base diagram by `b`, as a permutation of its darts. -/
def baseBPerm : Perm H := Function.Involutive.toPerm b h.b_b

/-- One step along a strand of the cable: an arc, then straight across the crossing. -/
def strandPerm : Perm (H × Fin m × Fin m) := pairAPerm h m * pairBPerm h m * edgePerm h m

/-- One step along a strand of the base diagram. -/
def baseStrandPerm : Perm H := baseAPerm h * baseBPerm h * baseEdgePerm h

/-- A step along a strand, written out. -/
theorem strandPerm_apply (x : H × Fin m × Fin m) :
    strandPerm h m x = pairA a m (pairB b m (edge α a b t m x)) := rfl

/-- A step along a strand of the base diagram, written out. -/
theorem baseStrandPerm_apply (d : H) : baseStrandPerm h d = a (b (α d)) := rfl

/-- A step along a strand from inside a grid leads to the next crossing of the same row. -/
theorem strandPerm_of_ne_zero (d : H) (r s : Fin m) (hs : (s : ℕ) ≠ 0) :
    strandPerm h m (d, r, s) = (d, r, ⟨s - 1, by omega⟩) := by
  rw [strandPerm_apply]
  have e1 : edge α a b t m (d, r, s) =
      (a (b d), r.rev, ⟨m - s, Nat.sub_lt s.pos (Nat.pos_of_ne_zero hs)⟩) := dif_neg hs
  rw [e1]
  show (a (b (a (b d))), r.rev.rev,
    (⟨m - s, Nat.sub_lt s.pos (Nat.pos_of_ne_zero hs)⟩ : Fin m).rev) = _
  rw [ab_ab h, Fin.rev_rev]
  refine Prod.ext rfl (Prod.ext rfl (Fin.ext ?_))
  simp only [Fin.val_rev]
  have := s.isLt
  omega

/-- A step along a strand from the side of a grid crosses to the far side of the next grid. -/
theorem strandPerm_of_eq_zero (d : H) (r s : Fin m) (hs : (s : ℕ) = 0) :
    strandPerm h m (d, r, s) = (a (b (α d)), (flip α t m d r).rev, ⟨m - 1, by omega⟩) := by
  rw [strandPerm_apply]
  have e1 : edge α a b t m (d, r, s) = (α d, flip α t m d r, s) := dif_pos hs
  rw [e1]
  show (a (b (α d)), (flip α t m d r).rev, s.rev) = _
  refine Prod.ext rfl (Prod.ext rfl (Fin.ext ?_))
  simp only [Fin.val_rev]
  omega

/-- Inside a grid, `n` steps along a strand pass `n` crossings of one row. -/
theorem strandPerm_pow (d : H) (r : Fin m) : ∀ (n : ℕ) (s : Fin m) (_ : (s : ℕ) = n),
    (strandPerm h m ^ n) (d, r, s) = (d, r, ⟨0, s.pos⟩) := by
  intro n
  induction n with
  | zero =>
    intro s hs
    rw [pow_zero, Perm.one_apply]
    exact Prod.ext rfl (Prod.ext rfl (Fin.ext hs))
  | succ n ih =>
    intro s hs
    have hs0 : (s : ℕ) ≠ 0 := by omega
    rw [pow_succ, Perm.mul_apply, strandPerm_of_ne_zero h m d r s hs0]
    exact ih ⟨s - 1, by omega⟩ (by simp only; omega)

/-- Every dart of the cable lies on the strand through the dart of its row on the side of the
grid. -/
theorem sameCycle_strandPerm_side (d : H) (r s : Fin m) :
    (strandPerm h m).SameCycle (d, r, s) (d, r, ⟨0, s.pos⟩) :=
  ⟨((s : ℕ) : ℤ), by rw [zpow_natCast]; exact strandPerm_pow h m d r s s rfl⟩

omit h in
/-- The number of the parallel copy does not change along an arc between two grids. -/
theorem strandIdx_flip {out : H → Bool} (ho_α : ∀ d, out (α d) = !out d) (d : H) (r : Fin m) :
    strandIdx t out m (α d) (flip α t m d r) = strandIdx t out m d r := by
  unfold strandIdx flip
  rw [ho_α]
  cases out d <;> cases t d <;> cases t (α d) <;> simp

include h in
/-- The number of the parallel copy does not change across a crossing. -/
theorem strandIdx_ab_rev {out : H → Bool} (ho_ab : ∀ d, out (a (b d)) = !out d) (d : H)
    (r : Fin m) : strandIdx t out m (a (b d)) r.rev = strandIdx t out m d r := by
  unfold strandIdx
  rw [ho_ab, t_ab h]
  cases out d <;> cases t d <;> simp

variable {out : H → Bool} (ho_α : ∀ d, out (α d) = !out d) (ho_ab : ∀ d, out (a (b d)) = !out d)

include h ho_α ho_ab

/-- The number of the parallel copy does not change along an arc followed by the passage across
the crossing at its end. -/
theorem strandIdx_flip_rev (d : H) (r : Fin m) :
    strandIdx t out m (a (b (α d))) (flip α t m d r).rev = strandIdx t out m d r := by
  unfold strandIdx flip
  rw [ho_ab, ho_α, t_ab h, Bool.not_not]
  cases out d <;> cases t d <;> cases t (α d) <;> simp

/-- **Strands of the cable.**  For an oriented base diagram, the `m`-th cable has `m` oriented
strands for every oriented strand of the base diagram: the cycles of "an arc, then straight
across" on the darts of the cable are `m` times as many as on the darts of the base diagram. -/
theorem card_cycles_strandPerm [Finite H] :
    Nat.card (Quotient (Perm.SameCycle.setoid (strandPerm h m))) =
      Nat.card (Quotient (Perm.SameCycle.setoid (baseStrandPerm h))) * m := by
  have key := Perm.card_cycles_eq_of_semiconj (strandPerm h m)
    ((baseStrandPerm h).prodCongr (Equiv.refl (Fin m))) (strandOf t out m) (strandDart t out m)
    ?_ ?_ ?_ ?_
  · rw [key, Perm.card_cycles_prodCongr_refl, Nat.card_fin]
  · rintro ⟨d, r, s⟩
    by_cases hs : (s : ℕ) = 0
    · rw [strandPerm_of_eq_zero h m d r s hs]
      refine ⟨1, ?_⟩
      rw [zpow_one]
      show (a (b (α d)), strandIdx t out m d r) =
        (a (b (α d)), strandIdx t out m (a (b (α d))) (flip α t m d r).rev)
      rw [strandIdx_flip_rev h m ho_α ho_ab]
    · rw [strandPerm_of_ne_zero h m d r s hs]
      exact Perm.SameCycle.refl _ _
  · rintro ⟨d, k⟩
    have h1 : (strandPerm h m).SameCycle (strandDart t out m (d, k))
        (strandPerm h m (strandDart t out m (d, k))) := ⟨1, by rw [zpow_one]⟩
    refine h1.trans ?_
    show (strandPerm h m).SameCycle (strandPerm h m (d, strandIdx t out m d k, ⟨0, k.pos⟩))
      (a (b (α d)), strandIdx t out m (a (b (α d))) k, ⟨0, k.pos⟩)
    rw [strandPerm_of_eq_zero h m d _ _ rfl]
    have e : (flip α t m d (strandIdx t out m d k)).rev = strandIdx t out m (a (b (α d))) k := by
      have e1 := strandIdx_flip_rev h m ho_α ho_ab d (strandIdx t out m d k)
      rw [strandIdx_strandIdx] at e1
      have e2 := congrArg (strandIdx t out m (a (b (α d)))) e1
      rw [strandIdx_strandIdx] at e2
      exact e2
    rw [e]
    exact sameCycle_strandPerm_side h m _ _ _
  · rintro ⟨d, k⟩
    show Perm.SameCycle ((baseStrandPerm h).prodCongr (Equiv.refl (Fin m)))
      (d, strandIdx t out m d (strandIdx t out m d k)) (d, k)
    rw [strandIdx_strandIdx]
  · rintro ⟨d, r, s⟩
    show (strandPerm h m).SameCycle (d, r, s)
      (d, strandIdx t out m d (strandIdx t out m d r), ⟨0, _⟩)
    rw [strandIdx_strandIdx]
    exact sameCycle_strandPerm_side h m d r s

end Cable

end StateCircles
