import Canon.Diagram.TuraevGenus.Bracket
import Canon.Lemmas.Diagram.UnitCircleStateSum
import Canon.Lemmas.TuraevGenus.JonesSpan

/-!
# The extreme powers of the bracket with value one on a circle

For a diagram with `c` crossings whose all-`A` and all-`B` states have `v` and `v'` circles, the
powers of `A` in the bracket normalised to `1` on a circle lie between `-c - 2 v' + 2` and
`c + 2 v - 2`. The upper end is attained for an `A`-adequate and the lower for a `B`-adequate
diagram. The bracket is a state sum of the circle count lowered by one, so the estimates of
`Canon.Lemmas.StateSum.Extreme` apply.

## Main results

* `StatementNotions.TuraevGenus.supportedIn_unitCircleBracket`: the two bounds.
* `StatementNotions.TuraevGenus.coeff_unitCircleBracket_top`: the top coefficient.
* `StatementNotions.TuraevGenus.coeff_unitCircleBracket_bot`: the bottom coefficient.
* `StatementNotions.TuraevGenus.exists_isGreatest_unitCircleBracket`,
  `StatementNotions.TuraevGenus.exists_isLeast_unitCircleBracket`: the greatest and the least power.
-/

namespace StatementNotions.TuraevGenus

open Diagram LinkPoly LaurentPolynomial

variable {D : PD}

/-- The bracket with value `1` on a circle is the state sum of the circle count less one. -/
theorem unitCircleBracket_eq_stateSum (D : PD) :
    unitCircleBracket D = StateSum.stateSum fun S => D.numCircles (stateOf D S) - 1 := by
  rw [unitCircleBracket, StateSum.stateSum, ← (stateEquiv D).sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [show stateOf D (stateEquiv D s) = s from (stateEquiv D).left_inv s]
  congr 2
  have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset D.Crossing))
    (p := fun c => s c = true)
  simp only [Bool.not_eq_true, Finset.card_univ] at hcard
  simp only [stateEquiv, Equiv.coe_fn_mk]
  omega

/-- Lowering the circle count of a non-empty diagram by one keeps it Lipschitz. -/
theorem lipschitz_numCircles_sub_one (D : PD) :
    StateSum.Lipschitz fun S => D.numCircles (stateOf D S) - 1 := by
  intro S x hx
  have h := D.lipschitz_numCircles S x hx
  dsimp only at h ⊢
  omega

/-- The powers of `A` in the bracket lie between `-c - 2 v' + 2` and `c + 2 v - 2`. -/
theorem supportedIn_unitCircleBracket (hD : 0 < D.numCrossings ∨ 0 < D.loops) :
    StateSum.SupportedIn (unitCircleBracket D)
      (-(D.numCrossings : ℤ) - 2 * (D.numCircles fun _ => true : ℕ) + 2)
      ((D.numCrossings : ℤ) + 2 * (D.numCircles fun _ => false : ℕ) - 2) := by
  rw [unitCircleBracket_eq_stateSum]
  refine (StateSum.stateSum_supportedIn (lipschitz_numCircles_sub_one D)).mono ?_ ?_ <;>
  · simp only [stateOf_empty, stateOf_univ, Fintype.card_fin]
    have h₁ := numCircles_pos hD fun _ => false
    have h₂ := numCircles_pos hD fun _ => true
    omega

/-- For an `A`-adequate diagram the coefficient at `c + 2 v - 2` is a sign, so not zero. -/
theorem coeff_unitCircleBracket_top (hD : 0 < D.numCrossings ∨ 0 < D.loops)
    (hA : D.IsAAdequate) :
    (unitCircleBracket D).coeff
        ((D.numCrossings : ℤ) + 2 * (D.numCircles fun _ => false : ℕ) - 2) =
      (-1) ^ ((D.numCircles fun _ => false) - 1) := by
  have h := StateSum.coeff_stateSum_top (lipschitz_numCircles_sub_one D) fun x => ?_
  · simp only [stateOf_empty, Fintype.card_fin] at h
    rw [unitCircleBracket_eq_stateSum, ← h]
    congr 1
    have h₁ := numCircles_pos hD fun _ => false
    omega
  · have e : stateOf D {x} = Function.update (fun _ => false) x true := by
      funext c
      by_cases hc : c = x <;> simp [stateOf, hc]
    have h₁ := D.isAAdequate_iff_numCircles.1 hA x
    have h₂ := numCircles_pos hD (stateOf D {x})
    simp only [e, stateOf_empty] at h₂ ⊢
    omega

/-- For a `B`-adequate diagram the coefficient at `-c - 2 v' + 2` is a sign, so not zero. -/
theorem coeff_unitCircleBracket_bot (hD : 0 < D.numCrossings ∨ 0 < D.loops)
    (hB : D.IsBAdequate) :
    (unitCircleBracket D).coeff
        (-(D.numCrossings : ℤ) - 2 * (D.numCircles fun _ => true : ℕ) + 2) =
      (-1) ^ ((D.numCircles fun _ => true) - 1) := by
  have h := StateSum.coeff_stateSum_bot (lipschitz_numCircles_sub_one D) fun x => ?_
  · simp only [stateOf_univ, Fintype.card_fin] at h
    rw [unitCircleBracket_eq_stateSum, ← h]
    congr 1
    have h₁ := numCircles_pos hD fun _ => true
    omega
  · have e : stateOf D (Finset.univ.erase x) = Function.update (fun _ => true) x false := by
      funext c
      by_cases hc : c = x <;> simp [stateOf, hc]
    have h₁ := D.isBAdequate_iff_numCircles.1 hB x
    have h₂ := numCircles_pos hD (stateOf D (Finset.univ.erase x))
    simp only [e, stateOf_univ] at h₂ ⊢
    omega

/-- The bracket with value `1` on a circle of a non-empty diagram is not zero. -/
theorem unitCircleBracket_ne_zero (D : PD) (o : D.Orientation)
    (hD : 0 < D.numCrossings ∨ 0 < D.loops) : unitCircleBracket D ≠ 0 := by
  obtain ⟨s, hs⟩ := exists_breadth_jones D o hD
  have hK := breadth_kauffmanBracket_eq D o hD hs
  intro h0
  have hd : kauffmanBracket D = StateSum.loopValue * unitCircleBracket D := by
    rw [kauffmanBracket_eq_stateSum, unitCircleBracket_eq_stateSum, StateSum.stateSum,
      StateSum.stateSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel (numCircles_pos hD (stateOf D S))]
  rw [hd, h0, mul_zero] at hK
  simp only [breadth, AddMonoidAlgebra.coeff_zero, Finsupp.support_zero,
    Finset.not_nonempty_empty] at hK
  exact WithBot.natCast_ne_bot _ hK.symm

/-- The greatest power `M` of `A` in the bracket exists, is at most `c + 2 v - 2`, and equals it
for an `A`-adequate diagram. -/
theorem exists_isGreatest_unitCircleBracket (D : PD) (o : D.Orientation)
    (hD : 0 < D.numCrossings ∨ 0 < D.loops) :
    ∃ M : ℤ, IsGreatest {k | (unitCircleBracket D).coeff k ≠ 0} M ∧
      M ≤ (D.numCrossings : ℤ) + 2 * (D.numCircles fun _ => false : ℕ) - 2 ∧
      (D.IsAAdequate →
        M = (D.numCrossings : ℤ) + 2 * (D.numCircles fun _ => false : ℕ) - 2) := by
  obtain ⟨r, t, -, -, ht, h, -⟩ :=
    exists_extremes_breadth (unitCircleBracket_ne_zero D o hD)
  have hle := supportedIn_unitCircleBracket hD
  refine ⟨t, ⟨ht, fun k hk => (h k hk).2⟩, (hle t ht).2, fun hA => le_antisymm (hle t ht).2 ?_⟩
  exact (h _ (by rw [coeff_unitCircleBracket_top hD hA]; exact pow_ne_zero _ (by norm_num))).2

/-- The least power `m` of `A` in the bracket exists, is at least `-c - 2 v' + 2`, and equals it
for a `B`-adequate diagram. -/
theorem exists_isLeast_unitCircleBracket (D : PD) (o : D.Orientation)
    (hD : 0 < D.numCrossings ∨ 0 < D.loops) :
    ∃ m : ℤ, IsLeast {k | (unitCircleBracket D).coeff k ≠ 0} m ∧
      -(D.numCrossings : ℤ) - 2 * (D.numCircles fun _ => true : ℕ) + 2 ≤ m ∧
      (D.IsBAdequate →
        m = -(D.numCrossings : ℤ) - 2 * (D.numCircles fun _ => true : ℕ) + 2) := by
  obtain ⟨r, t, -, hr, -, h, -⟩ :=
    exists_extremes_breadth (unitCircleBracket_ne_zero D o hD)
  have hle := supportedIn_unitCircleBracket hD
  refine ⟨r, ⟨hr, fun k hk => (h k hk).1⟩, (hle r hr).1, fun hB => le_antisymm ?_ (hle r hr).1⟩
  exact (h _ (by rw [coeff_unitCircleBracket_bot hD hB]; exact pow_ne_zero _ (by norm_num))).1

end StatementNotions.TuraevGenus
