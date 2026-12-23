import Canon.Lemmas.Links3.Proofs.VirtualTangle.BracketCoeff
import Canon.Lemmas.Links3.Proofs.VirtualTangle.Operations
import Canon.Other.Proofs.Lemmas.KnotPolynomial.RationalBracket.Basic
import Canon.Published3.VirtualTangle.BracketPair

/-!
# The bracket of a tangle with four ends as a pair

The proof about two-bridge links says that the bracket of a tangle code with four ends is a pair of
coefficients by its state sums: when the ends are joined by any pairing, the state sum is the same
combination of those of the tangles `0` and `∞`. Officially the coefficients of all matchings of the
ends are compared. The bracket determines the state sums, and these determine the bracket unless the
value `d` of a circle makes `d (d - 1) (d + 2)` a zero divisor.

## Main results

* `Published3.Links.BracketPair.isCombination_iff_isBracketPair`: the two descriptions agree.
* `Published3.Links.BracketPair.exists_isCombination_not_isBracketPair`: they differ for `d = 0`.
-/

open Canon Canon.UnorientedVirtualTangleDiagram

namespace Published3.Links.BracketPair

open VirtualTangleCode

variable {b : ℕ} {R : Type*} [CommRing R]

/-- The circles of a state whose ends are joined by a pairing. -/
theorem capCircles_eq (T : UnorientedVirtualTangleDiagram b) (B : Finset (Fin T.numCrossings))
    (Q : EndPairing b) :
    T.capCircles B Q.1 = EndPairing.loops ((T.isPartner_smoothPartner B).endPairing Q) Q +
      (T.numClosed (T.smoothPartner B) + T.numFreeCircles) := by
  have h : T.capPartner B Q.1 = T.pairPartner (T.smoothPartner B) Q := by
    funext x
    rcases x with x | i <;> rfl
  have hp := T.isPartner_smoothPartner B
  rw [capCircles, h, numClassesUnder_eq_card_quotient T.edge.injective
    (hp.pairPartner_involutive Q).injective, hp.card_pairPartner Q, add_assoc]

open Classical in
/-- The state sum with the ends joined by a pairing, in terms of the coefficients of the bracket. -/
theorem capSum_eq_sum (T : UnorientedVirtualTangleDiagram b) (u v d : R) (Q : EndPairing b) :
    T.capSum u v d Q.1 =
      ∑ P : EndPairing b, (ofCode T).bracketCoeff u v d P.1 * d ^ EndPairing.loops P Q := by
  simp only [← pairingSum_eq_bracketCoeff, pairingSum, Finset.sum_mul]
  rw [Finset.sum_comm, capSum]
  refine Finset.sum_congr rfl fun B _ => ?_
  have hp := T.isPartner_smoothPartner B
  rw [Finset.sum_eq_single (hp.endPairing Q) (fun P _ hP => ?_) (by simp),
    if_pos (hp.rel_endPairing Q), capCircles_eq, pow_add]
  · ring
  · rw [if_neg fun hh => hP (hp.endPairing_eq Q hh).symm, zero_mul]

/-- Only pairings of the ends have a coefficient in the bracket. -/
theorem bracketCoeff_eq_zero (D : VirtualTangleDiagram b) (u v d : R) {σ : Fin b → Fin b}
    (h : ¬ IsPairing σ) : D.bracketCoeff u v d σ = 0 := by
  refine Finset.sum_eq_zero fun s hs => (h ?_).elim
  obtain rfl := (Finset.mem_filter.1 hs).2
  have : IsEmpty (Σ _ : Fin D.numCrossings, Fin 0) := isEmpty_sigma.2 fun _ => inferInstance
  exact ⟨(D.resolution s).outerPair_outerPair, (D.resolution s).outerPair_ne⟩

/-- Two pairings of four ends form two circles if they are equal and one circle otherwise. -/
theorem loops_four [DecidableEq (EndPairing 4)] (P Q : EndPairing 4) :
    EndPairing.loops P Q = if P = Q then 2 else 1 := by
  have h : ∀ p q : Fin 4 → Fin 4, IsPairing p → IsPairing q →
      numClassesUnder p q = if p = q then 2 else 1 := by
    intro p q hp hq
    rcases pairing_cases p hp with rfl | rfl | rfl <;>
      rcases pairing_cases q hq with rfl | rfl | rfl <;> decide +kernel
  rw [EndPairing.loops, ← numClassesUnder_eq_card_quotient P.2.1.injective Q.2.1.injective,
    h _ _ P.2 Q.2]
  exact if_congr Subtype.ext_iff.symm rfl rfl

/-- There are three pairings of four ends. -/
theorem card_endPairing_four : Nat.card (EndPairing 4) = 3 :=
  Nat.subtype_card {![1, 0, 3, 2], ![3, 2, 1, 0], ![2, 3, 0, 1]} fun π => by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, pairing_cases π⟩
    unfold Function.Involutive
    rintro (rfl | rfl | rfl) <;> decide

/-- The values against all pairings determine a combination of pairings of four ends. -/
theorem eq_zero_of_sum_mul_pow_loops [Fintype (EndPairing 4)] {d : R}
    (hd : d * (d - 1) * (d + 2) ∈ nonZeroDivisors R) (x : EndPairing 4 → R)
    (h : ∀ Q, ∑ P, x P * d ^ EndPairing.loops P Q = 0) (Q : EndPairing 4) : x Q = 0 := by
  classical
  have h1 : ∀ Q, d * ∑ P, x P + d * (d - 1) * x Q = 0 := by
    intro Q
    have hp : ∀ P, x P * d ^ EndPairing.loops P Q =
        d * x P + if P = Q then d * (d - 1) * x P else 0 := by
      intro P
      rw [loops_four]
      split_ifs <;> ring
    rw [← h Q, Finset.sum_congr rfl fun P _ => hp P, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq', if_pos (Finset.mem_univ Q)]
  have h2 : d * (d + 2) * ∑ P, x P = 0 := by
    have h3 := Finset.sum_eq_zero fun Q (_ : Q ∈ (Finset.univ : Finset (EndPairing 4))) => h1 Q
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, card_endPairing_four, nsmul_eq_mul] at h3
    push_cast at h3
    linear_combination h3
  refine (mem_nonZeroDivisors_iff.1 hd).1 _ ?_
  linear_combination (d + 2) * h1 Q - h2

open Classical in
/-- The difference of the two sides of the equation for the state sums, in terms of the
coefficients of the bracket. -/
theorem capSum_sub_eq_sum (u v d : R) (T : UnorientedVirtualTangleDiagram 4) (w : R × R)
    (Q : EndPairing 4) :
    T.capSum u v d Q.1 - (w.1 * UnorientedVirtualTangleDiagram.zeroTangle.capSum u v d Q.1 +
        w.2 * UnorientedVirtualTangleDiagram.inftyTangle.capSum u v d Q.1) =
      ∑ P : EndPairing 4, ((ofCode T).bracketCoeff u v d P.1 -
        (w.2 * VirtualTangleDiagram.inftyTangle.bracketCoeff u v d P.1 +
          w.1 * VirtualTangleDiagram.zeroTangle.bracketCoeff u v d P.1)) *
        d ^ EndPairing.loops P Q := by
  rw [capSum_eq_sum, capSum_eq_sum, capSum_eq_sum, ofCode_zeroTangle, ofCode_inftyTangle,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun P _ => by ring

/-- The bracket of a tangle with four ends determines the state sums with the ends joined in
pairs. -/
theorem isCombination_of_isBracketPair {u v d : R} {T : UnorientedVirtualTangleDiagram 4}
    {w : R × R} (h : (ofCode T).IsBracketPair u v d w.2 w.1) : IsCombination u v d T w :=
  fun π hπ => sub_eq_zero.1 ((capSum_sub_eq_sum u v d T w ⟨π, hπ⟩).trans
    (Finset.sum_eq_zero fun P _ => by rw [h P.1, sub_self, zero_mul]))

/-- **The bracket of a tangle with four ends as a pair.**  The two descriptions agree when `d`,
`d - 1` and `d + 2` are not zero divisors, as for `d = -A ^ 2 - A ^ (-2)` in the Laurent
polynomials. -/
theorem isCombination_iff_isBracketPair {d : R} (hd : d * (d - 1) * (d + 2) ∈ nonZeroDivisors R)
    (u v : R) (T : UnorientedVirtualTangleDiagram 4) (w : R × R) :
    IsCombination u v d T w ↔ (ofCode T).IsBracketPair u v d w.2 w.1 := by
  classical
  refine ⟨fun hT σ => ?_, isCombination_of_isBracketPair⟩
  by_cases hσ : IsPairing σ
  · exact sub_eq_zero.1 (eq_zero_of_sum_mul_pow_loops hd _ (fun Q =>
      (capSum_sub_eq_sum u v d T w Q).symm.trans (sub_eq_zero.2 (hT Q.1 Q.2))) ⟨σ, hσ⟩)
  · simp [bracketCoeff_eq_zero _ _ _ _ hσ]

/-- For `d = 0` the state sums of all tangles with joined ends vanish, and they say nothing about
the bracket. -/
theorem exists_isCombination_not_isBracketPair [Nontrivial R] (u v : R) :
    ∃ (T : UnorientedVirtualTangleDiagram 4) (w : R × R),
      IsCombination u v 0 T w ∧ ¬ (ofCode T).IsBracketPair u v 0 w.2 w.1 := by
  classical
  have h0 : ∀ (T : UnorientedVirtualTangleDiagram 4) (π : Fin 4 → Fin 4), IsPairing π →
      T.capSum u v 0 π = 0 := fun T π hπ => by
    refine (capSum_eq_sum T u v 0 ⟨π, hπ⟩).trans (Finset.sum_eq_zero fun P _ => ?_)
    rw [zero_pow (by rw [loops_four]; split_ifs <;> decide), mul_zero]
  refine ⟨UnorientedVirtualTangleDiagram.zeroTangle, 0, fun π hπ => by simp [h0 _ π hπ],
    fun h => ?_⟩
  have h1 := h ![1, 0, 3, 2]
  have : IsEmpty (Fin VirtualTangleDiagram.zeroTangle.numCrossings) :=
    inferInstanceAs (IsEmpty (Fin 0))
  have h2 : ∀ s, VirtualTangleDiagram.zeroTangle.stateMatching s = ![1, 0, 3, 2] ∧
      (VirtualTangleDiagram.zeroTangle.resolution s).loops = 0 := by
    decide +kernel
  rw [ofCode_zeroTangle, VirtualTangleDiagram.bracketCoeff, Finset.sum_filter, Fintype.sum_unique,
    if_pos (h2 _).1, VirtualTangleDiagram.stateWeight, (h2 _).2] at h1
  simp at h1

end Published3.Links.BracketPair
