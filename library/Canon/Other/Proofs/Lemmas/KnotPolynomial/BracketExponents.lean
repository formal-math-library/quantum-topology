import Canon.Other.Proofs.Lemmas.KnotPolynomial.AdequateBracket
import Canon.Other.Proofs.Lemmas.LinkHomology.StateSaddle

/-!
# Exponents of the bracket of a shaded diagram

In a checkerboard-shaded diagram, in particular in a planar one, every change of one smoothing
changes the number of circles by exactly one, so
the exponents that occur in the Kauffman bracket agree modulo four with `c + 2 s_A`.
-/

open LaurentPolynomial Finset

namespace Canon.UnorientedDiagram

variable {D : UnorientedDiagram}

/-- In a shaded diagram a change of one smoothing changes the number of circles by exactly one. -/
theorem Shading.stateCircles_insert (hD : D.Shading) {B : Finset (Fin D.numCrossings)}
    {a : Fin D.numCrossings} (ha : a ∉ B) :
    D.stateCircles B = D.stateCircles (insert a B) + 1 ∨
      D.stateCircles (insert a B) = D.stateCircles B + 1 := by
  rw [stateCircles_eq, stateCircles_eq]
  rcases hD.isMerge_or_isMerge ha with h | h <;> have := h.2.card_quotient <;> omega

theorem Shading.two_dvd_stateCircles (hD : D.Shading) (B : Finset (Fin D.numCrossings)) :
    (2 : ℤ) ∣ (D.stateCircles B : ℤ) - D.stateCircles ∅ - B.card := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert a B ha ih =>
    rw [card_insert_of_notMem ha]
    rcases hD.stateCircles_insert ha with h | h <;> omega

/-- Every exponent of the bracket of a shaded diagram agrees with `c + 2 s_A` modulo four. -/
theorem Shading.coeff_kauffmanBracket_eq_zero (hD : D.Shading) {e : ℤ}
    (he : ¬ (4 : ℤ) ∣ e - (D.numCrossings + 2 * D.stateCircles ∅)) :
    D.kauffmanBracket.coeff e = 0 := by
  -- exponents of `δ ^ n` agree with `2 n` modulo four
  have hδ : ∀ (n : ℕ) (k : ℤ), ¬ (4 : ℤ) ∣ k - 2 * n →
      (circleValue ^ n).coeff k = 0 := by
    intro n
    induction n with
    | zero =>
      intro k hk
      have h0 : k ≠ 0 := by rintro rfl; simp at hk
      simp [← T_zero, Ne.symm h0]
    | succ n ih =>
      intro k hk
      have hshift : ∀ a : ℤ, (4 : ℤ) ∣ a - 2 → (circleValue ^ n * T a).coeff k = 0 := by
        intro a ha
        rw [T, AddMonoidAlgebra.coeff_mul_single_apply, ih _ (by omega), zero_mul]
      rw [pow_succ, show circleValue = -T 2 + -T (-2) by simp [circleValue, sub_eq_add_neg],
          mul_add,
        mul_neg, mul_neg]
      have h2 := hshift 2 (by norm_num)
      have h2' := hshift (-2) (by norm_num)
      rw [circleValue, sub_eq_add_neg] at h2 h2'
      simp [h2, h2']
  rw [kauffmanBracket, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine Finset.sum_eq_zero fun B _ => ?_
  set a : ℤ := (D.numCrossings : ℤ) - 2 * B.card
  rw [mul_comm, T, AddMonoidAlgebra.coeff_mul_single_apply, hδ _ _ ?_, zero_mul]
  have := hD.two_dvd_stateCircles B
  simp only [a]
  omega

end Canon.UnorientedDiagram
