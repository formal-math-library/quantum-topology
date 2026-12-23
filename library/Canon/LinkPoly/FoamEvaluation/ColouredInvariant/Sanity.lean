/-
Tests for the coloured gl_N invariant computed with the MOY calculus.
-/
import Canon.LinkPoly.FoamEvaluation.ColouredInvariant
import Canon.Lemmas.LinkPoly.FoamEvaluation.MOYBracket
import Canon.Lemmas.LinkPoly.FoamEvaluation.ResolutionValues
import Canon.Lemmas.LinkPoly.FoamEvaluation.ResolutionValuesMixed
import Canon.LinkPoly.FoamEvaluation.Resolution.Sanity
import Canon.LinkPoly.MOYEvaluation.Sanity

/-!
# Tests for the coloured invariant

The invariant is that of the mirror image by the formula of Murakami, Ohtsuki and Yamada.

The shifts at a curl of each sign and the value of a circle of any colour.  For `gl_2`: both curls
have the value `q + q⁻¹`, so kinks do not change the invariant; the Hopf link with positive
crossings has `1 + q² + q⁴ + q⁶`, which fixes the mirror convention, with colours `1` and `2`
`q⁻¹ + q⁻³`; and the skein relation holds at a crossing of the former.  For `gl_3` the curls
of colours `1` and `2` keep the value `[3]`; linked circles of colours `1` and `2` have six powers
of `q` and, with one crossing changed, come apart to `[3]²`.
-/

namespace GlFoam

namespace ColouredInvariantSanity

open Witness DrawnDiagram LaurentPolynomial ResolutionSanity MOYEvaluationSanity ResolutionPieces
  IntegerWebs ResolutionValues

/-- **The formula of Murakami, Ohtsuki and Yamada.**  They replace a crossing of the sign `ε` of
strands of colours `i ≤ j` by the sum of its ladders with the coefficients
`(-1) ^ (k + (j + 1) i) q ^ (ε (i - k))` and take out the factor `q ^ (ε i (N - i + 1))` of a kink
where the colours are equal.  The invariant of a diagram is what this gives for its mirror image. -/
theorem eq_moyFormula (D E : DrawnDiagram) (hE : E = D.mirror) (N : ℕ) :
    D.colouredMOYInvariant N =
      (∏ c, if E.leftColour c = E.rightColour c then
          T (-(E.crossingSign c * (E.leftColour c * (N - E.leftColour c + 1)))) else 1) *
        ∑ r : E.State, (∏ c,
            C ((-1) ^ ((r c : ℕ) + (max (E.leftColour c) (E.rightColour c) + 1) *
              min (E.leftColour c) (E.rightColour c))) *
            T (E.crossingSign c * ((min (E.leftColour c) (E.rightColour c) : ℕ) - (r c : ℕ)))) *
          (E.resolution r).moyEvaluation N := by
  subst hE
  exact D.colouredMOYInvariant_eq_moyInvariant N

/-- A circle of colour `k` has the value of a circle of thickness `k` of the MOY calculus. -/
theorem circle_invariant (k : ℕ) (hk : 0 < k) (N : ℕ) :
    (circleDiagram k hk).colouredMOYInvariant N =
      (circle k hk).moyEvaluation N := by
  have h : (Finset.univ : Finset (circleDiagram k hk).State) = {fun c => c.elim0} :=
    Finset.eq_singleton_iff_unique_mem.2
      ⟨Finset.mem_univ _, fun r _ => funext fun c => c.elim0⟩
  rw [colouredMOYInvariant, h, Finset.sum_singleton]
  generalize (fun c => c.elim0 : (circleDiagram k hk).State) = r
  obtain ⟨e, he⟩ := exists_numbering (circleDiagram k hk) r
    (fun i : Fin 3 => Sum.inl i) Sum.inl_injective (by simp [pieceThickness, IsPlain, hk.ne'])
    (circle_resolution k hk _).1
  rw [moyEvaluation_relabel (N := N) _ e ![(0, 0), (2, 0), (0, 2)] ![(2, 0), (0, 2), (0, 0)]
    (fun _ => k)
    (fun i => (he i).1.trans rfl) (fun i => (he i).2.1.trans rfl)
    (fun i => (he i).2.2.trans (by simp [pieceThickness, IsPlain]))]
  simp [stateDegree, stateShift]

/-- So a circle of colour `2` has for `gl_4` the quantum binomial `[4 choose 2]`, and one of
colour `1` for `gl_3` the value `[3]`. -/
theorem circle_invariant_values :
    (circleDiagram 2 two_pos).colouredMOYInvariant 4 =
        T 4 + T 2 + T 0 + T 0 + T (-2) + T (-4) ∧
      (circleDiagram 1 one_pos).colouredMOYInvariant 3 = T 2 + T 0 + T (-2) :=
  ⟨(circle_invariant _ _ _).trans circle_value_four,
    (circle_invariant _ _ _).trans circle_value_three⟩

theorem curl_shift_positive (N : ℕ) :
    (curl true 1 one_pos).stateShift N (fun _ => ⟨0, by simp⟩) = (N : ℤ) - 1 ∧
      (curl true 1 one_pos).stateShift N
        (fun _ => ⟨1, by simp [leftColour, rightColour]⟩) = N := by
  simp [stateShift, baseShift, crossingSign, curl_positive, leftColour, rightColour]

theorem curl_shift_negative (N : ℕ) :
    (curl false 1 one_pos).stateShift N (fun _ => ⟨0, by simp⟩) = 1 - (N : ℤ) ∧
      (curl false 1 one_pos).stateShift N
        (fun _ => ⟨1, by simp [leftColour, rightColour]⟩) = -(N : ℤ) := by
  simp [stateShift, baseShift, crossingSign, curl_positive, leftColour, rightColour]

/-- The web with the thick edge has degree `-1` at a positive crossing, `1` at a negative one. -/
theorem curl_degree :
    (curl true 1 one_pos).stateDegree (fun _ => ⟨1, by simp [leftColour, rightColour]⟩) = -1 ∧
      (curl false 1 one_pos).stateDegree
        (fun _ => ⟨1, by simp [leftColour, rightColour]⟩) = 1 := by
  simp [stateDegree, crossingSign, curl_positive]

/-- A positive crossing of two strands of colour `2` starts at the power `2 (N - 2)`. -/
theorem curl_shift_two :
    (curl true 2 two_pos).stateShift 5 (fun _ => ⟨0, by simp⟩) = 6 := by
  simp [stateShift, baseShift, crossingSign, curl_positive, leftColour, rightColour]

theorem curl_univ (b : Bool) :
    (Finset.univ : Finset (curl b 1 one_pos).State) =
      {(fun _ => ⟨0, by simp⟩), (fun _ => ⟨1, by simp [leftColour, rightColour]⟩)} := by
  refine (Finset.eq_univ_iff_forall.2 fun r => ?_).symm
  have h : (r 0 : ℕ) < 2 := by simpa [leftColour, rightColour] using (r 0).isLt
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
  · exact .inl (funext fun c => Fin.ext (by
      rw [Subsingleton.elim c 0]; simpa using Nat.lt_one_iff.1 h))
  · exact .inr (funext fun c => Fin.ext (by rw [Subsingleton.elim c 0]; simpa using h))

/-- For `gl_2` a kink of either sign does not change the value `q + q⁻¹` of the unknot. -/
theorem curl_invariant (b : Bool) :
    (curl b 1 one_pos).colouredMOYInvariant 2 = T 1 + T (-1) := by
  rw [colouredMOYInvariant, curl_univ, Finset.sum_pair, curl_smoothing _ rfl, curl_thick _ rfl]
  · cases b <;>
      simp [stateShift, stateDegree, baseShift, crossingSign, curl_positive, leftColour,
        rightColour, Int.negOnePow_neg] <;>
      simp only [add_mul, ← T_add] <;>
      norm_num <;> abel
  · intro h
    simpa using congrArg (fun r => ((r 0 : Fin _) : ℕ)) h

/-- The states of a curl of colour `2`, by the choice at the crossing. -/
noncomputable def curlTwoState (b : Bool) : Fin 3 ≃ (curl b 2 two_pos).State :=
  ((Equiv.funUnique (Fin 1) (Fin 3)).symm).trans
    (Equiv.piCongrRight fun c => finCongr (by simp [leftColour, rightColour]))

theorem curlTwoState_zero (b : Bool) (u : Fin 3) :
    ((curlTwoState b u 0 : Fin _) : ℕ) = u := by
  simp [curlTwoState]

/-- For `gl_3` a kink of either sign does not change the value `[3]` of the unknot of colour `2`,
the shift of equal colours `a` being `a (N - a)`. -/
theorem curl_two_invariant (b : Bool) :
    (curl b 2 two_pos).colouredMOYInvariant 3 = T 2 + T 0 + T (-2) := by
  have zero : ((curl b 2 two_pos).resolution (curlTwoState b 2)).moyEvaluation 3 = 0 := by
    have h4 : curlThickness 2 ((curlTwoState b 2 0 : Fin _) : ℕ) (.inr (0, 2)) = 4 := by
      simp [curlTwoState_zero, curlThickness, ladderLabel]
    obtain ⟨i, -, -, hi⟩ := exists_segment (curl b 2 two_pos) (curlTwoState b 2) (.inr (0, 2))
      (by rw [curl_piece_thickness, h4]; decide)
    exact MOYEvaluationSanity.thick_value _ 3 i (by rw [hi, curl_piece_thickness, h4]; decide)
  rw [colouredMOYInvariant, ← (curlTwoState b).sum_comp, Fin.sum_univ_three, zero,
    curl_two_smoothing _ (curlTwoState_zero b 0), curl_two_middle _ (curlTwoState_zero b 1)]
  cases b <;>
    simp [stateShift, stateDegree, baseShift, crossingSign, curl_positive, leftColour, rightColour,
      curlTwoState_zero, Int.negOnePow_neg] <;>
    simp only [add_mul, ← T_add] <;>
    norm_num <;> abel

/-- Where strands of colours `1` and `2` cross, from either side, the first ladder has the power
`-1` at a positive crossing and the exponent `-1` before the sign at a negative one. -/
theorem overlap_shift :
    (overlap 1 2 one_pos two_pos).baseShift 5 0 = -1 ∧
      (overlap 1 2 one_pos two_pos).baseShift 5 1 = -1 ∧
      (overlap 2 1 two_pos one_pos).baseShift 5 0 = -1 := by
  simp [baseShift, leftColour, rightColour, leftStrand, rightStrand, DrawnDiagram.IsPositive,
    det2, intPoint, overlapTail, overlapHead]
  norm_num

/-- Two linked circles with positive crossings, the Hopf link, have for `gl_2` the value
`1 + q² + q⁴ + q⁶`; their mirror image would have the inverse powers. -/
theorem hopf_link_invariant :
    (twoCircles true 1 1 one_pos one_pos).colouredMOYInvariant 2 = T 0 + T 2 + T 4 + T 6 := by
  rw [colouredMOYInvariant, ← (pairState rfl).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  rw [pair_smoothing _ (pairState_symm rfl _ _), pair_thick_second _ (pairState_symm rfl _ _),
    pair_thick_first _ (pairState_symm rfl _ _), pair_thick_both _ (pairState_symm rfl _ _)]
  simp [stateShift, stateDegree, baseShift, crossingSign, pair_positive, pair_colours,
    pairState, Fin.sum_univ_two, Int.negOnePow_neg]
  simp only [add_mul, ← T_add]
  norm_num
  abel

/-- With the second crossing changed the circles come apart, and the value is `(q + q⁻¹)²`. -/
theorem unlink_invariant :
    (twoCircles false 1 1 one_pos one_pos).colouredMOYInvariant 2 =
      (T 1 + T (-1)) * (T 1 + T (-1)) := by
  rw [colouredMOYInvariant, ← (pairState rfl).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  rw [pair_smoothing _ (pairState_symm rfl _ _), pair_thick_second _ (pairState_symm rfl _ _),
    pair_thick_first _ (pairState_symm rfl _ _), pair_thick_both _ (pairState_symm rfl _ _)]
  simp [stateShift, stateDegree, baseShift, crossingSign, pair_positive, pair_colours,
    pairState, Fin.sum_univ_two, Int.negOnePow_neg]
  simp only [mul_add, add_mul, ← T_add]
  norm_num
  abel

/-- The skein relation of quantum `sl(2)` at the second crossing, whose smoothing is a circle
with a kink. -/
theorem hopf_link_skein :
    T 2 * (twoCircles false 1 1 one_pos one_pos).colouredMOYInvariant 2 -
        T (-2) * (twoCircles true 1 1 one_pos one_pos).colouredMOYInvariant 2 =
      (T 1 - T (-1)) * (curl true 1 one_pos).colouredMOYInvariant 2 := by
  rw [hopf_link_invariant, unlink_invariant, curl_invariant]
  simp only [mul_add, add_mul, sub_mul, ← T_add]
  norm_num
  abel

/-- Linked circles of colours `1` and `2` have for `gl_2`, where the colour `2` is the
determinant, the value `q⁻² (q + q⁻¹)`. -/
theorem hopf_link_mixed :
    (twoCircles true 1 2 one_pos two_pos).colouredMOYInvariant 2 = T (-1) + T (-3) := by
  have zero : ∀ (r : (twoCircles true 1 2 one_pos two_pos).State) (c : Fin 2), (r c : ℕ) = 1 →
      ((twoCircles true 1 2 one_pos two_pos).resolution r).moyEvaluation 2 = 0 := by
    intro r c hc
    have h3 : pairThickness 1 2 (fun c => (r c : ℕ)) (.inr (c, 2)) = 3 := by
      fin_cases c <;> simp at hc <;> simp [pairThickness, ladderLabel, hc]
    obtain ⟨i, -, -, hi⟩ := exists_segment (twoCircles true 1 2 one_pos two_pos) r (.inr (c, 2))
      (by rw [pair_thickness, h3]; decide)
    exact thick_value _ 2 i (by rw [hi, pair_thickness, h3]; decide)
  rw [colouredMOYInvariant, ← (pairState rfl).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  rw [pair_mixed _ (pairState_symm rfl _ _),
    zero _ (1 : Fin 2) (congrFun (pairState_symm rfl _ _) 1),
    zero _ (0 : Fin 2) (congrFun (pairState_symm rfl _ _) 0),
    zero _ (0 : Fin 2) (congrFun (pairState_symm rfl _ _) 0)]
  simp [stateShift, stateDegree, baseShift, crossingSign, pair_positive, pair_colours,
    pairState, Fin.sum_univ_two]
  simp only [add_mul, ← T_add]
  norm_num
  abel

/-- For `gl_3` as well a kink of colour `1` leaves the value `[3]` of the unknot: the shift of a
crossing of equal colours grows with `N`. -/
theorem curl_invariant_three (b : Bool) :
    (curl b 1 one_pos).colouredMOYInvariant 3 = T 2 + T 0 + T (-2) := by
  rw [colouredMOYInvariant, curl_univ, Finset.sum_pair, curl_smoothing_three _ rfl,
    curl_thick_three _ rfl]
  · cases b <;>
      simp [stateShift, stateDegree, baseShift, crossingSign, curl_positive, leftColour,
        rightColour, Int.negOnePow_neg] <;>
      simp only [add_mul, ← T_add] <;>
      norm_num <;> abel
  · intro h
    simpa using congrArg (fun r => ((r 0 : Fin _) : ℕ)) h

/-- The smaller colour, and not a power of it, is the shift where colours `2` and `3` cross. -/
theorem overlap_shift_two_three :
    (overlap 2 3 two_pos three_pos).baseShift 7 0 = -2 ∧
      (overlap 2 3 two_pos three_pos).baseShift 7 1 = -2 := by
  simp [baseShift, leftColour, rightColour, leftStrand, rightStrand, DrawnDiagram.IsPositive,
    det2, intPoint, overlapTail, overlapHead]
  norm_num

/-- Linked circles of colours `1` and `2` for `gl_3`, where every ladder at both crossings
counts. -/
theorem hopf_link_mixed_three :
    (twoCircles true 1 2 one_pos two_pos).colouredMOYInvariant 3 =
      T (-6) + T (-4) + T (-4) + T (-2) + T (-2) + T 0 + T 0 + T 2 + T 4 := by
  rw [colouredMOYInvariant, ← (pairState rfl).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  rw [pair_mixed_three _ (pairState_symm rfl _ _),
    pair_mixed_three_second _ (pairState_symm rfl _ _),
    pair_mixed_three_first _ (pairState_symm rfl _ _),
    pair_mixed_three_both _ (pairState_symm rfl _ _)]
  simp [stateShift, stateDegree, baseShift, crossingSign, pair_positive, pair_colours,
    pairState, Fin.sum_univ_two, Int.negOnePow_neg]
  simp only [add_mul, ← T_add]
  norm_num
  abel

/-- The second move of Reidemeister between strands of colours `1` and `2`: for `gl_3` the circles
with one crossing changed have the value `[3] · [3]` of two separate circles. -/
theorem unlink_mixed_three :
    (twoCircles false 1 2 one_pos two_pos).colouredMOYInvariant 3 =
      (T 2 + T 0 + T (-2)) * (T 2 + T 0 + T (-2)) := by
  rw [colouredMOYInvariant, ← (pairState rfl).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  rw [pair_mixed_three _ (pairState_symm rfl _ _),
    pair_mixed_three_second _ (pairState_symm rfl _ _),
    pair_mixed_three_first _ (pairState_symm rfl _ _),
    pair_mixed_three_both _ (pairState_symm rfl _ _)]
  simp [stateShift, stateDegree, baseShift, crossingSign, pair_positive, pair_colours,
    pairState, Fin.sum_univ_two, Int.negOnePow_neg]
  simp only [mul_add, add_mul, ← T_add]
  norm_num
  abel

end ColouredInvariantSanity

end GlFoam
