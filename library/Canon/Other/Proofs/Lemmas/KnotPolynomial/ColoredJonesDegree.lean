import Canon.Other.Proofs.Lemmas.KnotPolynomial.AdequateLinkDegrees

/-!
# The extreme degrees of the coloured Jones polynomials of a knot diagram

The extreme degrees in `q` add up under products, and for a knot diagram those of the coloured
Jones polynomials grow at most quadratically in the colour, since no term of a cable's bracket is
beyond that of its all-`A` or all-`B` state.

## Main results

* `Canon.maxQDegree_mul`, `Canon.minQDegree_mul`
* `Canon.LinkDiagram.exists_abs_maxQDegree_le`, `Canon.LinkDiagram.exists_abs_minQDegree_le`
-/

noncomputable section

namespace Canon

open LaurentPolynomial Finset

/-- A non-zero Laurent polynomial has a highest term, at its degree. -/
theorem exists_hasTopTerm_of_ne_zero {f : ℤ[T;T⁻¹]} (hf : f ≠ 0) :
    ∃ a, a ≠ 0 ∧ HasTopTerm f (f.degree.unbotD 0) a := by
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.1 (degree_eq_bot_iff.not.2 hf)
  have hd' : f.coeff.support.max = ((d : ℤ) : WithBot ℤ) := hd.symm
  rw [← hd, WithBot.unbotD_coe]
  refine ⟨f.coeff d, Finsupp.mem_support_iff.1 (Finset.mem_of_max hd'),
    fun e he => by_contra fun h => ?_, rfl⟩
  have := Finset.le_max_of_eq (Finsupp.mem_support_iff.2 h) hd'
  exact absurd he (not_lt.2 this)

/-- The degree of a product of non-zero Laurent polynomials is the sum of the degrees. -/
theorem unbotD_degree_mul {f g : ℤ[T;T⁻¹]} (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).degree.unbotD 0 = f.degree.unbotD 0 + g.degree.unbotD 0 := by
  obtain ⟨a, ha, hfa⟩ := exists_hasTopTerm_of_ne_zero hf
  obtain ⟨b, hb, hgb⟩ := exists_hasTopTerm_of_ne_zero hg
  rw [(hfa.mul hgb).degree_eq (mul_ne_zero ha hb), WithBot.unbotD_coe]

/-- The highest degree in `q` of a product is the sum of those of the factors. -/
theorem maxQDegree_mul {f g : ℤ[T;T⁻¹]} (hf : f ≠ 0) (hg : g ≠ 0) :
    maxQDegree (f * g) = maxQDegree f + maxQDegree g := by
  have hne : ∀ p : ℤ[T;T⁻¹], p ≠ 0 → invert p ≠ 0 := fun p hp => by simpa using hp
  rw [maxQDegree, maxQDegree, maxQDegree, map_mul, unbotD_degree_mul (hne f hf) (hne g hg),
    Int.cast_add, add_div]

/-- The lowest degree in `q` of a product is the sum of those of the factors. -/
theorem minQDegree_mul {f g : ℤ[T;T⁻¹]} (hf : f ≠ 0) (hg : g ≠ 0) :
    minQDegree (f * g) = minQDegree f + minQDegree g := by
  rw [minQDegree, minQDegree, minQDegree, unbotD_degree_mul hf hg, Int.cast_add, neg_add, add_div]

/-- The quantum integer of a positive colour is not zero. -/
theorem bracketQInt_ne_zero {n : ℕ} (hn : 1 ≤ n) : bracketQInt n ≠ 0 :=
  (hasTopTerm_bracketQInt hn).ne_zero one_ne_zero

namespace LinkDiagram

variable {D : LinkDiagram}

/-- The highest exponent of `A` in the coloured Jones polynomial of a knot diagram is at most
quadratic in the colour. -/
theorem exists_degree_coloredJones_le (hD : D.IsKnotDiagram) :
    ∃ C : ℤ, ∀ n : ℕ, 1 ≤ n → (D.coloredJones n).degree.unbotD 0 ≤ C * (n : ℤ) ^ 2 := by
  refine ⟨|D.writhe| + D.numCrossings + 2 * D.stateCircles ∅, fun n hn => ?_⟩
  obtain ⟨a, ha, hJ⟩ := exists_hasTopTerm_of_ne_zero (coloredJones_ne_zero hD hn)
  refine (le_of_not_gt fun h => ha (hJ.2.symm.trans
    ((hasTopTerm_coloredJones_le hD hn).1 _ h))).trans ?_
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  push_cast [Nat.add_sub_cancel]
  nlinarith [abs_nonneg D.writhe, neg_abs_le D.writhe, le_abs_self D.writhe,
    mul_nonneg (sq_nonneg (N : ℤ)) (abs_nonneg D.writhe),
    mul_nonneg (by positivity : (0 : ℤ) ≤ (N : ℤ)) (abs_nonneg D.writhe),
    mul_nonneg (by positivity : (0 : ℤ) ≤ (N : ℤ)) (by positivity : (0 : ℤ) ≤ (D.numCrossings : ℤ)),
    mul_nonneg (sq_nonneg ((N : ℤ)))
      (by positivity : (0 : ℤ) ≤ ((D.stateCircles ∅ : ℕ) : ℤ))]

/-- The lowest degree in `q` of a knot diagram's coloured Jones polynomial is at least minus a
quadratic function of the colour, and the highest at most one. -/
theorem exists_neg_le_minQDegree_and_maxQDegree_le (hD : D.IsKnotDiagram) :
    ∃ C : ℚ, ∀ n : ℕ, 1 ≤ n → -(C * (n : ℚ) ^ 2) ≤ minQDegree (D.coloredJones n) ∧
      maxQDegree (D.coloredJones n) ≤ C * (n : ℚ) ^ 2 := by
  have hD' : D.mirror.IsKnotDiagram := by
    obtain ⟨κ, -⟩ := exists_coloredBracket_mirror (D := D)
    have := Fintype.card_congr κ
    rw [UnorientedDiagram.card_component_eq_numComponents,
      UnorientedDiagram.card_component_eq_numComponents] at this
    exact this.symm.trans hD
  obtain ⟨C, hC⟩ := exists_degree_coloredJones_le hD
  obtain ⟨C', hC'⟩ := exists_degree_coloredJones_le hD'
  refine ⟨(max C C' : ℤ) / 4, fun n hn => ?_⟩
  have hsq : (0 : ℤ) ≤ (n : ℤ) ^ 2 := by positivity
  have h₁ : (((D.coloredJones n).degree.unbotD 0 : ℤ) : ℚ) ≤ (max C C' : ℤ) * (n : ℚ) ^ 2 := by
    exact_mod_cast (hC n hn).trans (mul_le_mul_of_nonneg_right (le_max_left C C') hsq)
  have h₂ : (((invert (D.coloredJones n)).degree.unbotD 0 : ℤ) : ℚ) ≤
      (max C C' : ℤ) * (n : ℚ) ^ 2 := by
    rw [← coloredJones_mirror]
    exact_mod_cast (hC' n hn).trans (mul_le_mul_of_nonneg_right (le_max_right C C') hsq)
  constructor
  · rw [minQDegree]; linarith
  · rw [maxQDegree]; linarith

/-- The lowest exponent of a non-zero polynomial is not above the highest. -/
theorem minQDegree_le_maxQDegree {f : ℤ[T;T⁻¹]} (hf : f ≠ 0) : minQDegree f ≤ maxQDegree f := by
  obtain ⟨a, ha, h⟩ := exists_hasTopTerm_of_ne_zero hf
  obtain ⟨b, hb, h'⟩ := exists_hasTopTerm_of_ne_zero (f := invert f) (by simpa using hf)
  have key : -((invert f).degree.unbotD 0) ≤ f.degree.unbotD 0 := by
    by_contra hne
    refine hb (h'.2.symm.trans ?_)
    rw [invert_apply]
    exact h.1 _ (not_le.1 hne)
  have key' : -(((invert f).degree.unbotD 0 : ℤ) : ℚ) ≤ ((f.degree.unbotD 0 : ℤ) : ℚ) := by
    exact_mod_cast key
  rw [minQDegree, maxQDegree]
  linarith

/-- The highest degree in `q` of a knot diagram's coloured Jones polynomial is at most quadratic
in the colour in absolute value. -/
theorem exists_abs_maxQDegree_le (hD : D.IsKnotDiagram) :
    ∃ C : ℚ, ∀ n : ℕ, 1 ≤ n → |maxQDegree (D.coloredJones n)| ≤ C * (n : ℚ) ^ 2 := by
  obtain ⟨C, hC⟩ := exists_neg_le_minQDegree_and_maxQDegree_le hD
  exact ⟨C, fun n hn => abs_le.2
    ⟨(hC n hn).1.trans (minQDegree_le_maxQDegree (coloredJones_ne_zero hD hn)), (hC n hn).2⟩⟩

/-- The lowest degree in `q` of a knot diagram's coloured Jones polynomial is at most quadratic in
the colour in absolute value. -/
theorem exists_abs_minQDegree_le (hD : D.IsKnotDiagram) :
    ∃ C : ℚ, ∀ n : ℕ, 1 ≤ n → |minQDegree (D.coloredJones n)| ≤ C * (n : ℚ) ^ 2 := by
  obtain ⟨C, hC⟩ := exists_neg_le_minQDegree_and_maxQDegree_le hD
  exact ⟨C, fun n hn => abs_le.2
    ⟨(hC n hn).1, (minQDegree_le_maxQDegree (coloredJones_ne_zero hD hn)).trans (hC n hn).2⟩⟩

end LinkDiagram

end Canon

end
