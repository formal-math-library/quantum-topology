/-
Weight polynomials of compactly supported cohomology at `t = -1`.
-/
import Canon.Lemmas.PlaneCurve.WeightSeriesEval
import Canon.Lemmas.StatementNotions.CompactSupport.Euler

/-!
# Weight polynomials of compactly supported cohomology at `t = -1`

For a space whose homology and compactly supported cohomology are of finite type with equal
Euler characteristics, every exhaustive filtration by non-negative weights has at `t = -1` that
Euler characteristic as weight polynomial, and on a compact space the dimensions of the degrees
are the Betti numbers.

## Main results

* `StatementNotions.finsum_finrank_eq_of_hasEulerCharacteristic`.
* `StatementNotions.eval_neg_one_weightPolynomial_of_hasEulerCharacteristic`.
* `StatementNotions.finrank_compactSupportCohomology_eq_bettiNumber`.
* `StatementNotions.bettiNumber_lt_aleph0_and_eq_zero`.
-/

open Module

namespace StatementNotions

open AlgebraicTopology

/-- The finite sum may be written as a sum over all degrees. -/
theorem finsum_finrank_eq_of_hasEulerCharacteristic {V : ℕ → Type} [∀ n, AddCommGroup (V n)]
    [∀ n, Module ℚ (V n)] {e : ℤ} (h : HasEulerCharacteristic ℚ V e) :
    ∑ᶠ i : ℕ, (-1) ^ i * (finrank ℚ (V i) : ℤ) = e := by
  obtain ⟨-, N, hN, rfl⟩ := h
  refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra hlt
  have := hN i (not_lt.1 hlt)
  exact hi (by simp [finrank_zero_of_subsingleton])

/-- An exhaustive filtration by non-negative weights has at `t = -1` the alternating sum. -/
theorem eval_neg_one_weightPolynomial_of_hasEulerCharacteristic {V : ℕ → Type}
    [∀ n, AddCommGroup (V n)] [∀ n, Module ℚ (V n)] {e : ℤ} (h : HasEulerCharacteristic ℚ V e)
    (W : ∀ i, IncreasingFiltration ℚ (V i)) (hW : ∀ i, ∃ k, W i k = ⊤) :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1) (IncreasingFiltration.weightPolynomial W) =
      ∑ᶠ i : ℕ, (-1) ^ i * (finrank ℚ (V i) : ℤ) := by
  rw [finsum_finrank_eq_of_hasEulerCharacteristic h]
  obtain ⟨hfin, N, hN, he⟩ := h
  rw [IncreasingFiltration.eval_neg_one_weightPolynomial W N hN hW, he]

/-- On a compact space with homology of finite type the dimensions of the compactly supported
cohomology are the Betti numbers. -/
theorem finrank_compactSupportCohomology_eq_bettiNumber {X : Type} [TopologicalSpace X]
    [CompactSpace X] {N : ℕ} (h : IsHomologyFinite X N) (k : ℕ) :
    finrank ℚ (compactSupportCohomology ℚ X ℚ k) = (bettiNumber k X).toNat := by
  obtain ⟨e⟩ := nonempty_compactSupportCohomology_equiv_of_compactSpace ℚ ℚ X k
  rw [← e.finrank_eq, h.finrank_singularCohomologyB_rat]

/-- The Betti numbers of a space with homology of finite type are finite, and zero from the bound
on. -/
theorem bettiNumber_lt_aleph0_and_eq_zero {X : Type} [TopologicalSpace X] {N : ℕ}
    (h : IsHomologyFinite X N) (i : ℕ) :
    bettiNumber i X < Cardinal.aleph0 ∧ (N ≤ i → bettiNumber i X = 0) := by
  refine ⟨?_, fun hi => have := h.2 i hi; bettiNumber_eq_zero_of_subsingleton i X⟩
  have := h.1 i
  rw [bettiNumber_eq_rank]
  exact rank_lt_aleph0 ℤ _

end StatementNotions
