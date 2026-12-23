import Canon.Lemmas.SmallIndexSubfactors.ReducedIndex.Restriction
import Canon.Lemmas.Subfactor.Gap.Graded
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Small weights of a standard λ-lattice

Since the squared weights are Jones values, a weight below `2` is `2 cos (π / n)`; below `√3`
only `1`, `√2` and the golden ratio are possible.

## Main results

* `SmallIndexSubfactors.exists_wt_eq_two_cos`: a weight below `2` is `2 cos (π / n)`, `n ≥ 3`.
* `SmallIndexSubfactors.wt_cases_of_sq_lt_three`: the weights below `√3`.
* `SmallIndexSubfactors.wt_eq_one_of_sq_lt_two`: a weight below `√2` is `1`.
* `SmallIndexSubfactors.wt_cases_of_lt`: the four weights below `89 / 50`.
* `SmallIndexSubfactors.wgraph_wt_two_le_or_eq_two_cos`: the dichotomy used on leaves.
-/

namespace SmallIndexSubfactors

open Real

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄}

/-- In a standard λ-lattice a weight is at least `2` or is `2 cos (π / n)` for some `n ≥ 3`. -/
theorem wgraph_wt_two_le_or_eq_two_cos (hst : L.IsStandard) (v : L.PrincipalVertex) :
    2 ≤ L.wgraph.wt v ∨ ∃ n : ℕ, 3 ≤ n ∧ L.wgraph.wt v = 2 * cos (π / n) := by
  have h1 := (L.isGraded_wgraph hst).one_le_wt v
  rcases four_le_wt_sq_or_eq_cos_sq hst v with h | ⟨n, hn, h⟩
  · exact Or.inl (by nlinarith)
  · refine Or.inr ⟨n, hn, ?_⟩
    have hc : 0 ≤ cos (π / n) := by
      refine cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
      · have : 0 ≤ π / (n : ℝ) := by positivity
        linarith [pi_pos]
      · exact div_le_div_of_nonneg_left pi_pos.le (by norm_num)
          (by exact_mod_cast (by omega : 2 ≤ n))
    refine (sq_eq_sq₀ (by linarith) (by linarith)).1 ?_
    rw [h]
    ring

/-- In a standard λ-lattice a weight below `2` is `2 cos (π / n)` for some `n ≥ 3`. -/
theorem exists_wt_eq_two_cos (hst : L.IsStandard) (v : L.PrincipalVertex)
    (hv : L.wgraph.wt v < 2) : ∃ n : ℕ, 3 ≤ n ∧ L.wgraph.wt v = 2 * cos (π / n) :=
  (wgraph_wt_two_le_or_eq_two_cos hst v).resolve_left hv.not_ge

/-- In a standard λ-lattice a weight below `√3` is `1`, `√2` or the golden ratio. -/
theorem wt_cases_of_sq_lt_three (hst : L.IsStandard) (v : L.PrincipalVertex)
    (hv : L.wgraph.wt v ^ 2 < 3) :
    L.wgraph.wt v = 1 ∨ L.wgraph.wt v = √2 ∨ L.wgraph.wt v = (1 + √5) / 2 := by
  have h1 := (L.isGraded_wgraph hst).one_le_wt v
  obtain ⟨n, hn, hw⟩ := exists_wt_eq_two_cos hst v (by nlinarith)
  have hn6 : n < 6 := by
    by_contra h6
    rw [not_lt] at h6
    have hle : π / n ≤ π / 6 :=
      div_le_div_of_nonneg_left pi_pos.le (by norm_num) (by exact_mod_cast h6)
    have hcos : cos (π / 6) ≤ cos (π / n) :=
      cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos]) hle
    rw [cos_pi_div_six] at hcos
    have h3 : (√3) ^ 2 = 3 := sq_sqrt (by norm_num)
    have h30 : 0 ≤ √3 := sqrt_nonneg 3
    nlinarith
  interval_cases n
  · left
    rw [hw, show ((3 : ℕ) : ℝ) = 3 by norm_num, cos_pi_div_three]
    norm_num
  · right; left
    rw [hw, show ((4 : ℕ) : ℝ) = 4 by norm_num, cos_pi_div_four]
    ring
  · right; right
    rw [hw, show ((5 : ℕ) : ℝ) = 5 by norm_num, cos_pi_div_five]
    ring

/-- In a standard λ-lattice a weight below `√2` is `1`. -/
theorem wt_eq_one_of_sq_lt_two (hst : L.IsStandard) (v : L.PrincipalVertex)
    (hv : L.wgraph.wt v ^ 2 < 2) : L.wgraph.wt v = 1 := by
  rcases wt_cases_of_sq_lt_three hst v (by linarith) with h | h | h
  · exact h
  · rw [h, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hv
    exact absurd hv (lt_irrefl _)
  · rw [h] at hv
    have h5 : (√5) ^ 2 = 5 := sq_sqrt (by norm_num)
    nlinarith [sqrt_nonneg 5]

/-- In a standard λ-lattice a weight is `1` or at least `√2`. -/
theorem wt_eq_one_or_sqrt_two_le (hst : L.IsStandard) (v : L.PrincipalVertex) :
    L.wgraph.wt v = 1 ∨ √2 ≤ L.wgraph.wt v := by
  by_cases h : L.wgraph.wt v ^ 2 < 2
  · exact Or.inl (wt_eq_one_of_sq_lt_two hst v h)
  · exact Or.inr (sqrt_le_iff.2
      ⟨by linarith [(L.isGraded_wgraph hst).one_le_wt v], not_lt.1 h⟩)

/-- In a standard λ-lattice a weight below `89 / 50` is `1`, `√2`, the golden ratio or `√3`. -/
theorem wt_cases_of_lt (hst : L.IsStandard) (v : L.PrincipalVertex)
    (hv : L.wgraph.wt v < 89 / 50) :
    L.wgraph.wt v = 1 ∨ L.wgraph.wt v = √2 ∨ L.wgraph.wt v = (1 + √5) / 2 ∨
      L.wgraph.wt v = √3 := by
  obtain ⟨n, hn, hw⟩ := exists_wt_eq_two_cos hst v (by linarith)
  have hn7 : n < 7 := by
    by_contra h7
    rw [not_lt] at h7
    have hle : π / n ≤ 449 / 1000 :=
      (div_le_div_of_nonneg_left pi_pos.le (by norm_num)
        (show (7 : ℝ) ≤ n by exact_mod_cast h7)).trans
        (by linarith [pi_lt_d4])
    have h0 : 0 ≤ π / (n : ℝ) := by positivity
    have hsq : (π / n) ^ 2 ≤ (449 / 1000) ^ 2 := pow_le_pow_left₀ h0 hle 2
    linarith [one_sub_sq_div_two_le_cos (x := π / n)]
  rcases (by omega : n = 6 ∨ n < 6) with h6 | h6
  · right; right; right
    rw [hw, h6, show ((6 : ℕ) : ℝ) = 6 by norm_num, cos_pi_div_six]
    ring
  · have h2 : L.wgraph.wt v ^ 2 < 3 := by
      rw [hw]
      interval_cases n
      · rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, cos_pi_div_three]
        norm_num
      · rw [show ((4 : ℕ) : ℝ) = 4 by norm_num, cos_pi_div_four, mul_pow, div_pow,
          sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      · rw [show ((5 : ℕ) : ℝ) = 5 by norm_num, cos_pi_div_five]
        nlinarith [sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), sqrt_nonneg 5]
    rcases wt_cases_of_sq_lt_three hst v h2 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))

end SmallIndexSubfactors
