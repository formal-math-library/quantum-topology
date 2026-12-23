import Canon.NumberTheory.Bernoulli.Algorithm
import Mathlib.NumberTheory.Bernoulli

namespace BernoulliAlgorithmSanity

/-- Agreement with Mathlib: the Akiyama–Tanigawa algorithm returns `bernoulli' n`
(`B₁ = +1/2`) for `n ≤ 4`.
Catalogue: nt-con-akiyama-tanigawa-algorithm. -/
theorem akiyamaTanigawaBernoulli_eq_bernoulli' :
    ∀ n ≤ 4, akiyamaTanigawaBernoulli n = bernoulli' n := by
  intro n hn
  interval_cases n <;>
    norm_num [akiyamaTanigawaBernoulli, bernoulli'_zero, bernoulli'_one, bernoulli'_two,
      bernoulli'_three, bernoulli'_four]

/-- Beyond Mathlib's tabulated range, the algorithm gives `B₅ = 0` and `B₆ = 1/42`.
Catalogue: nt-con-akiyama-tanigawa-algorithm. -/
theorem akiyamaTanigawaBernoulli_five_six :
    akiyamaTanigawaBernoulli 5 = 0 ∧ akiyamaTanigawaBernoulli 6 = 1 / 42 := by
  constructor <;> norm_num [akiyamaTanigawaBernoulli]

/-- Characterisation in its easiest instance (Kaneko's table): with the seed `1 / (m + 1)`,
row `1` is `1 / (m + 2)` in every column, and the interior entry is `a₃,₁ = 1/30`.
Catalogue: nt-con-akiyama-tanigawa-algorithm. -/
theorem akiyamaTanigawa_bernoulliSeed_rows :
    (∀ m : ℕ, akiyamaTanigawa (fun m : ℕ => 1 / ((m : ℚ) + 1)) 1 m = 1 / ((m : ℚ) + 2)) ∧
      akiyamaTanigawa (fun m : ℕ => 1 / ((m : ℚ) + 1)) 3 1 = 1 / 30 := by
  refine ⟨fun m => ?_, by norm_num⟩
  simp only [akiyamaTanigawa_succ, akiyamaTanigawa_zero, Nat.cast_add, Nat.cast_one]
  have h1 : (m : ℚ) + 1 ≠ 0 := by positivity
  have h2 : (m : ℚ) + 1 + 1 ≠ 0 := by positivity
  have h3 : (m : ℚ) + 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Degenerate case: a constant seed has row `1` identically zero.
Catalogue: nt-con-akiyama-tanigawa-algorithm. -/
theorem akiyamaTanigawa_const_one (c : ℚ) (m : ℕ) :
    akiyamaTanigawa (fun _ : ℕ => c) 1 m = 0 := by
  simp

/-- Test (Zagier, eq. (75)), plus the next value: `aₙ = 1, 5, 73, 1445, 33001`.
Catalogue: nt-con-ap-ry-numbers. -/
theorem aperyA_values :
    aperyA 0 = 1 ∧ aperyA 1 = 5 ∧ aperyA 2 = 73 ∧ aperyA 3 = 1445 ∧ aperyA 4 = 33001 := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> norm_num [aperyA, aperySolution]

/-- Test (Zagier, eq. (75)): `bₙ = 0, 6, 351/4, 62531/36`.
Catalogue: nt-con-ap-ry-numbers. -/
theorem aperyB_values :
    aperyB 0 = 0 ∧ aperyB 1 = 6 ∧ aperyB 2 = 351 / 4 ∧ aperyB 3 = 62531 / 36 := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> norm_num [aperyB, aperySolution]

/-- Characterisation: every `aperySolution u₀ u₁` satisfies Apéry's recursion
`(n + 1)³ uₙ₊₁ = (34n³ + 51n² + 27n + 5) uₙ - n³ uₙ₋₁` for all `n ≥ 1`.
Catalogue: nt-con-ap-ry-numbers. -/
theorem aperySolution_recursion (u₀ u₁ : ℚ) (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℚ) + 1) ^ 3 * aperySolution u₀ u₁ (n + 1) =
      (34 * (n : ℚ) ^ 3 + 51 * (n : ℚ) ^ 2 + 27 * n + 5) * aperySolution u₀ u₁ n -
        (n : ℚ) ^ 3 * aperySolution u₀ u₁ (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : ((k : ℚ) + 2) ^ 3 ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  rw [show k + 1 + 1 = k + 2 from rfl, aperySolution]
  field_simp
  ring

/-- Agreement with Apéry's closed form `aₙ = Σₖ C(n,k)² C(n+k,k)²` for `n ≤ 4`.
Catalogue: nt-con-ap-ry-numbers. -/
theorem aperyA_eq_binomial_sum :
    ∀ n ≤ 4, aperyA n =
      ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℚ) ^ 2 * ((n + k).choose k : ℚ) ^ 2) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := aperyA_values
  intro n hn
  interval_cases n <;> simp [Finset.sum_range_succ, Nat.choose, h0, h1, h2, h3, h4] <;> norm_num

end BernoulliAlgorithmSanity
