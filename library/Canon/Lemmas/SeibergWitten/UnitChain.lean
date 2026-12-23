/-
A continuous homotopy of unit vector fields on a compact set is followed by a chain of smooth
unit vector fields, consecutive ones never antipodal.
-/
import Canon.Lemmas.Manifold.HomotopyChain
import Canon.Lemmas.SeibergWitten.Direction

/-!
# Chains of smooth unit maps along a homotopy

Maps to the unit sphere of `ℝ³` are functions with values in `Fin 3 → ℝ` of scalar square one.

## Main results

* `SeibergWitten.dotProduct_pos_of_abs_sub_lt`: vectors whose coordinates are within `ε ≤ 1/16`
  of those of unit vectors, themselves within `ε` of each other, have positive scalar product.
* `SeibergWitten.exists_unit_chain_of_continuousOn`: let `N t`, `0 ≤ t ≤ 1`, be a homotopy of
  unit maps, continuous on `[0, 1] × K` for a compact subset `K` of a manifold, between the
  restrictions to `K` of two smooth unit maps `n₀` and `n₁`.  Then there are an open set `W`
  containing `K` and maps `G 0 = n₀, G 1, …, G m = n₁` which are smooth and of unit length on
  `W`, with `G i` and `G (i + 1)` nowhere antipodal on `W`.
-/

open scoped Manifold ContDiff Topology Matrix
open Set

namespace SeibergWitten

/-- Vectors of `ℝ³` near nearby unit vectors have positive scalar product: if the coordinates of
`a` are within `ε` of those of the unit vector `N`, those of `b` within `ε` of those of `N'`, and
those of `N'` within `ε` of those of `N`, with `ε ≤ 1/16`, then `a ⬝ᵥ b > 0`. -/
theorem dotProduct_pos_of_abs_sub_lt {a b N N' : Fin 3 → ℝ} {ε : ℝ} (hε : ε ≤ 1 / 16)
    (hN : N ⬝ᵥ N = 1) (ha : ∀ j, |a j - N j| < ε) (hb : ∀ j, |b j - N' j| < ε)
    (hNN : ∀ j, |N' j - N j| < ε) : 0 < a ⬝ᵥ b := by
  have hε0 : 0 < ε := lt_of_le_of_lt (abs_nonneg _) (ha 0)
  have hN1 : ∀ j, |N j| ≤ 1 := by
    intro j
    rw [dotProduct, Fin.sum_univ_three] at hN
    rw [abs_le]
    constructor <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      nlinarith [sq_nonneg (N 0), sq_nonneg (N 1), sq_nonneg (N 2)]
  have key : ∀ j, N j * N j - (3 * ε + 2 * ε ^ 2) ≤ a j * b j := by
    intro j
    obtain ⟨α, hα⟩ : ∃ α, a j = N j + α := ⟨a j - N j, by ring⟩
    obtain ⟨β, hβ⟩ : ∃ β, b j = N j + β := ⟨b j - N j, by ring⟩
    have hα1 : |α| < ε := by
      have : α = a j - N j := by rw [hα]; ring
      rw [this]; exact ha j
    have hβ1 : |β| < 2 * ε := by
      have : β = (b j - N' j) + (N' j - N j) := by rw [hβ]; ring
      rw [this]
      calc |b j - N' j + (N' j - N j)| ≤ |b j - N' j| + |N' j - N j| := abs_add_le _ _
        _ < ε + ε := add_lt_add (hb j) (hNN j)
        _ = 2 * ε := by ring
    rw [hα, hβ]
    have e1 : (N j + α) * (N j + β) = N j * N j + N j * β + α * N j + α * β := by ring
    rw [e1]
    have b1 : |N j * β| ≤ 2 * ε := by
      rw [abs_mul]
      calc |N j| * |β| ≤ 1 * (2 * ε) := mul_le_mul (hN1 j) hβ1.le (abs_nonneg _) zero_le_one
        _ = 2 * ε := one_mul _
    have b2 : |α * N j| ≤ ε := by
      rw [abs_mul]
      calc |α| * |N j| ≤ ε * 1 := mul_le_mul hα1.le (hN1 j) (abs_nonneg _) hε0.le
        _ = ε := mul_one _
    have b3 : |α * β| ≤ 2 * ε ^ 2 := by
      rw [abs_mul]
      calc |α| * |β| ≤ ε * (2 * ε) := mul_le_mul hα1.le hβ1.le (abs_nonneg _) hε0.le
        _ = 2 * ε ^ 2 := by ring
    have c1 := (abs_le.1 b1).1
    have c2 := (abs_le.1 b2).1
    have c3 := (abs_le.1 b3).1
    linarith
  rw [dotProduct, Fin.sum_univ_three]
  rw [dotProduct, Fin.sum_univ_three] at hN
  have k0 := key 0
  have k1 := key 1
  have k2 := key 2
  nlinarith [hε0, hε]

/-- The scalar square of a vector of `ℝ³` is the sum of the squares of its coordinates. -/
theorem dotProduct_self_eq_sum_sq (a : Fin 3 → ℝ) : a ⬝ᵥ a = ∑ j, a j ^ 2 := by
  simp only [dotProduct, sq]

/-- A vector of `ℝ³` with positive scalar square, divided by its Euclidean norm, has scalar
square one. -/
theorem inv_sqrt_smul_dotProduct_self {a : Fin 3 → ℝ} (ha : 0 < a ⬝ᵥ a) :
    ((Real.sqrt (∑ j, a j ^ 2))⁻¹ • a) ⬝ᵥ ((Real.sqrt (∑ j, a j ^ 2))⁻¹ • a) = 1 := by
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← dotProduct_self_eq_sum_sq,
    ← mul_assoc, ← mul_inv, Real.mul_self_sqrt ha.le, inv_mul_cancel₀ ha.ne']

/-- A unit vector of `ℝ³` divided by its Euclidean norm is itself. -/
theorem inv_sqrt_smul_of_dotProduct_self_eq_one {a : Fin 3 → ℝ} (ha : a ⬝ᵥ a = 1) :
    (Real.sqrt (∑ j, a j ^ 2))⁻¹ • a = a := by
  rw [← dotProduct_self_eq_sum_sq, ha, Real.sqrt_one, inv_one, one_smul]

/-- Two vectors of `ℝ³` with positive scalar product, each divided by its Euclidean norm, are
not antipodal: one plus their scalar product is positive. -/
theorem one_add_inv_sqrt_smul_dotProduct_pos {a b : Fin 3 → ℝ} (hab : 0 < a ⬝ᵥ b) :
    0 < 1 + ((Real.sqrt (∑ j, a j ^ 2))⁻¹ • a) ⬝ᵥ ((Real.sqrt (∑ j, b j ^ 2))⁻¹ • b) := by
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have h1 : 0 ≤ (Real.sqrt (∑ j, a j ^ 2))⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  have h2 : 0 ≤ (Real.sqrt (∑ j, b j ^ 2))⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  have h3 : 0 ≤ (Real.sqrt (∑ j, a j ^ 2))⁻¹ * ((Real.sqrt (∑ j, b j ^ 2))⁻¹ * a ⬝ᵥ b) :=
    mul_nonneg h1 (mul_nonneg h2 hab.le)
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]

/-- **Chain of smooth unit maps along a homotopy.** Let `K` be a compact subset of a σ-compact
Hausdorff smooth manifold `M`, and `N t`, `0 ≤ t ≤ 1`, a homotopy of maps to the unit sphere of
`ℝ³` which is continuous on `[0, 1] × K`; nothing is asked of it off `K`.  Let `n₀` and `n₁` be
smooth unit maps on `M` which agree on `K` with `N 0` and `N 1`.  Then there are an open set `W`
containing `K`, a number `m` and maps `G 0 = n₀, G 1, …, G m = n₁` such that every `G i` with
`i ≤ m` is smooth and of unit length on `W`, and `G i` and `G (i + 1)` are nowhere antipodal on
`W` for `i < m`: there `1 + G i ⬝ᵥ G (i + 1) > 0`. -/
theorem exists_unit_chain_of_continuousOn {K : Set M} (hK : IsCompact K)
    {N : ℝ → M → Fin 3 → ℝ}
    (hN : ContinuousOn (fun p : ℝ × M => N p.1 p.2) (Icc 0 1 ×ˢ K))
    (hN1 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, N t y ⬝ᵥ N t y = 1)
    {n₀ n₁ : M → Fin 3 → ℝ} (hn₀ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n₀)
    (hn₁ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n₁) (h₀ : ∀ x, n₀ x ⬝ᵥ n₀ x = 1)
    (h₁ : ∀ x, n₁ x ⬝ᵥ n₁ x = 1) (hK₀ : ∀ y ∈ K, N 0 y = n₀ y) (hK₁ : ∀ y ∈ K, N 1 y = n₁ y) :
    ∃ (m : ℕ) (G : ℕ → M → Fin 3 → ℝ) (W : Set M), IsOpen W ∧ K ⊆ W ∧ G 0 = n₀ ∧ G m = n₁ ∧
      (∀ i ≤ m, ContMDiffOn I 𝓘(ℝ, Fin 3 → ℝ) ∞ (G i) W ∧ ∀ y ∈ W, G i y ⬝ᵥ G i y = 1) ∧
      ∀ i < m, ∀ y ∈ W, 0 < 1 + G i y ⬝ᵥ G (i + 1) y := by
  classical
  obtain ⟨m, g, hm, hg, hgN, hNN⟩ :=
    Manifold.exists_chain_contMDiff_of_continuousOn I hK hN (ε := 1 / 16) (by norm_num)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  -- the chain with the two given maps at its ends
  let g' : ℕ → M → Fin 3 → ℝ := fun i => if i = 0 then n₀ else if i = m then n₁ else g i
  have hg' : ∀ i, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (g' i) := by
    intro i
    by_cases h0 : i = 0
    · simpa only [g', if_pos h0] using hn₀
    · by_cases h1 : i = m
      · simpa only [g', if_neg h0, if_pos h1] using hn₁
      · simpa only [g', if_neg h0, if_neg h1] using hg i
  have hmem : ∀ i ≤ m, ((i : ℝ) / m) ∈ Icc (0 : ℝ) 1 := by
    intro i hi
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hmR]
    exact_mod_cast hi
  have hg'N : ∀ i ≤ m, ∀ y ∈ K, ∀ j, |g' i y j - N ((i : ℝ) / m) y j| < 1 / 16 := by
    intro i hi y hy j
    by_cases h0 : i = 0
    · subst h0
      simp only [g', if_true, Nat.cast_zero, zero_div, hK₀ y hy, sub_self, abs_zero]
      norm_num
    · by_cases h1 : i = m
      · subst h1
        simp only [g', if_neg h0, if_true, div_self hmR.ne', hK₁ y hy, sub_self, abs_zero]
        norm_num
      · simp only [g', if_neg h0, if_neg h1]
        have := hgN i hi y hy
        exact lt_of_le_of_lt (by simpa using norm_le_pi_norm (g i y - N ((i : ℝ) / m) y) j) this
  have hNN' : ∀ i < m, ∀ y ∈ K, ∀ j,
      |N (((i + 1 : ℕ) : ℝ) / m) y j - N ((i : ℝ) / m) y j| < 1 / 16 := by
    intro i hi y hy j
    have := hNN i hi y hy
    exact lt_of_le_of_lt
      (by simpa using norm_le_pi_norm (N (((i + 1 : ℕ) : ℝ) / m) y - N ((i : ℝ) / m) y) j) this
  -- scalar products on `K`
  have hpos : ∀ i < m, ∀ y ∈ K, 0 < g' i y ⬝ᵥ g' (i + 1) y := fun i hi y hy =>
    dotProduct_pos_of_abs_sub_lt (le_refl _) (hN1 _ (hmem i hi.le) y hy) (hg'N i hi.le y hy)
      (hg'N (i + 1) hi y hy) (hNN' i hi y hy)
  have hself : ∀ i ≤ m, ∀ y ∈ K, 0 < g' i y ⬝ᵥ g' i y := fun i hi y hy =>
    dotProduct_pos_of_abs_sub_lt (le_refl _) (hN1 _ (hmem i hi) y hy) (hg'N i hi y hy)
      (hg'N i hi y hy) (fun j => by simp)
  have hcont : ∀ i k, Continuous fun y => g' i y ⬝ᵥ g' k y := by
    intro i k
    simp only [dotProduct]
    exact continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp (hg' i).continuous).mul
        ((continuous_apply j).comp (hg' k).continuous)
  let W : Set M := (⋂ i ∈ Finset.range (m + 1), {y | 0 < g' i y ⬝ᵥ g' i y}) ∩
    ⋂ i ∈ Finset.range m, {y | 0 < g' i y ⬝ᵥ g' (i + 1) y}
  have hW : IsOpen W :=
    (isOpen_biInter_finset fun i _ => isOpen_lt continuous_const (hcont i i)).inter
      (isOpen_biInter_finset fun i _ => isOpen_lt continuous_const (hcont i (i + 1)))
  have hWself : ∀ i ≤ m, ∀ y ∈ W, 0 < g' i y ⬝ᵥ g' i y := by
    intro i hi y hy
    have := hy.1
    simp only [mem_iInter, Finset.mem_range] at this
    exact this i (Nat.lt_succ_of_le hi)
  have hWpos : ∀ i < m, ∀ y ∈ W, 0 < g' i y ⬝ᵥ g' (i + 1) y := by
    intro i hi y hy
    have := hy.2
    simp only [mem_iInter, Finset.mem_range] at this
    exact this i hi
  refine ⟨m, fun i y => (Real.sqrt (∑ j, g' i y j ^ 2))⁻¹ • g' i y, W, hW, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    refine ⟨?_, ?_⟩
    · simp only [mem_iInter, Finset.mem_range]
      exact fun i hi => hself i (Nat.le_of_lt_succ hi) y hy
    · simp only [mem_iInter, Finset.mem_range]
      exact fun i hi => hpos i hi y hy
  · funext y
    simp only [g', if_true]
    exact inv_sqrt_smul_of_dotProduct_self_eq_one (h₀ y)
  · funext y
    by_cases h0 : m = 0
    · exact absurd h0 hm.ne'
    · simp only [g', if_neg h0, if_true]
      exact inv_sqrt_smul_of_dotProduct_self_eq_one (h₁ y)
  · intro i hi
    refine ⟨fun y hy => ?_, fun y hy => inv_sqrt_smul_dotProduct_self (hWself i hi y hy)⟩
    have hne : ∑ j, g' i y j ^ 2 ≠ 0 := by
      rw [← dotProduct_self_eq_sum_sq]
      exact (hWself i hi y hy).ne'
    exact ((contDiffAt_inv_sqrt_smul hne).comp_contMDiffAt (hg' i y)).contMDiffWithinAt
  · intro i hi y hy
    exact one_add_inv_sqrt_smul_dotProduct_pos (hWpos i hi y hy)

end SeibergWitten
