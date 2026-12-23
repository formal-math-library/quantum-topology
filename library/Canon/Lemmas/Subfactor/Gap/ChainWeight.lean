import Canon.Lemmas.Subfactor.Gap.Level
import Canon.Lemmas.PrincipalGraph.GapArithmetic

/-!
# The weights along a chain of a weighted graded graph

Along a chain of a weighted graded graph with eigenvalue `d` the eigenvector equation is the
three-term recursion of the Chebyshev polynomials, so the weight of the vertex of depth `k` is
`GapArithmetic.cheb d k` (`WGraph.IsGraded.wt_chain_eq_cheb`): it is `1`, `d`, `d² - 1` for
`k = 0, 1, 2`, it is the same in any two graphs with the same eigenvalue
(`WGraph.IsGraded.wt_chain_eq`), and it increases with `k` when `2 ≤ d`
(`WGraph.IsGraded.wt_chain_le_succ`). At the end of a chain the equation relates the weight one
level up to the last two weights of the chain (`WGraph.IsGraded.up_chain_top`).
-/

open GapArithmetic

namespace Subfactor.Gap

variable {V V₁ V₂ : Type*} {G : WGraph V} {G₁ : WGraph V₁} {G₂ : WGraph V₂} {d : ℝ}

/-- Below the length of a chain, each level consists of the vertex of the chain alone. -/
theorem WGraph.IsGraded.level_eq_of_isChainOf (h : G.IsGraded d) {n k : ℕ} {c : ℕ → V}
    (hc : G.IsChainOf n c) (hk : k < n) : G.level k = {c k} := by
  ext v
  rw [h.mem_level, Finset.mem_singleton]
  exact ⟨fun hv => (hc.1 k hk).2 v hv, fun hv => hv ▸ (hc.1 k hk).1⟩

/-- The eigenvector equation at the end of a chain. -/
theorem WGraph.IsGraded.up_chain_top (h : G.IsGraded d) {n : ℕ} {c : ℕ → V}
    (hc : G.IsChainOf (n + 2) c) : G.up (c (n + 1)) + G.wt (c n) = d * G.wt (c (n + 1)) := by
  have e := h.up_add_sum_level (hc.1 (n + 1) (by omega)).1
  rwa [h.level_eq_of_isChainOf hc (by omega : n < n + 2), Finset.sum_singleton, h.adj_comm,
    hc.2 n (by omega), Nat.cast_one, one_mul] at e

/-- The weights along a chain are the values at `d` of the Chebyshev polynomials. -/
theorem WGraph.IsGraded.wt_chain_eq_cheb (h : G.IsGraded d) {n : ℕ} {c : ℕ → V}
    (hc : G.IsChainOf n c) : ∀ k, k < n → G.wt (c k) = cheb d k := by
  intro k
  induction k using Nat.twoStepInduction with
  | zero =>
    intro hk
    rw [h.eq_base _ (hc.1 0 hk).1, h.wt_base, cheb_zero]
  | one =>
    intro hk
    have h0 : G.wt (c 0) = 1 := by rw [h.eq_base _ (hc.1 0 (by omega)).1, h.wt_base]
    have e := h.eigen (c 0) (G.level 1) fun w hw => by
      rw [h.mem_level]
      have := (hc.1 0 (by omega)).1
      omega
    rw [h.level_eq_of_isChainOf hc hk, Finset.sum_singleton, hc.2 0 hk, h0] at e
    rw [cheb_one]
    simpa using e
  | more k ih1 ih2 =>
    intro hk
    have hk' : k + 1 + 1 < n := hk
    have e := h.up_add_sum_level (hc.1 (k + 1) (by omega)).1
    rw [WGraph.up, (hc.1 (k + 1) (by omega)).1, h.level_eq_of_isChainOf hc hk',
      h.level_eq_of_isChainOf hc (by omega : k < n), Finset.sum_singleton, Finset.sum_singleton,
      hc.2 (k + 1) hk', h.adj_comm (c (k + 1)) (c k), hc.2 k (by omega), ih1 (by omega),
      ih2 (by omega), Nat.cast_one, one_mul, one_mul] at e
    rw [cheb_add_two]
    linarith

/-- The base vertex of a chain has weight `1`. -/
theorem WGraph.IsGraded.wt_chain_zero (h : G.IsGraded d) {n : ℕ} {c : ℕ → V}
    (hc : G.IsChainOf (n + 1) c) : G.wt (c 0) = 1 := by
  rw [h.wt_chain_eq_cheb hc 0 (by omega), cheb_zero]

/-- The vertex of depth `1` of a chain has weight `d`. -/
theorem WGraph.IsGraded.wt_chain_one (h : G.IsGraded d) {n : ℕ} {c : ℕ → V}
    (hc : G.IsChainOf (n + 2) c) : G.wt (c 1) = d := by
  rw [h.wt_chain_eq_cheb hc 1 (by omega), cheb_one]

/-- The vertex of depth `2` of a chain has weight `d² - 1`. -/
theorem WGraph.IsGraded.wt_chain_two (h : G.IsGraded d) {n : ℕ} {c : ℕ → V}
    (hc : G.IsChainOf (n + 3) c) : G.wt (c 2) = d ^ 2 - 1 := by
  rw [h.wt_chain_eq_cheb hc 2 (by omega), cheb_two]

/-- The weights along the chains of two graphs with the same eigenvalue agree. -/
theorem WGraph.IsGraded.wt_chain_eq (h₁ : G₁.IsGraded d) (h₂ : G₂.IsGraded d) {n k : ℕ}
    {c₁ : ℕ → V₁} {c₂ : ℕ → V₂} (hc₁ : G₁.IsChainOf n c₁) (hc₂ : G₂.IsChainOf n c₂)
    (hk : k < n) : G₁.wt (c₁ k) = G₂.wt (c₂ k) := by
  rw [h₁.wt_chain_eq_cheb hc₁ k hk, h₂.wt_chain_eq_cheb hc₂ k hk]

/-- For `2 ≤ d` the values at `d` of the Chebyshev polynomials are nonnegative and increase. -/
private theorem cheb_nonneg_and_le_succ (hd : 2 ≤ d) (k : ℕ) :
    0 ≤ cheb d k ∧ cheb d k ≤ cheb d (k + 1) := by
  induction k with
  | zero =>
    rw [cheb_zero, cheb_one]
    exact ⟨zero_le_one, by linarith⟩
  | succ k ih =>
    refine ⟨ih.1.trans ih.2, ?_⟩
    rw [cheb_add_two]
    nlinarith [mul_nonneg (sub_nonneg.2 hd) (ih.1.trans ih.2)]

/-- The weights increase along a chain when `2 ≤ d`. -/
theorem WGraph.IsGraded.wt_chain_le_succ (h : G.IsGraded d) (hd : 2 ≤ d) {n k : ℕ}
    {c : ℕ → V} (hc : G.IsChainOf n c) (hk : k + 1 < n) : G.wt (c k) ≤ G.wt (c (k + 1)) := by
  rw [h.wt_chain_eq_cheb hc k (by omega), h.wt_chain_eq_cheb hc (k + 1) hk]
  exact (cheb_nonneg_and_le_succ hd k).2

end Subfactor.Gap
