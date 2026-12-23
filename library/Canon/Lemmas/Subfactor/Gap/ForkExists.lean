import Canon.Lemmas.Subfactor.Gap.ChainSucc
import Canon.Lemmas.Subfactor.Gap.ChainWeight
import Canon.Lemmas.Subfactor.Gap.Double
import Canon.Lemmas.Subfactor.Gap.Star
import Canon.Lemmas.Subfactor.Gap.StarTwo

/-!
# The first branch point of a weighted graded graph is a fork

A weighted graded graph with eigenvalue `d`, `4 < d² < (5 + √13) / 2`, that is a chain up to
depth `n + 2` and not up to depth `n + 3` has exactly two vertices of depth `n + 2`, each joined
to the end of the chain by one edge: the next level is not empty because the weights increase
along the chain, it has at most two vertices, every vertex of it is joined to the end of the
chain, by one edge only, and one vertex alone would prolong the chain.

## Main statements

* `Subfactor.Gap.WGraph.IsGraded.exists_isFork`: the first branch point is a fork.
-/

open Finset

namespace Subfactor.Gap

variable {V : Type*} {G : WGraph V} {d : ℝ}

/-- A graph that is a chain up to depth `n + 2` and not up to depth `n + 3`
forks at depth `n + 2`. -/
theorem WGraph.IsGraded.exists_isFork (h : G.IsGraded d) (hd0 : 0 < d) (hd : 4 < d ^ 2)
    (hd' : d ^ 2 < (5 + √13) / 2) {n : ℕ} {c : ℕ → V} (hc : G.IsChainOf (n + 2) c)
    (hn : ¬ G.IsChain (n + 3)) : ∃ P Q, G.IsFork n c P Q := by
  classical
  have hd2 : 2 < d := by nlinarith
  have hd5 : d ^ 2 < 5 := by
    have e1 : √13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
    have e2 : 0 ≤ √13 := Real.sqrt_nonneg 13
    nlinarith
  -- every vertex of the next level is joined to the end of the chain by one edge
  have hadj : ∀ w, G.depth w = n + 2 → G.adj (c (n + 1)) w = 1 := fun w hw => by
    have h1 : G.adj (c (n + 1)) w ≠ 0 := h.adj_chain_top_ne_zero hc hw
    have hne : c n ≠ w := fun e => by
      have := (hc.1 n (by omega)).1
      rw [e] at this
      omega
    have h2 : G.adj (c (n + 1)) w ≤ 1 :=
      h.adj_le_one hd0 hd5 (x := c n) (by rw [hc.2 n (by omega)]; exact one_ne_zero) hne
    omega
  -- the next level has at most two vertices
  have hle : (G.level (n + 2)).card ≤ 2 := by
    rcases n with _ | n
    · exact h.card_level_two_le_two hd0 hd hd' hc
    · exact h.card_level_le_two hd0 hd hd' hc
  -- it is not a single vertex
  have hne1 : (G.level (n + 2)).card ≠ 1 := fun h1 => by
    refine hn ((h.isChain_succ_iff hc).2 ?_)
    rw [sum_congr rfl fun w hw => by rw [hadj w (h.mem_level.1 hw), one_pow], sum_const,
      h1, smul_eq_mul, mul_one]
  -- it is not empty
  have hne0 : (G.level (n + 2)).card ≠ 0 := fun h0 => by
    have htop := h.up_chain_top hc
    have hdep : G.depth (c (n + 1)) = n + 1 := (hc.1 (n + 1) (by omega)).1
    rw [WGraph.up, hdep, card_eq_zero.1 h0, sum_empty, zero_add] at htop
    have hmono := h.wt_chain_le_succ hd2.le hc (k := n) (by omega)
    have hpos := h.wt_pos (c (n + 1))
    nlinarith
  obtain ⟨P, Q, hPQ, hlev⟩ := card_eq_two.1 (by omega : (G.level (n + 2)).card = 2)
  have hmem : ∀ w, G.depth w = n + 2 ↔ w = P ∨ w = Q := fun w => by
    rw [← h.mem_level, hlev, mem_insert, mem_singleton]
  exact ⟨P, Q, hc, hPQ, hmem, hadj P ((hmem P).2 (Or.inl rfl)),
    hadj Q ((hmem Q).2 (Or.inr rfl))⟩

end Subfactor.Gap
