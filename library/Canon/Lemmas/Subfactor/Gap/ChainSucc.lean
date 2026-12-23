import Canon.Lemmas.Subfactor.Gap.Level

/-!
# Chains of a weighted graded graph: one level further

A weighted graded graph that is a chain up to depth `n + 1` is a chain up to depth `n + 2`
exactly when the squares of the numbers of edges from the end of the chain to the vertices of
the next level add up to `1` (`Subfactor.Gap.WGraph.IsGraded.isChain_succ_iff`). Two graphs that
branch alike (`Subfactor.Gap.DimLink`) are therefore chains up to the same depths
(`Subfactor.Gap.DimLink.isChain`).
-/

open Finset

namespace Subfactor.Gap

variable {V V₁ V₂ : Type*} {G : WGraph V} {G₁ : WGraph V₁} {G₂ : WGraph V₂} {d : ℝ}

/-- A chain up to depth `n` is a chain up to every smaller depth. -/
theorem WGraph.IsChainOf.mono {n m : ℕ} {c : ℕ → V} (hc : G.IsChainOf n c) (hm : m ≤ n) :
    G.IsChainOf m c :=
  ⟨fun k hk => hc.1 k (hk.trans_le hm), fun k hk => hc.2 k (hk.trans_le hm)⟩

/-- Every weighted graded graph is a chain up to depth `1`: the base vertex. -/
theorem WGraph.IsGraded.isChain_one (h : G.IsGraded d) : G.IsChain 1 := by
  refine ⟨fun _ => G.base, fun k hk => ?_, fun k hk => absurd hk (by omega)⟩
  obtain rfl : k = 0 := by omega
  exact ⟨h.depth_base, h.eq_base⟩

/-- Every vertex one level above the end of a chain is joined to it. -/
theorem WGraph.IsGraded.adj_chain_top_ne_zero (h : G.IsGraded d) {n : ℕ} {c : ℕ → V}
    (hc : G.IsChainOf (n + 1) c) {w : V} (hw : G.depth w = n + 1) : G.adj (c n) w ≠ 0 := by
  obtain ⟨u, hu, huw⟩ := h.exists_parent w (by omega)
  have hcn : u = c n := (hc.1 n (by omega)).2 u (by omega)
  rwa [← hcn]

/-- A chain goes one level further exactly when the squares of the numbers of edges from its end
to the next level add up to `1`. -/
theorem WGraph.IsGraded.isChain_succ_iff (h : G.IsGraded d) {n : ℕ} {c : ℕ → V}
    (hc : G.IsChainOf (n + 1) c) :
    G.IsChain (n + 2) ↔ ∑ w ∈ G.level (n + 1), G.adj (c n) w ^ 2 = 1 := by
  constructor
  · rintro ⟨c', hc'⟩
    have hcn : c' n = c n := (hc.1 n (by omega)).2 _ (hc'.1 n (by omega)).1
    have hlev : G.level (n + 1) = {c' (n + 1)} := by
      ext v
      rw [h.mem_level, mem_singleton]
      exact ⟨(hc'.1 (n + 1) (by omega)).2 v, fun hv => hv ▸ (hc'.1 (n + 1) (by omega)).1⟩
    rw [hlev, sum_singleton, ← hcn, hc'.2 n (by omega), one_pow]
  · intro hsum
    have hone : ∀ w ∈ G.level (n + 1), 1 ≤ G.adj (c n) w ^ 2 := fun w hw =>
      Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (h.adj_chain_top_ne_zero hc (h.mem_level.1 hw)))
    have hcard : (G.level (n + 1)).card ≤ 1 := by
      have := card_nsmul_le_sum (G.level (n + 1)) _ 1 hone
      rw [smul_eq_mul, mul_one] at this
      omega
    have hne : (G.level (n + 1)).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro he
      rw [he, sum_empty] at hsum
      exact absurd hsum (by omega)
    obtain ⟨w, hw⟩ := card_eq_one.1 (le_antisymm hcard (card_pos.2 hne))
    have hwd : G.depth w = n + 1 := h.mem_level.1 (hw ▸ mem_singleton_self w)
    have hadj : G.adj (c n) w = 1 := by
      rw [hw, sum_singleton] at hsum
      exact (Nat.pow_eq_one.1 hsum).resolve_right two_ne_zero
    refine ⟨fun k => if k = n + 1 then w else c k, fun k hk => ?_, fun k hk => ?_⟩
    · dsimp only
      by_cases hkn : k = n + 1
      · subst hkn
        rw [if_pos rfl]
        refine ⟨hwd, fun v hv => ?_⟩
        have : v ∈ G.level (n + 1) := h.mem_level.2 hv
        rwa [hw, mem_singleton] at this
      · rw [if_neg hkn]
        exact hc.1 k (by omega)
    · dsimp only
      by_cases hkn : k = n
      · subst hkn
        rw [if_neg (by omega), if_pos rfl, hadj]
      · rw [if_neg (by omega), if_neg (by omega)]
        exact hc.2 k (by omega)

/-- Two graphs that branch alike and are chains up to depth `n + 1` are chains up to depth
`n + 2` together. -/
theorem DimLink.isChain_succ_iff (hl : DimLink G₁ G₂) (h₁ : G₁.IsGraded d)
    (h₂ : G₂.IsGraded d) {n : ℕ} {c₁ : ℕ → V₁} {c₂ : ℕ → V₂} (hc₁ : G₁.IsChainOf (n + 1) c₁)
    (hc₂ : G₂.IsChainOf (n + 1) c₂) : G₁.IsChain (n + 2) ↔ G₂.IsChain (n + 2) := by
  rw [h₁.isChain_succ_iff hc₁, h₂.isChain_succ_iff hc₂]
  have := hl (n + 1) c₁ c₂ (by omega) hc₁ hc₂ (G₁.level (n + 1)) (G₂.level (n + 1))
    (fun _ => h₁.mem_level) (fun _ => h₂.mem_level)
  rw [Nat.add_sub_cancel] at this
  rw [this]

/-- If the first of two graphs that branch alike is a chain up to depth `n`, so is the second. -/
theorem DimLink.isChain (hl : DimLink G₁ G₂) (h₁ : G₁.IsGraded d) (h₂ : G₂.IsGraded d)
    {n : ℕ} (hn : G₁.IsChain n) : G₂.IsChain n := by
  induction n with
  | zero =>
    exact ⟨fun _ => G₂.base, fun k hk => absurd hk (Nat.not_lt_zero k),
      fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  | succ n ih =>
    rcases n with _ | m
    · exact h₂.isChain_one
    · obtain ⟨c₁, hc₁⟩ := hn
      obtain ⟨c₂, hc₂⟩ := ih ⟨c₁, hc₁.mono (by omega)⟩
      exact (hl.isChain_succ_iff h₁ h₂ (hc₁.mono (by omega)) hc₂).1 ⟨c₁, hc₁⟩

end Subfactor.Gap
