import Canon.Lemmas.Subfactor.Gap.ChainWeight

/-!
# The triple point obstruction as a second partition

Above a fork of a weighted graded graph without multiplicities, the triple point obstruction
`Subfactor.Gap.TpoLink` against a second graph with a fork at the same depth takes the form of a
set `M` of vertices of the next level of the first graph: the weights one level above the two
branches of the second fork are the total weights of `M` and of its complement, and `M` is
neither the set of the vertices joined to the first branch nor the set of the vertices joined to
the second one.

## Main results

* `Subfactor.Gap.TpoLink.exists_part`: the set `M`.
-/

namespace Subfactor.Gap

variable {V₁ V₂ : Type*} {G₁ : WGraph V₁} {G₂ : WGraph V₂} {d : ℝ}

/-- The eigenvector equation at the first branch of a fork: the weight one level above the branch
and the weight of the end of the chain add up to `d` times the weight of the branch. -/
private theorem WGraph.IsFork.up_add_wt {V : Type*} {G : WGraph V} {n : ℕ} {c : ℕ → V}
    {P Q : V} (hf : G.IsFork n c P Q) (h : G.IsGraded d) :
    G.up P + G.wt (c (n + 1)) = d * G.wt P := by
  have key := h.up_add_sum_level hf.depth_left
  rw [h.level_eq_of_isChainOf hf.chain (by omega : n + 1 < n + 2), Finset.sum_singleton,
    h.adj_comm, hf.adj_left, Nat.cast_one, one_mul] at key
  exact key

/-- The triple point obstruction as a second partition of the level above a fork. Let the first
graph have a fork `P`, `Q` at depth `n + 2`, every vertex of depth `n + 3` being joined to `P`
and `Q` by exactly one edge in total, and let the second graph have a fork `P'`, `Q'` at the same
depth. Then there is a set `M` of vertices of depth `n + 3` of the first graph such that the
weight one level above `P'` is the total weight of `M`, the weight one level above `Q'` is the
total weight of the other vertices of depth `n + 3`, some vertex of depth `n + 3` lies in `M`
exactly when it is joined to `P`, and some vertex of depth `n + 3` lies in `M` exactly when it
is joined to `Q`. -/
theorem TpoLink.exists_part [DecidableEq V₁] (ht : TpoLink G₁ G₂ d) (h₁ : G₁.IsGraded d)
    (h₂ : G₂.IsGraded d) {n : ℕ} {c₁ : ℕ → V₁} {c₂ : ℕ → V₂} {P Q : V₁} {P' Q' : V₂}
    (hf₁ : G₁.IsFork n c₁ P Q) (hf₂ : G₂.IsFork n c₂ P' Q')
    (hmf : ∀ y, G₁.depth y = n + 3 → G₁.adj P y + G₁.adj Q y = 1) :
    ∃ M ⊆ G₁.level (n + 3), (∃ y ∈ G₁.level (n + 3), (y ∈ M ↔ G₁.adj P y ≠ 0)) ∧
      (∃ y ∈ G₁.level (n + 3), (y ∈ M ↔ G₁.adj Q y ≠ 0)) ∧
      G₂.up P' = ∑ y ∈ M, G₁.wt y ∧ G₂.up Q' = ∑ y ∈ G₁.level (n + 3) \ M, G₁.wt y := by
  obtain ⟨mP, mQ, hm1, hm2, hm3, hm4⟩ := ht (n + 2) c₁ c₂ (by omega) hf₁.chain hf₂.chain P Q
    hf₁.ne hf₁.depth_iff hf₁.adj_left hf₁.adj_right P' Q' hf₂.ne hf₂.depth_iff hf₂.adj_left
    hf₂.adj_right
  -- on the next level the two multiplicities are `0` and `1`, in some order
  have hone : ∀ y, G₁.depth y = n + 3 → mP y + mQ y = 1 := fun y hy =>
    (hm1 y hy).trans (hmf y hy)
  obtain ⟨hP', hQ'⟩ := hm2 (G₁.level (n + 3)) fun y => h₁.mem_level
  have hC : G₁.wt (c₁ (n + 2 - 1)) = G₂.wt (c₂ (n + 1)) :=
    h₁.wt_chain_eq h₂ hf₁.chain hf₂.chain (by omega : n + 1 < n + 2)
  rw [hC] at hP' hQ'
  refine ⟨(G₁.level (n + 3)).filter fun y => mP y ≠ 0, Finset.filter_subset _ _, ?_, ?_, ?_, ?_⟩
  · rcases hm3 with ⟨y, hy, hne⟩ | ⟨y, hy, hne⟩
    · refine ⟨y, h₁.mem_level.2 hy, ?_⟩
      rw [Finset.mem_filter]
      have := Nat.mul_ne_zero_iff.1 hne
      exact ⟨fun _ => this.1, fun _ => ⟨h₁.mem_level.2 hy, this.2⟩⟩
    · refine ⟨y, h₁.mem_level.2 hy, ?_⟩
      rw [Finset.mem_filter]
      have := Nat.mul_ne_zero_iff.1 hne
      have e1 := hone y hy
      have e2 := hmf y hy
      exact ⟨fun hm => absurd (by omega : mP y = 0) hm.2, fun hm => absurd (by omega) hm⟩
  · rcases hm4 with ⟨y, hy, hne⟩ | ⟨y, hy, hne⟩
    · refine ⟨y, h₁.mem_level.2 hy, ?_⟩
      rw [Finset.mem_filter]
      have := Nat.mul_ne_zero_iff.1 hne
      have e1 := hone y hy
      have e2 := hmf y hy
      exact ⟨fun hm => absurd (by omega : mP y = 0) hm.2, fun hm => absurd (by omega) hm⟩
    · refine ⟨y, h₁.mem_level.2 hy, ?_⟩
      rw [Finset.mem_filter]
      have := Nat.mul_ne_zero_iff.1 hne
      exact ⟨fun _ => this.1, fun _ => ⟨h₁.mem_level.2 hy, this.2⟩⟩
  · have e := hf₂.up_add_wt h₂
    rw [Finset.sum_filter]
    have hsum : ∑ y ∈ G₁.level (n + 3), (mP y : ℝ) * G₁.wt y =
        ∑ y ∈ G₁.level (n + 3), if mP y ≠ 0 then G₁.wt y else 0 := by
      refine Finset.sum_congr rfl fun y hy => ?_
      have e1 := hone y (h₁.mem_level.1 hy)
      by_cases h0 : mP y = 0
      · simp [h0]
      · rw [if_pos h0, (by omega : mP y = 1), Nat.cast_one, one_mul]
    rw [← hsum]
    linarith
  · have e := hf₂.symm.up_add_wt h₂
    rw [← Finset.filter_not, Finset.sum_filter]
    have hsum : ∑ y ∈ G₁.level (n + 3), (mQ y : ℝ) * G₁.wt y =
        ∑ y ∈ G₁.level (n + 3), if ¬ mP y ≠ 0 then G₁.wt y else 0 := by
      refine Finset.sum_congr rfl fun y hy => ?_
      have e1 := hone y (h₁.mem_level.1 hy)
      by_cases h0 : mP y = 0
      · rw [if_pos (not_not.2 h0), (by omega : mQ y = 1), Nat.cast_one, one_mul]
      · rw [if_neg (not_not.2 h0), (by omega : mQ y = 0), Nat.cast_zero, zero_mul]
    rw [← hsum]
    linarith

end Subfactor.Gap
