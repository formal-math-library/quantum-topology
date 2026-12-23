import Canon.Lemmas.SmallIndexSubfactors.NonChain
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.DepthTwo.BelowFive
import Canon.Lemmas.SmallIndexSubfactors.Completeness.CoverRuns

/-!
# Every lattice of squared modulus in `(4, 5)` reaches a leaf of one of the runs

A standard λ-lattice of squared modulus in `(4, 5)` that is not Temperley–Lieb–Jones branches,
with its dual, at a depth `n ≥ 2`. For any `R`, runs of the search from `r` chain edges with
`2 ≤ r ≤ R + 1` decide all of them: those with `r < R` at offset `0`, those from `R` and `R + 1`
at every even offset. When the runs close, the two graphs have a truncation that is a leaf, and
the leaf is not a chain through the branch.

## Main results

* `SmallIndexSubfactors.exists_branch_depth_of_sq_mem_Ioo`: the branch depth.
* `SmallIndexSubfactors.exists_leaf_of_runs_below_five`: the cover.
-/

open Subfactor.Gap SmallIndexSubfactors.Enumeration SmallIndexSubfactors.Vines

namespace SmallIndexSubfactors

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄}

/-- A standard λ-lattice of squared modulus in `(4, 5)` that is not Temperley–Lieb–Jones
branches, with its dual, at a depth `n ≥ 2`. -/
theorem exists_branch_depth_of_sq_mem_Ioo (hst : L.IsStandard) (h4 : 4 < L.modulus ^ 2)
    (h5 : L.modulus ^ 2 < 5) (hT : ¬ L.toCommutingSquareLattice.IsTemperleyLiebJones) :
    ∃ n c c', 2 ≤ n ∧ L.wgraph.IsChainOf (n + 1) c ∧ L.dual.wgraph.IsChainOf (n + 1) c' ∧
      ¬ L.wgraph.IsChain (n + 2) := by
  obtain ⟨n, c, c', hc, hc', hn, -⟩ := exists_chain_stop_dual L hst hT
  refine ⟨n, c, c', Nat.le_of_not_lt fun hlt => hn ?_, hc, hc', hn⟩
  obtain ⟨e, he⟩ := isChain_three_of_sq_mem_Ioo hst h4 h5
  exact ⟨e, he.mono (by omega)⟩

/-- **The cover in `(4, 5)`.** Let the filters be sound for a matching of the two principal
graphs at every even offset and let the runs from `2, …, R + 1` chain edges close. Then some run
`r` is used at an even offset `m`, with `m = 0` unless `R ≤ r`, behind a chain that stops at depth
`m + r`, and ends in a truncation that is accepted by `leaf r`. -/
theorem exists_leaf_of_runs_below_five (hst : L.IsStandard) (h4 : 4 < L.modulus ^ 2)
    (h5 : L.modulus ^ 2 < 5) (hT : ¬ L.toCommutingSquareLattice.IsTemperleyLiebJones)
    (D : DepthMatching L.wgraph L.dual.wgraph) {F : StateFilters}
    (hF : ∀ m, Even m → F.SoundFrom D m) {R : ℕ} (hR : 2 ≤ R)
    {leaf : ℕ → List LevelUnits → Bool}
    (hrun : ∀ r ∈ List.range' 2 R, ∃ T, closesWith 4 F
      (fun s => stillChain r (s.map LevelUnits.leftRows) || leaf r s) (chainState r :: T) = true) :
    ∃ m r c c' lv lv' s, Even m ∧ 2 ≤ r ∧ (m = 0 ∨ R ≤ r) ∧
      L.wgraph.IsChainOf (m + r + 1) c ∧ L.dual.wgraph.IsChainOf (m + r + 1) c' ∧
      ¬ L.wgraph.IsChain (m + r + 2) ∧ IsTruncationFrom D m lv lv' s ∧ leaf r s = true := by
  have hG := L.isGraded_wgraph hst
  have hG' : L.dual.wgraph.IsGraded L.modulus :=
    L.dual_modulus ▸ L.dual.isGraded_wgraph (L.dual_isStandard hst)
  obtain ⟨n, c, c', h2, hc, hc', hn⟩ := exists_branch_depth_of_sq_mem_Ioo hst h4 h5 hT
  have hk : L.modulus ^ 2 < ((4 : ℕ) : ℝ) + 1 := by push_cast; linarith
  obtain ⟨m, r, lv, lv', s, rfl, hm, hr2, hmr, hs, hl⟩ :=
    exists_leaf_of_tables hG hG' hk hk D hF hc hc' hn h2 hR
      (by rwa [Nat.add_sub_cancel])
  exact ⟨m, r, c, c', lv, lv', s, hm, hr2, hmr, hc, hc', hn, hs, hl⟩

end SmallIndexSubfactors
