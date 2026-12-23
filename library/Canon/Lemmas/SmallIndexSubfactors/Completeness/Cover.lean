import Canon.Lemmas.SmallIndexSubfactors.NonChain
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.DepthTwo.Shapes
import Canon.Lemmas.SmallIndexSubfactors.Vines.Run

/-!
# Every lattice of index five has one of the listed shapes

A standard λ-lattice of modulus `√5` that is not Temperley–Lieb–Jones branches at a depth `n ≥ 1`.
At `n = 1` the two pairs are known (not proved here). At `n ≥ 2` four runs of the search decide: the runs
from `2` and `3` chain edges at offset `0` and the runs from `4` and `5` edges at every even
offset, whose leaves are the listed shapes or states that are impossible.

## Main results

* `SmallIndexSubfactors.exists_shape_of_runs`: the cover.
-/

open Subfactor.Gap SmallIndexSubfactors.Enumeration SmallIndexSubfactors.Vines

namespace SmallIndexSubfactors

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄}

/-- A standard λ-lattice of modulus `√5` that is not Temperley–Lieb–Jones branches, with its dual,
at a depth `n ≥ 1`. -/
theorem exists_branch_depth (hst : L.IsStandard) (hd : L.modulus = √5)
    (hT : ¬ L.toCommutingSquareLattice.IsTemperleyLiebJones) :
    ∃ n c c', 1 ≤ n ∧ L.wgraph.IsChainOf (n + 1) c ∧ L.dual.wgraph.IsChainOf (n + 1) c' ∧
      ¬ L.wgraph.IsChain (n + 2) := by
  obtain ⟨n, c, c', hc, hc', hn, -⟩ := exists_chain_stop_dual L hst hT
  refine ⟨n, c, c', Nat.one_le_iff_ne_zero.2 fun h0 => ?_, hc, hc', hn⟩
  subst h0
  exact hn (exists_isChainOf_two hst hd)

/-- A lattice that branches at depth `1` has four vertices of depth `2` or two. -/
theorem card_level_two_eq_four_or_two (hst : L.IsStandard) (hd : L.modulus = √5)
    {c : ℕ → L.PrincipalVertex} {c' : ℕ → L.dual.PrincipalVertex}
    (hc : L.wgraph.IsChainOf 2 c) (hc' : L.dual.wgraph.IsChainOf 2 c')
    (hn : ¬ L.wgraph.IsChain 3) :
    (L.wgraph.level 2).card = 4 ∨ (L.wgraph.level 2).card = 2 := by
  have hbr : 2 ≤ (L.wgraph.level 2).card := by
    by_contra hlt
    exact hn (isChain_three_of_level_two_card_le_one hst hd hc (by omega))
  rcases depth_two_pairs hst hd hc hc' hbr with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

/-- **The cover.** Let the filters be sound for a matching of the two principal graphs at every
even offset, let the states accepted by `dead r` be impossible wherever the run from `r` chain
edges is used, and let the four runs close. Then the lattice branches at depth `1` in one of two
ways or has a truncation at offset `0` that is one of the listed shapes. -/
theorem exists_shape_of_runs (hst : L.IsStandard) (hd : L.modulus = √5)
    (hT : ¬ L.toCommutingSquareLattice.IsTemperleyLiebJones)
    (D : DepthMatching L.wgraph L.dual.wgraph) {F : StateFilters}
    (hF : ∀ m, Even m → F.SoundFrom D m)
    {shape : List LevelUnits → Bool} {dead : ℕ → List LevelUnits → Bool}
    (hdead : ∀ m r c c' lv lv' s, Even m → (m = 0 ∨ 4 ≤ r) →
      L.wgraph.IsChainOf (m + r + 1) c → L.dual.wgraph.IsChainOf (m + r + 1) c' →
      ¬ L.wgraph.IsChain (m + r + 2) → IsTruncationFrom D m lv lv' s → dead r s = true → False)
    (hrun : ∀ r ∈ ([2, 3, 4, 5] : List ℕ), ∃ T, closesWith 5 F
      (runLeaf r (fun j => decide (j < r)) fun s => dead r s || (decide (r < 4) && shape s))
      (chainState r :: T) = true) :
    (L.wgraph.level 2).card = 4 ∨ (L.wgraph.level 2).card = 2 ∨
      ∃ lv lv' s, IsTruncationFrom D 0 lv lv' s ∧ shape s = true := by
  have hG : L.wgraph.IsGraded √5 := hd ▸ L.isGraded_wgraph hst
  have hG' : L.dual.wgraph.IsGraded √5 :=
    hd ▸ L.dual_modulus ▸ L.dual.isGraded_wgraph (L.dual_isStandard hst)
  obtain ⟨n, c, c', h1, hc, hc', hn⟩ := exists_branch_depth hst hd hT
  rcases eq_or_lt_of_le h1 with rfl | h2
  · rcases card_level_two_eq_four_or_two hst hd hc hc' hn with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  refine Or.inr (Or.inr ?_)
  by_contra hno
  -- the run that covers a branch at depth `n`
  obtain ⟨m, r, rfl, hm, hr, hmr⟩ : ∃ m r, n = m + r ∧ Even m ∧
      r ∈ ([2, 3, 4, 5] : List ℕ) ∧ (m = 0 ∨ 4 ≤ r) := by
    rcases Nat.lt_or_ge n 4 with h4 | h4
    · exact ⟨0, n, (Nat.zero_add n).symm, ⟨0, rfl⟩, by simp; omega, Or.inl rfl⟩
    · obtain ⟨m, hm, h | h⟩ := exists_even_add h4
      · exact ⟨m, 4, h, hm, by simp, Or.inr le_rfl⟩
      · exact ⟨m, 5, h, hm, by simp, Or.inr (by omega)⟩
  obtain ⟨T, hT'⟩ := hrun r hr
  have h := allowed_of_table hG hG' (k := 5)
    (by rw [Real.sq_sqrt (by norm_num)]; norm_num) hm (hF m hm) hc hc' hn
    (fun lv lv' s hs hl => ?_) hT'
  · rw [decide_eq_true_eq] at h
    omega
  · rw [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hl
    rcases hl with hl | ⟨h4, hl⟩
    · exact (hdead m r c c' lv lv' s hm hmr hc hc' hn hs hl).elim
    · obtain rfl : m = 0 := hmr.resolve_right (by omega)
      exact (hno ⟨lv, lv', s, hs, hl⟩).elim

end SmallIndexSubfactors
