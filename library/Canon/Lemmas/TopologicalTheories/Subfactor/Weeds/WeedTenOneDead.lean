import Canon.Lemmas.TopologicalTheories.Subfactor.Weeds.WeedTenOne
import Canon.Lemmas.SmallIndexSubfactors.Completeness.WeedPrefix
import Canon.Lemmas.SmallIndexSubfactors.Duality.DualTwistedEdges
import Canon.Lemmas.SmallIndexSubfactors.Duality.Matching
import Canon.Lemmas.SmallIndexSubfactors.Vines.Leaf

/-!
# States that contain the weed W10.1

The test accepts a state that has, past `r ≥ 2` chain edges, the four depths of the weed W10.1 in
either orientation of the two graphs, up to relabelling. No standard λ-lattice with squared
modulus above five has such a truncation.

## Main definitions

* `FarTopology.Subf.weedTenOneDead`: the test.

## Main results

* `FarTopology.Subf.false_of_weedTenOneDead`: its soundness.
-/

namespace FarTopology.Subf

open LambdaLattice Subfactor.Gap SmallIndexSubfactors SmallIndexSubfactors.Enumeration
  SmallIndexSubfactors.Vines

/-- The four depths of the weed W10.1, the graph without a univalent branch first. -/
def weedTenOneTail : List LevelUnits :=
  [.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
    .odd [([1, 0], [1, 0]), ([0, 1], [1, 0])],
    .even [Sum.inl [1, 1], Sum.inl [0, 1]] [Sum.inl [0, 1], Sum.inl [0, 1], Sum.inl [1, 0]],
    .odd [([0, 1], [1, 0, 0])]]

/-- The test on a state with `r` chain edges. -/
def weedTenOneDead (r : ℕ) (s : List LevelUnits) : Bool :=
  Nat.ble 2 r &&
    (hasTail r weedTenOneTail s || hasTail r (weedTenOneTail.map LevelUnits.exchange) s)

/-- The weed W10.1 in the graph of a standard λ-lattice and a graph with a bijection onto that of
its dual. -/
theorem false_of_weedTenOneTail {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
    (M : LambdaLattice 𝔄) (hst : M.IsStandard) (h5 : 5 < M.modulus ^ 2)
    {V' : Type*} {G' : WGraph V'} (σ : V' ≃ M.dual.PrincipalVertex)
    (hσ : ∀ v, M.dual.wgraph.depth (σ v) = G'.depth v ∧ M.dual.wgraph.wt (σ v) = G'.wt v ∧
      ∀ w, M.dual.wgraph.adj (σ v) (σ w) = G'.adj v w)
    {D : DepthMatching M.wgraph G'}
    (hacr : ∀ n (hn : Odd n) (v : {v // M.wgraph.depth v = n}),
      G'.wt (D.across n hn v).1 = M.wgraph.wt v.1)
    {m r : ℕ} (hr : 2 ≤ r) {kv : ℕ → List M.PrincipalVertex} {kv' : ℕ → List V'}
    (h : IsTruncationFrom D m kv kv' (chainState r ++ weedTenOneTail))
    {c : ℕ → M.PrincipalVertex} {c' : ℕ → V'} (hc : M.wgraph.IsChainOf (m + r + 1) c)
    (hc' : G'.IsChainOf (m + r + 1) c') : False := by
  have hb := levelList_eq_chain hc (Nat.lt_succ_self _)
    (h.isLevelList_left r (by simp [length_chainState]))
  have hb' := levelList_eq_chain hc' (Nat.lt_succ_self _)
    (h.isLevelList_right r (by simp [length_chainState]))
  have heven : Even (m + (r + 1)) := by
    have := h.describes r (by simp [length_chainState, weedTenOneTail])
    rw [List.getElem_append_right (by simp [length_chainState])] at this
    simp only [length_chainState, Nat.sub_self, weedTenOneTail, List.getElem_cons_zero] at this
    exact this.1
  have he : Even (r + 1) := h.even_add_iff.1 heven
  obtain ⟨j, hj⟩ : ∃ j, m + (r + 1) = 2 * j := ⟨(m + (r + 1)) / 2, by
    obtain ⟨k, hk⟩ := heven
    omega⟩
  obtain ⟨g₀, g₀', p₀, p₀'⟩ := h.rows_tail (i := 0) (by simp [weedTenOneTail])
  obtain ⟨g₁, g₁', p₁, p₁'⟩ := h.rows_tail (i := 1) (by simp [weedTenOneTail])
  obtain ⟨-, g₂', -, p₂'⟩ := h.rows_tail (i := 2) (by simp [weedTenOneTail])
  obtain ⟨-, g₃', -, p₃'⟩ := h.rows_tail (i := 3) (by simp [weedTenOneTail])
  have m₁ := h.matched_tail (i := 1) (by simp [weedTenOneTail]) he.add_one
  simp only [Nat.add_zero, show r + 1 + 1 = r + 2 from rfl, show r + 2 + 1 = r + 3 from rfl,
    show r + 3 + 1 = r + 4 from rfl, weedTenOneTail, List.getElem_cons_zero,
    List.getElem_cons_succ, LevelUnits.leftRows, LevelUnits.rightRows, List.flatMap_cons,
    List.flatMap_nil, List.map_cons, List.map_nil, unitRows, List.cons_append, List.nil_append,
    List.append_nil] at g₀ g₀' g₁ g₁' g₂' g₃' p₀ p₀' p₁ p₁' p₂' p₃' m₁
  obtain ⟨A₀, A₁, hA⟩ := List.length_eq_two.1
    (show (kv (r + 1)).length = 2 by simpa using congrArg List.length p₀)
  obtain ⟨P, Q, hP⟩ := List.length_eq_two.1
    (show (kv' (r + 1)).length = 2 by simpa using congrArg List.length p₀')
  obtain ⟨B₀, B₁, hB⟩ := List.length_eq_two.1
    (show (kv (r + 2)).length = 2 by simpa using congrArg List.length p₁)
  obtain ⟨R₀, R₁, hR⟩ := List.length_eq_two.1
    (show (kv' (r + 2)).length = 2 by simpa using congrArg List.length p₁')
  obtain ⟨S₀, S₁, S₂, hS⟩ := List.length_eq_three.1
    (show (kv' (r + 3)).length = 3 by simpa using congrArg List.length p₂')
  obtain ⟨U, hU⟩ := List.length_eq_one_iff.1
    (show (kv' (r + 4)).length = 1 by simpa using congrArg List.length p₃')
  rw [hA] at g₀ p₀ p₁
  rw [hP] at g₀' p₀' p₁'
  rw [hB] at g₁ p₁ m₁
  rw [hR] at g₁' p₁' p₂' m₁
  rw [hS] at g₂' p₂' p₃'
  rw [hU] at g₃' p₃'
  rw [hb] at p₀
  rw [hb'] at p₀'
  rw [hj] at g₀ g₀'
  rw [show m + (r + 2) = 2 * j + 1 by omega] at g₁ g₁'
  rw [show m + (r + 3) = 2 * j + 2 by omega] at g₂'
  rw [show m + (r + 4) = 2 * j + 3 by omega] at g₃'
  rw [show m + r = 2 * j - 1 by omega] at p₀ p₀'
  rw [show m + r + 1 = 2 * j by omega] at hc hc'
  have hwt : ∀ {z : M.PrincipalVertex} {z' : V'}, D.Matched z z' →
      M.dual.wgraph.wt (σ z') = M.wgraph.wt z := fun {z z'} hm =>
    (hσ z').2.1.trans (hm.wt_eq hacr)
  exact not_weedTenOne_of_levels M hst h5 (j := j) (by omega) hc
    (isChainOf_comp_of_equiv σ (fun v => (hσ v).1) (fun v => (hσ v).2.2) hc')
    g₀ g₁
    (isLevelList_map_of_equiv σ (fun v => (hσ v).1) g₀' :
      IsLevelList M.dual.wgraph _ [σ P, σ Q])
    (isLevelList_map_of_equiv σ (fun v => (hσ v).1) g₁' :
      IsLevelList M.dual.wgraph _ [σ R₀, σ R₁])
    (isLevelList_map_of_equiv σ (fun v => (hσ v).1) g₂' :
      IsLevelList M.dual.wgraph _ [σ S₀, σ S₁, σ S₂])
    (isLevelList_map_of_equiv σ (fun v => (hσ v).1) g₃' :
      IsLevelList M.dual.wgraph _ [σ U])
    p₀ p₁
    ((map_levelRow_map_of_equiv σ (fun v => (hσ v).2.2) [c' (2 * j - 1)] [P, Q]).trans p₀')
    ((map_levelRow_map_of_equiv σ (fun v => (hσ v).2.2) [P, Q] [R₀, R₁]).trans p₁')
    ((map_levelRow_map_of_equiv σ (fun v => (hσ v).2.2) [R₀, R₁] [S₀, S₁, S₂]).trans p₂')
    ((map_levelRow_map_of_equiv σ (fun v => (hσ v).2.2) [S₀, S₁, S₂] [U]).trans p₃')
    (hwt (m₁ (B₀, R₀) (by simp))) (hwt (m₁ (B₁, R₁) (by simp)))

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- **Soundness of the test.** -/
theorem false_of_weedTenOneDead (hst : L.IsStandard) (h5 : 5 < L.modulus ^ 2)
    {m r : ℕ} {c : ℕ → L.PrincipalVertex} {c' : ℕ → L.dual.PrincipalVertex}
    (hc : L.wgraph.IsChainOf (m + r + 1) c) (hc' : L.dual.wgraph.IsChainOf (m + r + 1) c')
    {lv : ℕ → List L.PrincipalVertex} {lv' : ℕ → List L.dual.PrincipalVertex}
    {s : List LevelUnits} (h : IsTruncationFrom (depthMatching L hst) m lv lv' s)
    (hdead : weedTenOneDead r s = true) : False := by
  simp only [weedTenOneDead, Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true] at hdead
  obtain ⟨hr, hs⟩ := hdead
  rcases hs with hs | hs
  · obtain ⟨kv, kv', hkv⟩ := h.exists_of_hasTail hs
    exact false_of_weedTenOneTail L hst h5 (Equiv.refl _) (fun v => ⟨rfl, rfl, fun _ => rfl⟩)
      (fun _ hn => wt_depthMatching_across hst hn) hr hkv hc hc'
  · obtain ⟨kv, kv', hkv⟩ := h.exists_of_hasTail_exchange hs
    obtain ⟨σ, -, hσ⟩ := exists_wgraph_dual_dual_equiv L
    refine false_of_weedTenOneTail L.dual (L.dual_isStandard hst) (by rwa [L.dual_modulus])
      σ hσ (fun n hn v => ?_) hr hkv hc' hc
    have := wt_depthMatching_across hst hn (((depthMatching L hst).across n hn).symm v)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm

end FarTopology.Subf
