import Canon.Lemmas.SmallIndexSubfactors.Completeness.WeedPrefix
import Canon.Lemmas.SmallIndexSubfactors.Duality.DualTwistedEdges
import Canon.Lemmas.SmallIndexSubfactors.Duality.Matching
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.WeedCBelowFive
import Canon.Lemmas.SmallIndexSubfactors.Vines.Leaf

/-!
# States that contain the weed C

The test accepts a state that has, past `r ≥ 2` chain edges, the four depths of the weed C in
either orientation of the two graphs, up to relabelling. No standard λ-lattice with squared
modulus in `(4, 21 / 4]` has such a truncation: the weed at that translate contradicts
`SmallIndexSubfactors.not_weedC_of_levels_of_lt`, applied to the lattice or to its dual.

## Main results

* `SmallIndexSubfactors.weedCDead`: the test.
* `SmallIndexSubfactors.false_of_weedCDead`: its soundness.
-/

open LambdaLattice Subfactor.Gap SmallIndexSubfactors.Enumeration SmallIndexSubfactors.Vines

namespace SmallIndexSubfactors

/-- The four depths of the weed C, the graph whose two branches both continue first. -/
def weedCTail : List LevelUnits :=
  [.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
    .odd [([1, 0], [1, 0]), ([0, 1], [1, 0])],
    .even [Sum.inl [1, 0], Sum.inr ([0, 1], [1, 0])] [Sum.inl [1, 0]],
    .odd [([1, 0, 0], [1]), ([0, 1, 0], [1])]]

/-- The test on a state with `r` chain edges. -/
def weedCDead (r : ℕ) (s : List LevelUnits) : Bool :=
  Nat.ble 2 r && (hasTail r weedCTail s || hasTail r (weedCTail.map LevelUnits.exchange) s)

/-- The weed C in the graph of a standard λ-lattice and a graph with a bijection onto that of its
dual. -/
theorem false_of_weedCTail {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
    (M : LambdaLattice 𝔄) (hst : M.IsStandard) (h4 : 4 < M.modulus ^ 2)
    (h5 : M.modulus ^ 2 ≤ 21 / 4)
    {V' : Type*} {G' : WGraph V'} (σ : V' ≃ M.dual.PrincipalVertex)
    (hσ : ∀ v, M.dual.wgraph.depth (σ v) = G'.depth v ∧ M.dual.wgraph.wt (σ v) = G'.wt v ∧
      ∀ w, M.dual.wgraph.adj (σ v) (σ w) = G'.adj v w)
    {D : DepthMatching M.wgraph G'}
    (hleft : ∀ n (v : {v // M.wgraph.depth v = n}), M.wgraph.wt (D.left n v).1 = M.wgraph.wt v.1)
    (hacr : ∀ n (hn : Odd n) (v : {v // M.wgraph.depth v = n}),
      G'.wt (D.across n hn v).1 = M.wgraph.wt v.1)
    {m r : ℕ} (hr : 2 ≤ r) {kv : ℕ → List M.PrincipalVertex} {kv' : ℕ → List V'}
    (h : IsTruncationFrom D m kv kv' (chainState r ++ weedCTail))
    {c : ℕ → M.PrincipalVertex} {c' : ℕ → V'} (hc : M.wgraph.IsChainOf (m + r + 1) c)
    (hc' : G'.IsChainOf (m + r + 1) c') : False := by
  have hb := levelList_eq_chain hc (Nat.lt_succ_self _)
    (h.isLevelList_left r (by simp [length_chainState]))
  have hb' := levelList_eq_chain hc' (Nat.lt_succ_self _)
    (h.isLevelList_right r (by simp [length_chainState]))
  have heven : Even (m + (r + 1)) := by
    have := h.describes r (by simp [length_chainState, weedCTail])
    rw [List.getElem_append_right (by simp [length_chainState])] at this
    simp only [length_chainState, Nat.sub_self, weedCTail, List.getElem_cons_zero] at this
    exact this.1
  have he : Even (r + 1) := h.even_add_iff.1 heven
  obtain ⟨j, hj⟩ : ∃ j, m + (r + 1) = 2 * j := ⟨(m + (r + 1)) / 2, by
    obtain ⟨k, hk⟩ := heven
    omega⟩
  obtain ⟨g₀, g₀', p₀, p₀'⟩ := h.rows_tail (i := 0) (by simp [weedCTail])
  obtain ⟨g₁, g₁', p₁, p₁'⟩ := h.rows_tail (i := 1) (by simp [weedCTail])
  obtain ⟨g₂, g₂', p₂, p₂'⟩ := h.rows_tail (i := 2) (by simp [weedCTail])
  obtain ⟨g₃, g₃', p₃, p₃'⟩ := h.rows_tail (i := 3) (by simp [weedCTail])
  obtain ⟨q₂, -⟩ := h.twinList_tail (i := 2) (by simp [weedCTail]) (he.add even_two)
  have m₁ := h.matched_tail (i := 1) (by simp [weedCTail]) he.add_one
  have m₃ := h.matched_tail (i := 3) (by simp [weedCTail]) (he.add even_two).add_one
  simp only [Nat.add_zero, show r + 1 + 1 = r + 2 from rfl, show r + 2 + 1 = r + 3 from rfl,
    show r + 3 + 1 = r + 4 from rfl, weedCTail, List.getElem_cons_zero, List.getElem_cons_succ,
    LevelUnits.leftRows, LevelUnits.rightRows, LevelUnits.leftUnits, List.flatMap_cons,
    List.flatMap_nil, List.map_cons, List.map_nil, unitRows, List.cons_append, List.nil_append,
    List.append_nil] at g₀ g₀' g₁ g₁' g₂ g₂' g₃ g₃' p₀ p₀' p₁ p₁' p₂ p₂' p₃ p₃' q₂ m₁ m₃
  obtain ⟨P, Q, hPQ⟩ := List.length_eq_two.1
    (show (kv (r + 1)).length = 2 by simpa using congrArg List.length p₀)
  obtain ⟨P', Q', hPQ'⟩ := List.length_eq_two.1
    (show (kv' (r + 1)).length = 2 by simpa using congrArg List.length p₀')
  obtain ⟨B, A, hA⟩ := List.length_eq_two.1
    (show (kv (r + 2)).length = 2 by simpa using congrArg List.length p₁)
  obtain ⟨B', A', hA'⟩ := List.length_eq_two.1
    (show (kv' (r + 2)).length = 2 by simpa using congrArg List.length p₁')
  obtain ⟨X₁, X₂, X₃, hX⟩ := List.length_eq_three.1
    (show (kv (r + 3)).length = 3 by simpa using congrArg List.length p₂)
  obtain ⟨U, hU⟩ := List.length_eq_one_iff.1
    (show (kv' (r + 3)).length = 1 by simpa using congrArg List.length p₂')
  obtain ⟨E₁, E₂, hE⟩ := List.length_eq_two.1
    (show (kv (r + 4)).length = 2 by simpa using congrArg List.length p₃)
  obtain ⟨F₁, F₂, hF⟩ := List.length_eq_two.1
    (show (kv' (r + 4)).length = 2 by simpa using congrArg List.length p₃')
  rw [hPQ] at g₀ p₀ p₁
  rw [hPQ'] at g₀' p₀' p₁'
  rw [hA] at g₁ p₁ p₂ m₁
  rw [hA'] at g₁' p₁' p₂' m₁
  rw [hX] at g₂ p₂ p₃ q₂
  rw [hU] at g₂' p₂' p₃'
  rw [hE] at g₃ p₃ m₃
  rw [hF] at g₃' p₃' m₃
  rw [hb] at p₀
  rw [hb'] at p₀'
  rw [hj] at g₀ g₀'
  rw [show m + (r + 2) = 2 * j + 1 by omega] at g₁ g₁'
  rw [show m + (r + 3) = 2 * j + 2 by omega] at g₂ g₂'
  rw [show m + (r + 4) = 2 * j + 3 by omega] at g₃ g₃'
  rw [show m + r = 2 * j - 1 by omega] at p₀ p₀'
  rw [show m + r + 1 = 2 * j by omega] at hc hc'
  simp only [List.map_cons, List.map_nil, twinList, List.cons.injEq, and_true] at q₂
  have hwt : ∀ {z : M.PrincipalVertex} {z' : V'}, D.Matched z z' →
      M.dual.wgraph.wt (σ z') = M.wgraph.wt z := fun {z z'} hm =>
    (hσ z').2.1.trans (hm.wt_eq hacr)
  exact not_weedC_of_levels_of_lt M hst h4 h5 (j := j) (by omega) hc
    (isChainOf_comp_of_equiv σ (fun v => (hσ v).1) (fun v => (hσ v).2.2) hc')
    g₀ g₁ g₂ g₃
    (isLevelList_map_of_equiv σ (fun v => (hσ v).1) g₀' :
      IsLevelList M.dual.wgraph _ [σ P', σ Q'])
    (isLevelList_map_of_equiv σ (fun v => (hσ v).1) g₁' :
      IsLevelList M.dual.wgraph _ [σ B', σ A'])
    (isLevelList_map_of_equiv σ (fun v => (hσ v).1) g₂' :
      IsLevelList M.dual.wgraph _ [σ U])
    (isLevelList_map_of_equiv σ (fun v => (hσ v).1) g₃' :
      IsLevelList M.dual.wgraph _ [σ F₁, σ F₂])
    p₀ p₁ p₂ p₃
    ((map_levelRow_map_of_equiv σ (fun v => (hσ v).2.2) [c' (2 * j - 1)] [P', Q']).trans p₀')
    ((map_levelRow_map_of_equiv σ (fun v => (hσ v).2.2) [P', Q'] [B', A']).trans p₁')
    ((map_levelRow_map_of_equiv σ (fun v => (hσ v).2.2) [B', A'] [U]).trans p₂')
    ((map_levelRow_map_of_equiv σ (fun v => (hσ v).2.2) [U] [F₁, F₂]).trans p₃')
    (hwt (m₁ (A, A') (by simp))) (hwt (m₁ (B, B') (by simp)))
    (by rw [← q₂.2.1]; exact hleft _ ⟨X₂, rfl⟩)
    (hwt (m₃ (E₁, F₁) (by simp))) (hwt (m₃ (E₂, F₂) (by simp)))

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- **Soundness of the test.** -/
theorem false_of_weedCDead (hst : L.IsStandard) (h4 : 4 < L.modulus ^ 2)
    (h5 : L.modulus ^ 2 ≤ 21 / 4)
    {m r : ℕ} {c : ℕ → L.PrincipalVertex} {c' : ℕ → L.dual.PrincipalVertex}
    (hc : L.wgraph.IsChainOf (m + r + 1) c) (hc' : L.dual.wgraph.IsChainOf (m + r + 1) c')
    {lv : ℕ → List L.PrincipalVertex} {lv' : ℕ → List L.dual.PrincipalVertex}
    {s : List LevelUnits} (h : IsTruncationFrom (depthMatching L hst) m lv lv' s)
    (hdead : weedCDead r s = true) : False := by
  simp only [weedCDead, Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true] at hdead
  obtain ⟨hr, hs⟩ := hdead
  rcases hs with hs | hs
  · obtain ⟨kv, kv', hkv⟩ := h.exists_of_hasTail hs
    exact false_of_weedCTail L hst h4 h5 (Equiv.refl _) (fun v => ⟨rfl, rfl, fun _ => rfl⟩)
      (wt_depthMatching_left hst) (fun _ hn => wt_depthMatching_across hst hn) hr hkv hc hc'
  · obtain ⟨kv, kv', hkv⟩ := h.exists_of_hasTail_exchange hs
    obtain ⟨σ, -, hσ⟩ := exists_wgraph_dual_dual_equiv L
    refine false_of_weedCTail L.dual (L.dual_isStandard hst) (by rwa [L.dual_modulus])
      (by rwa [L.dual_modulus]) σ hσ (wt_depthMatching_right hst) (fun n hn v => ?_) hr hkv hc' hc
    have := wt_depthMatching_across hst hn (((depthMatching L hst).across n hn).symm v)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm

end SmallIndexSubfactors
