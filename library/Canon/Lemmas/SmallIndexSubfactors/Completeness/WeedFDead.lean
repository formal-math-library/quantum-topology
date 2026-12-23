import Canon.Lemmas.SmallIndexSubfactors.Completeness.WeedPrefix
import Canon.Lemmas.SmallIndexSubfactors.Duality.DualTwistedEdges
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.AssociativityLattice
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.WeedFBelowFive
import Canon.Lemmas.SmallIndexSubfactors.Vines.Leaf

/-!
# States that contain the weed F

The test accepts a state that has, past `r ≥ 2` chain edges, the four depths of the weed F in
either orientation of the two graphs, up to relabelling. No standard λ-lattice with squared
modulus in `(4, 5)` has such a truncation, nor one with squared modulus in `(5, 21 / 4]` past five
or more chain edges from the base: the weed at that translate contradicts
`SmallIndexSubfactors.not_weedF_of_levels_of_le`, applied to the lattice or to its dual.

## Main results

* `SmallIndexSubfactors.weedFDead`: the test.
* `SmallIndexSubfactors.false_of_weedFDead`: its soundness.
-/

open LambdaLattice Subfactor.Gap SmallIndexSubfactors.Enumeration SmallIndexSubfactors.Vines

namespace SmallIndexSubfactors

/-- The four depths of the weed F, the graph whose two branches both continue first. -/
def weedFTail : List LevelUnits :=
  [.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
    .odd [([1, 0], [1, 0]), ([0, 1], [1, 0])],
    .even [Sum.inl [1, 0], Sum.inr ([1, 0], [0, 1]), Sum.inl [0, 1]]
      [Sum.inl [1, 0], Sum.inl [0, 1]],
    .odd [([0, 1, 0, 0], [0, 1]), ([0, 0, 1, 0], [1, 0]), ([0, 0, 0, 1], [0, 1])]]

/-- The test on a state with `r` chain edges. -/
def weedFDead (r : ℕ) (s : List LevelUnits) : Bool :=
  Nat.ble 2 r && (hasTail r weedFTail s || hasTail r (weedFTail.map LevelUnits.exchange) s)

/-- The weed F in the graph of a standard λ-lattice and a graph with a bijection onto that of its
dual, in which the twisted edges are the edges through a matching. -/
theorem false_of_weedFTail {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
    (M : LambdaLattice 𝔄) (hst : M.IsStandard) (h4 : 4 < M.modulus ^ 2)
    {V' : Type*} {G' : WGraph V'} (σ : V' ≃ M.dual.PrincipalVertex)
    (hσ : ∀ v, M.dual.wgraph.depth (σ v) = G'.depth v ∧ M.dual.wgraph.wt (σ v) = G'.wt v ∧
      ∀ w, M.dual.wgraph.adj (σ v) (σ w) = G'.adj v w)
    {D : DepthMatching M.wgraph G'}
    (hleft : ∀ n (v : {v // M.wgraph.depth v = n}), M.wgraph.wt (D.left n v).1 = M.wgraph.wt v.1)
    (hacr : ∀ n (hn : Odd n) (v : {v // M.wgraph.depth v = n}),
      G'.wt (D.across n hn v).1 = M.wgraph.wt v.1)
    (htl : ∀ z z' w, D.Matched z z' → Even (M.wgraph.depth w) →
      (M.wgraph.depth w = M.wgraph.depth z + 1 ∨ M.wgraph.depth z = M.wgraph.depth w + 1) →
      twistedAdj M (σ z') w = M.wgraph.adj (D.leftMap w) z)
    (htr : ∀ z z' v, D.Matched z z' → Even (G'.depth v) →
      (G'.depth v = G'.depth z' + 1 ∨ G'.depth z' = G'.depth v + 1) →
      twistedAdj M (σ v) z = G'.adj z' (D.rightMap v))
    {m r : ℕ} (hr : 2 ≤ r)
    (hmod : M.modulus ^ 2 < 5 ∨ 5 < M.modulus ^ 2 ∧ M.modulus ^ 2 ≤ 21 / 4 ∧ 4 ≤ m + r)
    {kv : ℕ → List M.PrincipalVertex} {kv' : ℕ → List V'}
    (h : IsTruncationFrom D m kv kv' (chainState r ++ weedFTail))
    {c : ℕ → M.PrincipalVertex} {c' : ℕ → V'} (hc : M.wgraph.IsChainOf (m + r + 1) c)
    (hc' : G'.IsChainOf (m + r + 1) c') : False := by
  have hG := M.isGraded_wgraph hst
  have hb := levelList_eq_chain hc (Nat.lt_succ_self _)
    (h.isLevelList_left r (by simp [length_chainState]))
  have hb' := levelList_eq_chain hc' (Nat.lt_succ_self _)
    (h.isLevelList_right r (by simp [length_chainState]))
  have heven : Even (m + (r + 1)) := by
    have := h.describes r (by simp [length_chainState, weedFTail])
    rw [List.getElem_append_right (by simp [length_chainState])] at this
    simp only [length_chainState, Nat.sub_self, weedFTail, List.getElem_cons_zero] at this
    exact this.1
  have he : Even (r + 1) := h.even_add_iff.1 heven
  obtain ⟨j, hj⟩ : ∃ j, m + (r + 1) = 2 * j := ⟨(m + (r + 1)) / 2, by
    obtain ⟨k, hk⟩ := heven
    omega⟩
  obtain ⟨g₀, g₀', p₀, p₀'⟩ := h.rows_tail (i := 0) (by simp [weedFTail])
  obtain ⟨g₁, g₁', p₁, p₁'⟩ := h.rows_tail (i := 1) (by simp [weedFTail])
  obtain ⟨g₂, g₂', p₂, p₂'⟩ := h.rows_tail (i := 2) (by simp [weedFTail])
  obtain ⟨g₃, g₃', p₃, p₃'⟩ := h.rows_tail (i := 3) (by simp [weedFTail])
  obtain ⟨q₀, q₀'⟩ := h.twinList_tail (i := 0) (by simp [weedFTail]) he
  obtain ⟨q₂, -⟩ := h.twinList_tail (i := 2) (by simp [weedFTail]) (he.add even_two)
  have m₁ := h.matched_tail (i := 1) (by simp [weedFTail]) he.add_one
  have m₃ := h.matched_tail (i := 3) (by simp [weedFTail]) (he.add even_two).add_one
  simp only [Nat.add_zero, show r + 1 + 1 = r + 2 from rfl, show r + 2 + 1 = r + 3 from rfl,
    show r + 3 + 1 = r + 4 from rfl, weedFTail, List.getElem_cons_zero, List.getElem_cons_succ,
    LevelUnits.leftRows, LevelUnits.rightRows, LevelUnits.leftUnits, LevelUnits.rightUnits,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, unitRows, List.cons_append,
    List.nil_append, List.append_nil]
    at g₀ g₀' g₁ g₁' g₂ g₂' g₃ g₃' p₀ p₀' p₁ p₁' p₂ p₂' p₃ p₃' q₀ q₀' q₂ m₁ m₃
  obtain ⟨P, Q, hPQ⟩ := List.length_eq_two.1
    (show (kv (r + 1)).length = 2 by simpa using congrArg List.length p₀)
  obtain ⟨P', Q', hPQ'⟩ := List.length_eq_two.1
    (show (kv' (r + 1)).length = 2 by simpa using congrArg List.length p₀')
  obtain ⟨A₁, A₂, hA⟩ := List.length_eq_two.1
    (show (kv (r + 2)).length = 2 by simpa using congrArg List.length p₁)
  obtain ⟨B₁, B₂, hB⟩ := List.length_eq_two.1
    (show (kv' (r + 2)).length = 2 by simpa using congrArg List.length p₁')
  obtain ⟨U₁, U₂, U₃, U₄, hU⟩ : ∃ a b c d, kv (r + 3) = [a, b, c, d] := by
    have hl : (kv (r + 3)).length = 4 := by simpa using congrArg List.length p₂
    match kv (r + 3), hl with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  obtain ⟨X₁, X₂, hX⟩ := List.length_eq_two.1
    (show (kv' (r + 3)).length = 2 by simpa using congrArg List.length p₂')
  obtain ⟨V₁, V₂, V₃, hV⟩ := List.length_eq_three.1
    (show (kv (r + 4)).length = 3 by simpa using congrArg List.length p₃)
  obtain ⟨Y₁, Y₂, Y₃, hY⟩ := List.length_eq_three.1
    (show (kv' (r + 4)).length = 3 by simpa using congrArg List.length p₃')
  rw [hPQ] at g₀ p₀ p₁ q₀
  rw [hPQ'] at g₀' p₀' p₁' q₀'
  rw [hA] at g₁ p₁ p₂ m₁
  rw [hB] at g₁' p₁' p₂' m₁
  rw [hU] at g₂ p₂ p₃ q₂
  rw [hX] at g₂' p₂' p₃'
  rw [hV] at g₃ p₃ m₃
  rw [hY] at g₃' p₃' m₃
  rw [hb] at p₀
  rw [hb'] at p₀'
  rw [hj] at g₀ g₀'
  rw [show m + (r + 2) = 2 * j + 1 by omega] at g₁ g₁'
  rw [show m + (r + 3) = 2 * j + 2 by omega] at g₂ g₂'
  rw [show m + (r + 4) = 2 * j + 3 by omega] at g₃ g₃'
  rw [show m + r = 2 * j - 1 by omega] at p₀ p₀'
  rw [show m + r + 1 = 2 * j by omega] at hc hc'
  simp only [List.map_cons, List.map_nil, twinList, List.cons.injEq, and_true] at q₀ q₀' q₂
  obtain ⟨hmP', -⟩ := q₀'
  obtain ⟨hmP, -⟩ := q₀
  obtain ⟨hmU₁, hmU₂, -⟩ := q₂
  have hM₁ : D.Matched A₁ B₁ := m₁ (A₁, B₁) (by simp)
  have hM₂ : D.Matched A₂ B₂ := m₁ (A₂, B₂) (by simp)
  have hM₃ : D.Matched V₃ Y₃ := m₃ (V₃, Y₃) (by simp)
  have dP := (g₀.2 P).1 (by simp)
  have dP' := (g₀'.2 P').1 (by simp)
  have dA₂ := (g₁.2 A₂).1 (by simp)
  have dB₁ := (g₁'.2 B₁).1 (by simp)
  have dU₁ := (g₂.2 U₁).1 (by simp)
  have dU₂ := (g₂.2 U₂).1 (by simp)
  have eP : Even (2 * j) := even_two_mul j
  have eU : Even (2 * j + 2) := eP.add even_two
  have hr₁ := p₁
  have hr₁' := p₁'
  have hr₂ := p₂
  simp only [List.map_cons, List.map_nil, levelRow, List.cons.injEq, and_true] at hr₁ hr₁' hr₂
  refine not_weedF_of_levels_of_le M hst h4 (j := j) (by omega)
    (hmod.imp_right fun h => ⟨h.1, h.2.1, by omega⟩) hc
    (isChainOf_comp_of_equiv σ (fun v => (hσ v).1) (fun v => (hσ v).2.2) hc')
    g₀ g₁ g₂ g₃
    (isLevelList_map_of_equiv σ (fun v => (hσ v).1) g₀' :
      IsLevelList M.dual.wgraph _ [σ P', σ Q'])
    (isLevelList_map_of_equiv σ (fun v => (hσ v).1) g₁' :
      IsLevelList M.dual.wgraph _ [σ B₁, σ B₂])
    (isLevelList_map_of_equiv σ (fun v => (hσ v).1) g₂' :
      IsLevelList M.dual.wgraph _ [σ X₁, σ X₂])
    (isLevelList_map_of_equiv σ (fun v => (hσ v).1) g₃' :
      IsLevelList M.dual.wgraph _ [σ Y₁, σ Y₂, σ Y₃])
    p₀ p₁ p₂ p₃
    ((map_levelRow_map_of_equiv σ (fun v => (hσ v).2.2) [c' (2 * j - 1)] [P', Q']).trans p₀')
    ((map_levelRow_map_of_equiv σ (fun v => (hσ v).2.2) [P', Q'] [B₁, B₂]).trans p₁')
    ((map_levelRow_map_of_equiv σ (fun v => (hσ v).2.2) [B₁, B₂] [X₁, X₂]).trans p₂')
    ((map_levelRow_map_of_equiv σ (fun v => (hσ v).2.2) [X₁, X₂] [Y₁, Y₂, Y₃]).trans p₃')
    (by rw [(hσ _).2.1]; exact hM₂.wt_eq hacr)
    (by rw [← hmU₂]; exact hleft _ ⟨U₂, rfl⟩)
    (by rw [(hσ _).2.1]; exact hM₃.wt_eq hacr) ?_ ?_ ?_ ?_
  · rw [htr A₁ B₁ P' hM₁ (dP'.symm ▸ eP) (Or.inr (by omega)), hmP', ← (hσ B₁).2.2 P',
      (M.dual.isGraded_wgraph (M.dual_isStandard hst)).adj_comm, (hσ P').2.2 B₁]
    exact hr₁'.1.1
  · rw [htl A₂ B₂ P hM₂ (dP.symm ▸ eP) (Or.inr (by omega)), hmP]
    exact hr₁.2.1
  · rw [htl A₂ B₂ U₁ hM₂ (dU₁.symm ▸ eU) (Or.inl (by omega)), hmU₁, hG.adj_comm]
    exact hr₂.1.2
  · rw [htl A₂ B₂ U₂ hM₂ (dU₂.symm ▸ eU) (Or.inl (by omega)), hmU₂, hG.adj_comm, hr₂.2.2.1.2]
    exact one_ne_zero

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- **Soundness of the test.** -/
theorem false_of_weedFDead (hst : L.IsStandard) (h4 : 4 < L.modulus ^ 2) {m r : ℕ}
    (hmod : L.modulus ^ 2 < 5 ∨ 5 < L.modulus ^ 2 ∧ L.modulus ^ 2 ≤ 21 / 4 ∧ 4 ≤ m + r)
    {c : ℕ → L.PrincipalVertex} {c' : ℕ → L.dual.PrincipalVertex}
    (hc : L.wgraph.IsChainOf (m + r + 1) c) (hc' : L.dual.wgraph.IsChainOf (m + r + 1) c')
    {lv : ℕ → List L.PrincipalVertex} {lv' : ℕ → List L.dual.PrincipalVertex}
    {s : List LevelUnits} (h : IsTruncationFrom (depthMatching L hst) m lv lv' s)
    (hdead : weedFDead r s = true) : False := by
  simp only [weedFDead, Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true] at hdead
  obtain ⟨hr, hs⟩ := hdead
  have hT := isTwist_twistedAdj hst
  rcases hs with hs | hs
  · obtain ⟨kv, kv', hkv⟩ := h.exists_of_hasTail hs
    exact false_of_weedFTail L hst h4 (Equiv.refl _) (fun v => ⟨rfl, rfl, fun _ => rfl⟩)
      (wt_depthMatching_left hst) (fun _ hn => wt_depthMatching_across hst hn) hT.twist_left
      hT.twist_right hr hmod hkv hc hc'
  · obtain ⟨kv, kv', hkv⟩ := h.exists_of_hasTail_exchange hs
    obtain ⟨σ, hσ, hσT⟩ := exists_dual_dual_equiv_twistedAdj L
    have hswap : ∀ z z', (depthMatching L hst).exchange.Matched z z' →
        (depthMatching L hst).Matched z' z := fun z z' ⟨n, hn, x, hx, hx'⟩ =>
      ⟨n, hn, ((depthMatching L hst).across n hn).symm x, hx', by
        rw [Equiv.apply_symm_apply, hx]⟩
    refine false_of_weedFTail L.dual (L.dual_isStandard hst) (by rwa [L.dual_modulus]) σ hσ
      (wt_depthMatching_right hst) (fun n hn v => ?_)
      (fun z z' w hm hw hd => ?_) (fun z z' v hm hv hd => ?_) hr (by rwa [L.dual_modulus]) hkv
      hc' hc
    · have := wt_depthMatching_across hst hn (((depthMatching L hst).across n hn).symm v)
      rw [Equiv.apply_symm_apply] at this
      exact this.symm
    · rw [hσT, hT.twist_right z' z w (hswap z z' hm) hw hd]
      exact (L.dual.isGraded_wgraph (L.dual_isStandard hst)).adj_comm _ _
    · rw [hσT, hT.twist_left z' z v (hswap z z' hm) hv hd]
      exact (L.isGraded_wgraph hst).adj_comm _ _

end SmallIndexSubfactors
