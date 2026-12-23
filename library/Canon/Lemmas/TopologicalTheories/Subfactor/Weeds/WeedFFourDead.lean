import Canon.Lemmas.TopologicalTheories.Subfactor.Weeds.WeedFFour
import Canon.Lemmas.SmallIndexSubfactors.Completeness.WeedFDead

/-!
# States that contain the weed F at the fourth depth

The test `SmallIndexSubfactors.weedFDead` also excludes the squared moduli in `(5, 21 / 4]` when
the weed forks at depth `4`: there the one-by-one block and the leaf of the dual graph give the
weights that `FarTopology.Subf.false_of_weedF_four` forbids. With
`SmallIndexSubfactors.false_of_weedFDead` this excludes the weed at every depth.

## Main results

* `FarTopology.Subf.false_of_weedFDead_of_five_lt`: no truncation with the weed F in this range.
-/

open LambdaLattice GapArithmetic Subfactor.Gap SmallIndexSubfactors
  SmallIndexSubfactors.Enumeration SmallIndexSubfactors.Vines

namespace FarTopology.Subf

/-- No weed F forking at depth `4` with squared modulus in `(5, 21 / 4]`, given by the rows of
its edge numbers, two equalities of weights and four numbers of twisted edges. -/
theorem not_weedFFour_of_levels {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
    (L : LambdaLattice 𝔄) (hst : L.IsStandard) (h5 : 5 < L.modulus ^ 2)
    (h21 : L.modulus ^ 2 ≤ 21 / 4) {c : ℕ → L.PrincipalVertex} {c' : ℕ → L.dual.PrincipalVertex}
    (hc : L.wgraph.IsChainOf 4 c) (hc' : L.dual.wgraph.IsChainOf 4 c')
    {P Q A₁ A₂ U₁ U₂ U₃ U₄ V₁ V₂ V₃ : L.PrincipalVertex} {P' Q' B₁ B₂ : L.dual.PrincipalVertex}
    (h₀ : IsLevelList L.wgraph 4 [P, Q]) (h₁ : IsLevelList L.wgraph 5 [A₁, A₂])
    (h₂ : IsLevelList L.wgraph 6 [U₁, U₂, U₃, U₄]) (h₃ : IsLevelList L.wgraph 7 [V₁, V₂, V₃])
    (h₀' : IsLevelList L.dual.wgraph 4 [P', Q']) (h₁' : IsLevelList L.dual.wgraph 5 [B₁, B₂])
    (r₀ : [P, Q].map (levelRow L.wgraph [c 3]) = [[1], [1]])
    (r₁ : [A₁, A₂].map (levelRow L.wgraph [P, Q]) = [[1, 0], [0, 1]])
    (r₂ : [U₁, U₂, U₃, U₄].map (levelRow L.wgraph [A₁, A₂]) = [[1, 0], [1, 0], [0, 1], [0, 1]])
    (r₃ : [V₁, V₂, V₃].map (levelRow L.wgraph [U₁, U₂, U₃, U₄]) =
      [[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]])
    (r₀' : [P', Q'].map (levelRow L.dual.wgraph [c' 3]) = [[1], [1]])
    (r₁' : [B₁, B₂].map (levelRow L.dual.wgraph [P', Q']) = [[1, 0], [1, 0]])
    (hA : L.dual.wgraph.wt B₂ = L.wgraph.wt A₂) (hU : L.wgraph.wt U₃ = L.wgraph.wt U₂)
    (tPA : twistedAdj L P' A₁ = 1) (tBP : twistedAdj L B₂ P = 0)
    (tB₁ : twistedAdj L B₂ U₁ = 0) (tB₂ : twistedAdj L B₂ U₂ ≠ 0) : False := by
  have hG := L.isGraded_wgraph hst
  have hG' := L.dual.isGraded_wgraph (L.dual_isStandard hst)
  rw [L.dual_modulus] at hG'
  have hone := weedF_oneByOne L (j := 2) le_rfl hc h₀ h₁ h₂ h₀' h₁' r₁ r₂ r₁' tPA tBP tB₁ tB₂
  simp only [List.map_cons, List.map_nil, levelRow, List.cons.injEq, and_true]
    at r₀ r₁ r₂ r₃ r₀' r₁'
  have hP := sum_map_add_sum_map_eq hG (isLevelList_chain hc (by omega : 3 < 4)) h₁ (w := P)
    ((h₀.2 P).1 (by simp))
  have hQ := sum_map_add_sum_map_eq hG (isLevelList_chain hc (by omega : 3 < 4)) h₁ (w := Q)
    ((h₀.2 Q).1 (by simp))
  have hA₁ := sum_map_add_sum_map_eq hG h₀ h₂ (w := A₁) ((h₁.2 A₁).1 (by simp))
  have hA₂ := sum_map_add_sum_map_eq hG h₀ h₂ (w := A₂) ((h₁.2 A₂).1 (by simp))
  have hU₁ := sum_map_add_sum_map_eq hG h₁ h₃ (w := U₁) ((h₂.2 U₁).1 (by simp))
  have hU₂ := sum_map_add_sum_map_eq hG h₁ h₃ (w := U₂) ((h₂.2 U₂).1 (by simp))
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, r₀, r₁, r₂, r₃, hU,
    Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, zero_add, add_zero]
    at hP hQ hA₁ hA₂ hU₁ hU₂
  have hPQ : P ≠ Q := by simpa using h₀.1
  have hPQ' : Q' ≠ P' := by
    have := h₀'.1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
      List.nodup_nil, and_self, and_true] at this
    exact Ne.symm this
  have hlev' : ∀ w, L.dual.wgraph.depth w = 4 ↔ w = Q' ∨ w = P' := fun w => by
    rw [or_comm]
    simp [← h₀'.2]
  have hsum := wt_add_wt_eq_cheb hG (by omega) hc hPQ (fun w => by simp [← h₀.2]) r₀.1 r₀.2
  have hsum' := wt_add_wt_eq_cheb hG' (by omega) hc' hPQ' hlev' r₀'.2 r₀'.1
  have hq' := (modulus_mul_wt_of_isLeaf hG' hc' (by omega) ((hlev' Q').2 (Or.inl rfl)) r₀'.2
    (fun y hy => by
      rcases List.mem_pair.1 ((h₁'.2 y).2 hy) with rfl | rfl
      · exact r₁'.1.2
      · exact r₁'.2.2)).trans (hG'.wt_chain_eq_cheb hc' 3 (by omega))
  rw [hG.wt_chain_eq_cheb hc 3 (by omega)] at hP hQ
  set d := L.modulus
  have hd : 0 < d := L.modulus_pos
  have c3 : cheb d 3 = d * (d ^ 2 - 2) := by rw [cheb_add_two, cheb_two, cheb_one]; ring
  have c4 : cheb d 4 = d ^ 4 - 3 * d ^ 2 + 1 := by rw [cheb_add_two, c3, cheb_two]; ring
  have hwQ' : L.dual.wgraph.wt Q' = d ^ 2 - 2 := mul_left_cancel₀ hd.ne' (hq'.trans c3)
  have ha₁ : L.wgraph.wt A₁ = d * (L.wgraph.wt P - (d ^ 2 - 2)) := by
    linear_combination hP - c3
  have ha₂ : L.wgraph.wt A₂ = d * (L.wgraph.wt Q - (d ^ 2 - 2)) := by
    linear_combination hQ - c3
  have hu₁ : L.wgraph.wt U₁ = L.wgraph.wt P - (d ^ 2 - 2) :=
    mul_left_cancel₀ hd.ne' (hU₁.symm.trans ha₁)
  have hu₂ : L.wgraph.wt U₂ = (d ^ 2 - 2) * L.wgraph.wt U₁ - (d ^ 2 - 2) := by
    linear_combination hA₁ + d * ha₁ - (d ^ 2 - 1) * hu₁
  have hU₂r : L.wgraph.wt U₁ < L.wgraph.wt U₂ := by
    have : 0 < d * ((d ^ 2 - 2) * L.wgraph.wt U₁ - (d ^ 2 - 2) - L.wgraph.wt U₁) :=
      lt_of_lt_of_eq (hG.wt_pos V₁) (by linear_combination hU₂ + d * hu₂ - hU₁)
    linarith [pos_of_mul_pos_right this hd.le]
  obtain ⟨hsQ, hsP, hU4⟩ := weedF_four_bounds h5 h21 (R := L.dual.wgraph.wt P')
    (τ := d ^ 2 - 2) (r := L.wgraph.wt U₁) (q := L.wgraph.wt Q - (d ^ 2 - 2))
    (by linear_combination hsum' + c4 - hwQ') rfl (hG.wt_pos U₁)
    (by linear_combination hsum + hu₁ - hsum' + hwQ')
    (by
      rw [hA, ha₁, ha₂, hu₂, ← hu₁] at hone
      linear_combination hone + d ^ 2 * L.wgraph.wt U₁ * (hsum + hu₁ - hsum' + hwQ'))
  refine false_of_weedF_four hst (c := c) (P := P) (Q := Q) (A₁ := A₁) (A₂ := A₂) (U₁ := U₁)
    (U₂ := U₂) (U₃ := U₃) (U₄ := U₄) (V₁ := V₁) (V₂ := V₂) (V₃ := V₃)
    ⟨hc, h₀, h₁, h₂, h₃, ⟨r₀.1, r₀.2⟩, ⟨r₁.1.1, r₁.1.2, r₁.2.1, r₁.2.2⟩,
      ⟨r₂.1.1, r₂.2.1.1, r₂.2.2.1.1, r₂.2.2.2.1⟩, ⟨r₂.1.2, r₂.2.1.2, r₂.2.2.1.2, r₂.2.2.2.2⟩,
      ⟨r₃.1.1, r₃.2.1.1, r₃.2.2.1⟩, r₃.1.2.1, r₃.2.1.2.1, r₃.2.2.2.1⟩
    (τ := d ^ 2 - 2) ?_ ?_ hu₂ hU₂r (hU ▸ hU₂r) ?_ ?_ ?_
  · rw [hG.wt_chain_eq_cheb hc 2 (by omega), cheb_two]
    ring
  · linarith
  · rw [show L.wgraph.wt U₄ = (d ^ 2 - 1) * (L.wgraph.wt Q - (d ^ 2 - 2)) -
        (d ^ 2 - 2) * L.wgraph.wt U₁ by linear_combination hA₂ + d * ha₂ - hu₂]
    exact hU4
  · linarith
  · linarith

/-- The weed F forking at depth `4` in the graph of a standard λ-lattice and a graph with a
bijection onto that of its dual, in which the twisted edges are the edges through a matching. -/
theorem false_of_weedFTail_four {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
    (M : LambdaLattice 𝔄) (hst : M.IsStandard) (h5 : 5 < M.modulus ^ 2)
    (h21 : M.modulus ^ 2 ≤ 21 / 4) {V' : Type*} {G' : WGraph V'}
    (σ : V' ≃ M.dual.PrincipalVertex)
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
    {m r : ℕ} (hr : 2 ≤ r) (hmr : m + r ≤ 3) {kv : ℕ → List M.PrincipalVertex}
    {kv' : ℕ → List V'} (h : IsTruncationFrom D m kv kv' (chainState r ++ weedFTail))
    {c : ℕ → M.PrincipalVertex} {c' : ℕ → V'} (hc : M.wgraph.IsChainOf (m + r + 1) c)
    (hc' : G'.IsChainOf (m + r + 1) c') : False := by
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
  have hm3 : m + r = 3 := by
    obtain ⟨k, hk⟩ := heven
    omega
  obtain ⟨g₀, g₀', p₀, p₀'⟩ := h.rows_tail (i := 0) (by simp [weedFTail])
  obtain ⟨g₁, g₁', p₁, p₁'⟩ := h.rows_tail (i := 1) (by simp [weedFTail])
  obtain ⟨g₂, -, p₂, -⟩ := h.rows_tail (i := 2) (by simp [weedFTail])
  obtain ⟨g₃, -, p₃, -⟩ := h.rows_tail (i := 3) (by simp [weedFTail])
  obtain ⟨q₀, q₀'⟩ := h.twinList_tail (i := 0) (by simp [weedFTail]) he
  obtain ⟨q₂, -⟩ := h.twinList_tail (i := 2) (by simp [weedFTail]) (he.add even_two)
  have m₁ := h.matched_tail (i := 1) (by simp [weedFTail]) he.add_one
  simp only [Nat.add_zero, show r + 1 + 1 = r + 2 from rfl, show r + 2 + 1 = r + 3 from rfl,
    show r + 3 + 1 = r + 4 from rfl, weedFTail, List.getElem_cons_zero, List.getElem_cons_succ,
    LevelUnits.leftRows, LevelUnits.rightRows, LevelUnits.leftUnits, LevelUnits.rightUnits,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, unitRows, List.cons_append,
    List.nil_append, List.append_nil] at g₀ g₀' g₁ g₁' g₂ g₃ p₀ p₀' p₁ p₁' p₂ p₃ q₀ q₀' q₂ m₁
  obtain ⟨P, Q, hP⟩ := List.length_eq_two.1
    (show (kv (r + 1)).length = 2 by simpa using congrArg List.length p₀)
  obtain ⟨P', Q', hP'⟩ := List.length_eq_two.1
    (show (kv' (r + 1)).length = 2 by simpa using congrArg List.length p₀')
  obtain ⟨A₁, A₂, hA⟩ := List.length_eq_two.1
    (show (kv (r + 2)).length = 2 by simpa using congrArg List.length p₁)
  obtain ⟨B₁, B₂, hB⟩ := List.length_eq_two.1
    (show (kv' (r + 2)).length = 2 by simpa using congrArg List.length p₁')
  obtain ⟨U₁, U₂, U₃, U₄, hU⟩ : ∃ a b c d, kv (r + 3) = [a, b, c, d] := by
    have hl : (kv (r + 3)).length = 4 := by simpa using congrArg List.length p₂
    match kv (r + 3), hl with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  obtain ⟨V₁, V₂, V₃, hV⟩ := List.length_eq_three.1
    (show (kv (r + 4)).length = 3 by simpa using congrArg List.length p₃)
  rw [hP] at g₀ p₀ p₁ q₀
  rw [hP'] at g₀' p₀' p₁' q₀'
  rw [hA] at g₁ p₁ p₂ m₁
  rw [hB] at g₁' p₁' m₁
  rw [hU] at g₂ p₂ p₃ q₂
  rw [hV] at g₃ p₃
  rw [hb, hm3] at p₀
  rw [hb', hm3] at p₀'
  rw [show m + (r + 1) = 4 by omega] at g₀ g₀'
  rw [show m + (r + 2) = 5 by omega] at g₁ g₁'
  rw [show m + (r + 3) = 6 by omega] at g₂
  rw [show m + (r + 4) = 7 by omega] at g₃
  rw [show m + r + 1 = 4 by omega] at hc hc'
  simp only [List.map_cons, List.map_nil, twinList, List.cons.injEq, and_true] at q₀ q₀' q₂
  obtain ⟨hmP', -⟩ := q₀'
  obtain ⟨hmP, -⟩ := q₀
  obtain ⟨hmU₁, hmU₂, -⟩ := q₂
  have hM₁ : D.Matched A₁ B₁ := m₁ (A₁, B₁) (by simp)
  have hM₂ : D.Matched A₂ B₂ := m₁ (A₂, B₂) (by simp)
  have dP := (g₀.2 P).1 (by simp)
  have dP' := (g₀'.2 P').1 (by simp)
  have dA₂ := (g₁.2 A₂).1 (by simp)
  have dB₁ := (g₁'.2 B₁).1 (by simp)
  have dU₁ := (g₂.2 U₁).1 (by simp)
  have dU₂ := (g₂.2 U₂).1 (by simp)
  have e4 : Even 4 := ⟨2, rfl⟩
  have e6 : Even 6 := ⟨3, rfl⟩
  have hr₁ := p₁
  have hr₁' := p₁'
  have hr₂ := p₂
  simp only [List.map_cons, List.map_nil, levelRow, List.cons.injEq, and_true] at hr₁ hr₁' hr₂
  refine not_weedFFour_of_levels M hst h5 h21 hc
    (isChainOf_comp_of_equiv σ (fun v => (hσ v).1) (fun v => (hσ v).2.2) hc') g₀ g₁ g₂ g₃
    (isLevelList_map_of_equiv σ (fun v => (hσ v).1) g₀' :
      IsLevelList M.dual.wgraph _ [σ P', σ Q'])
    (isLevelList_map_of_equiv σ (fun v => (hσ v).1) g₁' :
      IsLevelList M.dual.wgraph _ [σ B₁, σ B₂])
    p₀ p₁ p₂ p₃
    ((map_levelRow_map_of_equiv σ (fun v => (hσ v).2.2) [c' 3] [P', Q']).trans p₀')
    ((map_levelRow_map_of_equiv σ (fun v => (hσ v).2.2) [P', Q'] [B₁, B₂]).trans p₁')
    (by rw [(hσ _).2.1]; exact hM₂.wt_eq hacr) (by rw [← hmU₂]; exact hleft _ ⟨U₂, rfl⟩)
    ?_ ?_ ?_ ?_
  · rw [htr A₁ B₁ P' hM₁ (dP'.symm ▸ e4) (Or.inr (by omega)), hmP', ← (hσ B₁).2.2 P',
      (M.dual.isGraded_wgraph (M.dual_isStandard hst)).adj_comm, (hσ P').2.2 B₁]
    exact hr₁'.1.1
  · rw [htl A₂ B₂ P hM₂ (dP.symm ▸ e4) (Or.inr (by omega)), hmP]
    exact hr₁.2.1
  · rw [htl A₂ B₂ U₁ hM₂ (dU₁.symm ▸ e6) (Or.inl (by omega)), hmU₁,
      (M.isGraded_wgraph hst).adj_comm]
    exact hr₂.1.2
  · rw [htl A₂ B₂ U₂ hM₂ (dU₂.symm ▸ e6) (Or.inl (by omega)), hmU₂,
      (M.isGraded_wgraph hst).adj_comm, hr₂.2.2.1.2]
    exact one_ne_zero

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- **No weed F with squared modulus in `(5, 21 / 4]`**, whatever the depth of the fork. -/
theorem false_of_weedFDead_of_five_lt (hst : L.IsStandard) (h5 : 5 < L.modulus ^ 2)
    (h21 : L.modulus ^ 2 ≤ 21 / 4) {m r : ℕ} {c : ℕ → L.PrincipalVertex}
    {c' : ℕ → L.dual.PrincipalVertex} (hc : L.wgraph.IsChainOf (m + r + 1) c)
    (hc' : L.dual.wgraph.IsChainOf (m + r + 1) c') {lv : ℕ → List L.PrincipalVertex}
    {lv' : ℕ → List L.dual.PrincipalVertex} {s : List LevelUnits}
    (h : IsTruncationFrom (depthMatching L hst) m lv lv' s) (hdead : weedFDead r s = true) :
    False := by
  rcases le_or_gt 4 (m + r) with hmr | hmr
  · exact false_of_weedFDead hst (by linarith) (Or.inr ⟨h5, h21, hmr⟩) hc hc' h hdead
  simp only [weedFDead, Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true] at hdead
  obtain ⟨hr, hs⟩ := hdead
  have hT := isTwist_twistedAdj hst
  rcases hs with hs | hs
  · obtain ⟨kv, kv', hkv⟩ := h.exists_of_hasTail hs
    exact false_of_weedFTail_four L hst h5 h21 (Equiv.refl _) (fun v => ⟨rfl, rfl, fun _ => rfl⟩)
      (wt_depthMatching_left hst) (fun _ hn => wt_depthMatching_across hst hn) hT.twist_left
      hT.twist_right hr (by omega) hkv hc hc'
  · obtain ⟨kv, kv', hkv⟩ := h.exists_of_hasTail_exchange hs
    obtain ⟨σ, hσ, hσT⟩ := exists_dual_dual_equiv_twistedAdj L
    have hswap : ∀ z z', (depthMatching L hst).exchange.Matched z z' →
        (depthMatching L hst).Matched z' z := fun z z' ⟨n, hn, x, hx, hx'⟩ =>
      ⟨n, hn, ((depthMatching L hst).across n hn).symm x, hx', by
        rw [Equiv.apply_symm_apply, hx]⟩
    refine false_of_weedFTail_four L.dual (L.dual_isStandard hst) (by rwa [L.dual_modulus])
      (by rwa [L.dual_modulus]) σ hσ (wt_depthMatching_right hst) (fun n hn v => ?_)
      (fun z z' w hm hw hd => ?_) (fun z z' v hm hv hd => ?_) hr (by omega) hkv hc' hc
    · have := wt_depthMatching_across hst hn (((depthMatching L hst).across n hn).symm v)
      rw [Equiv.apply_symm_apply] at this
      exact this.symm
    · rw [hσT, hT.twist_right z' z w (hswap z z' hm) hw hd]
      exact (L.dual.isGraded_wgraph (L.dual_isStandard hst)).adj_comm _ _
    · rw [hσT, hT.twist_left z' z v (hswap z z' hm) hv hd]
      exact (L.isGraded_wgraph hst).adj_comm _ _

end FarTopology.Subf
