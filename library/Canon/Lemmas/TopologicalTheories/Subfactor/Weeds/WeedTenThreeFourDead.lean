import Canon.Lemmas.TopologicalTheories.Subfactor.Weeds.WeedTenThree
import Canon.Lemmas.TopologicalTheories.Subfactor.Weeds.WeedTenThreeFour

/-!
# States that contain W10.3 or W10.4 forking at the fourth depth

A state with one of the tails `FarTopology.Subf.weedTenThreeTails`, in either orientation, that
forks at depth `4` gives on one side the graph of `FarTopology.Subf.IsWeedTenThreeFour` with a
self-dual `a`; the other side, with the univalent branch, gives the weight of `A`. So no standard
λ-lattice with squared modulus in `(5, 21 / 4]` has such a truncation.

## Main results

* `FarTopology.Subf.false_of_weedTenThreeTails_four`: no such truncation.
-/

open GapArithmetic LambdaLattice Subfactor.Gap SmallIndexSubfactors
  SmallIndexSubfactors.Enumeration SmallIndexSubfactors.Vines

namespace FarTopology.Subf

/-- Either weed at the fourth depth in the graph of a standard λ-lattice and a graph with a
bijection onto that of its dual. -/
theorem false_of_weedTenThreeTail_four {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] (M : LambdaLattice 𝔄) (hst : M.IsStandard) (h5 : 5 < M.modulus ^ 2)
    (h21 : M.modulus ^ 2 ≤ 21 / 4) {V' : Type*} {G' : WGraph V'}
    (σ : V' ≃ M.dual.PrincipalVertex)
    (hσ : ∀ v, M.dual.wgraph.depth (σ v) = G'.depth v ∧ M.dual.wgraph.wt (σ v) = G'.wt v ∧
      ∀ w, M.dual.wgraph.adj (σ v) (σ w) = G'.adj v w)
    {D : DepthMatching M.wgraph G'}
    (hdual : ∀ (v : M.PrincipalVertex) (hv : Even v.1),
      (evenDual M hst hv ⟨v, rfl⟩).1 = D.leftMap v)
    (hacr : ∀ n (hn : Odd n) (v : {v // M.wgraph.depth v = n}),
      G'.wt (D.across n hn v).1 = M.wgraph.wt v.1)
    {m r : ℕ} (hmr : m + r = 3) {above : List (List ℕ ⊕ List ℕ × List ℕ)} {row' row : List ℕ}
    (habove : above.flatMap unitRows = [[1, 0], [1, 0]])
    (hrow : row' = [1, 0, 0] ∧ row = [0, 1, 0, 0] ∨ row' = [0, 1, 0] ∧ row = [0, 0, 0, 1])
    {kv : ℕ → List M.PrincipalVertex} {kv' : ℕ → List V'}
    (h : IsTruncationFrom D m kv kv' (chainState r ++ weedTenThreeTail above row' row))
    {c : ℕ → M.PrincipalVertex} {c' : ℕ → V'} (hc : M.wgraph.IsChainOf (m + r + 1) c)
    (hc' : G'.IsChainOf (m + r + 1) c') : False := by
  have hb := levelList_eq_chain hc (Nat.lt_succ_self _)
    (h.isLevelList_left r (by simp [length_chainState]))
  have hb' := levelList_eq_chain hc' (Nat.lt_succ_self _)
    (h.isLevelList_right r (by simp [length_chainState]))
  have he : Even (r + 1) := h.even_add_iff.1 ⟨2, by omega⟩
  obtain ⟨g₀, g₀', p₀, p₀'⟩ := h.rows_tail (i := 0) (by simp [weedTenThreeTail])
  obtain ⟨g₁, g₁', p₁, p₁'⟩ := h.rows_tail (i := 1) (by simp [weedTenThreeTail])
  obtain ⟨g₂, g₂', p₂, p₂'⟩ := h.rows_tail (i := 2) (by simp [weedTenThreeTail])
  obtain ⟨g₃, g₃', p₃, p₃'⟩ := h.rows_tail (i := 3) (by simp [weedTenThreeTail])
  obtain ⟨q₀, -⟩ := h.twinList_tail (i := 0) (by simp [weedTenThreeTail]) he
  have m₁ := h.matched_tail (i := 1) (by simp [weedTenThreeTail]) he.add_one
  simp only [Nat.add_zero, show r + 1 + 1 = r + 2 from rfl, show r + 2 + 1 = r + 3 from rfl,
    show r + 3 + 1 = r + 4 from rfl, weedTenThreeTail, List.getElem_cons_zero,
    List.getElem_cons_succ, LevelUnits.leftRows, LevelUnits.rightRows, LevelUnits.leftUnits,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, habove, unitRows,
    List.cons_append, List.nil_append, List.append_nil]
    at g₀ g₀' g₁ g₁' g₂ g₂' g₃ g₃' p₀ p₀' p₁ p₁' p₂ p₂' p₃ p₃' q₀ m₁
  obtain ⟨A₀, A₁, hA⟩ := List.length_eq_two.1
    (show (kv (r + 1)).length = 2 by simpa using congrArg List.length p₀)
  obtain ⟨P, Q, hP⟩ := List.length_eq_two.1
    (show (kv' (r + 1)).length = 2 by simpa using congrArg List.length p₀')
  obtain ⟨B₀, B₁, hB⟩ := List.length_eq_two.1
    (show (kv (r + 2)).length = 2 by simpa using congrArg List.length p₁)
  obtain ⟨R₀, R₁, hR⟩ := List.length_eq_two.1
    (show (kv' (r + 2)).length = 2 by simpa using congrArg List.length p₁')
  obtain ⟨T₀, T₁, T₂, hT⟩ := List.length_eq_three.1
    (show (kv (r + 3)).length = 3 by simpa using congrArg List.length p₂)
  obtain ⟨S₀, S₁, S₂, S₃, hS⟩ : ∃ S₀ S₁ S₂ S₃, kv' (r + 3) = [S₀, S₁, S₂, S₃] := by
    have : (kv' (r + 3)).length = 4 := by simpa using congrArg List.length p₂'
    match hl : kv' (r + 3), this with
    | [a, b, e, f], _ => exact ⟨a, b, e, f, rfl⟩
  obtain ⟨W, hW⟩ := List.length_eq_one_iff.1
    (show (kv (r + 4)).length = 1 by simpa using congrArg List.length p₃)
  obtain ⟨W', hW'⟩ := List.length_eq_one_iff.1
    (show (kv' (r + 4)).length = 1 by simpa using congrArg List.length p₃')
  rw [hA] at g₀ p₀ p₁ q₀
  rw [hP] at g₀' p₀' p₁'
  rw [hB] at g₁ p₁ p₂ m₁
  rw [hR] at g₁' p₁' p₂' m₁
  rw [hT] at g₂ p₂ p₃
  rw [hS] at g₂' p₂' p₃'
  rw [hW] at g₃ p₃
  rw [hW'] at g₃' p₃'
  rw [hb, hmr] at p₀
  rw [hb', hmr] at p₀'
  rw [show m + (r + 1) = 4 by omega] at g₀ g₀'
  rw [show m + (r + 2) = 5 by omega] at g₁ g₁'
  rw [show m + (r + 3) = 6 by omega] at g₂ g₂'
  rw [show m + (r + 4) = 7 by omega] at g₃ g₃'
  rw [show m + r + 1 = 4 by omega] at hc hc'
  simp only [List.map_cons, List.map_nil, twinList, List.cons.injEq, and_true] at q₀
  obtain ⟨hmA₀, hmA₁⟩ := q₀
  have hwt : ∀ {z : M.PrincipalVertex} {z' : V'}, D.Matched z z' →
      M.dual.wgraph.wt (σ z') = M.wgraph.wt z := fun {z z'} hm =>
    (hσ z').2.1.trans (hm.wt_eq hacr)
  -- the graph with the univalent branch
  have hG' : M.dual.wgraph.IsGraded M.modulus := by
    have := M.dual.isGraded_wgraph (M.dual_isStandard hst)
    rwa [M.dual_modulus] at this
  have hch := isChainOf_comp_of_equiv σ (fun v => (hσ v).1) (fun v => (hσ v).2.2) hc'
  have f₀ : IsLevelList M.dual.wgraph 4 [σ P, σ Q] :=
    isLevelList_map_of_equiv σ (fun v => (hσ v).1) g₀'
  have f₁ : IsLevelList M.dual.wgraph (3 + 2) [σ R₀, σ R₁] :=
    isLevelList_map_of_equiv σ (fun v => (hσ v).1) g₁'
  have f₂ : IsLevelList M.dual.wgraph 6 [σ S₀, σ S₁, σ S₂, σ S₃] :=
    isLevelList_map_of_equiv σ (fun v => (hσ v).1) g₂'
  have f₃ : IsLevelList M.dual.wgraph 7 [σ W'] :=
    isLevelList_map_of_equiv σ (fun v => (hσ v).1) g₃'
  have e₀ := (map_levelRow_map_of_equiv σ (fun v => (hσ v).2.2) [c' 3] [P, Q]).trans p₀'
  have e₁ := (map_levelRow_map_of_equiv σ (fun v => (hσ v).2.2) [P, Q] [R₀, R₁]).trans p₁'
  have e₂ := (map_levelRow_map_of_equiv σ (fun v => (hσ v).2.2) [R₀, R₁]
    [S₀, S₁, S₂, S₃]).trans p₂'
  have e₃ := (map_levelRow_map_of_equiv σ (fun v => (hσ v).2.2) [S₀, S₁, S₂, S₃] [W']).trans p₃'
  simp only [List.map_cons, List.map_nil, levelRow, List.cons.injEq, and_true]
    at p₀ p₁ p₂ p₃ e₀ e₁ e₂ e₃
  have qP := sum_map_add_sum_map_eq hG' (isLevelList_chain hch (by omega : 3 < 4)) f₁ (w := σ P)
    ((f₀.2 _).1 (by simp))
  have qR₀ := sum_map_add_sum_map_eq hG' f₀ f₂ (w := σ R₀) ((f₁.2 _).1 (by simp))
  have qR₁ := sum_map_add_sum_map_eq hG' f₀ f₂ (w := σ R₁) ((f₁.2 _).1 (by simp))
  have qS₀ := sum_map_add_sum_map_eq hG' f₁ f₃ (w := σ S₀) ((f₂.2 _).1 (by simp))
  have qS₁ := sum_map_add_sum_map_eq hG' f₁ f₃ (w := σ S₁) ((f₂.2 _).1 (by simp))
  have qS₂ := sum_map_add_sum_map_eq hG' f₁ f₃ (w := σ S₂) ((f₂.2 _).1 (by simp))
  have qS₃ := sum_map_add_sum_map_eq hG' f₁ f₃ (w := σ S₃) ((f₂.2 _).1 (by simp))
  have hsum := wt_add_wt_eq_cheb hG' (by omega) hch (show σ P ≠ σ Q by simpa using f₀.1)
    (fun w => by simp [← f₀.2]) e₀.1 e₀.2
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    hG'.wt_chain_eq_cheb hch 3 (by omega)] at qP
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Function.comp_apply, e₀,
    e₁, e₂, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, zero_add, add_zero]
    at qP qR₀ qR₁ qS₀ qS₁ qS₂ qS₃
  set d := M.modulus
  have hd : 0 < d := M.modulus_pos
  have c3 : cheb d 3 = d * (d ^ 2 - 2) := by rw [cheb_add_two, cheb_two, cheb_one]; ring
  have c4 : cheb d 4 = d ^ 4 - 3 * d ^ 2 + 1 := by rw [cheb_add_two, c3, cheb_two]; ring
  have hwQ : M.dual.wgraph.wt (σ Q) = d ^ 4 - 4 * d ^ 2 + 3 := by
    linear_combination hsum + c4 - mul_left_cancel₀ hd.ne' (qP.symm.trans c3)
  rcases hrow with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [List.cons.injEq, and_true] at p₃ e₃ <;>
    simp only [e₃, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero]
      at qS₀ qS₁ qS₂ qS₃
  · refine false_of_weedTenThree_four hst h5 h21 (c := c) (a := A₁) (b := A₀) (A := B₀) (B := B₁)
      (Ta := T₁) (Tm := T₂) (Tb := T₀) (W := W)
      ⟨hc, g₀.of_perm (List.Perm.swap _ _ _), g₁,
        g₂.of_perm (List.perm_append_comm (l₁ := [T₁, T₂]) (l₂ := [T₀])), g₃,
        ⟨p₀.2, p₀.1⟩, ⟨p₁.1.2, p₁.1.1, p₁.2.2, p₁.2.1⟩,
        ⟨p₂.2.1.1, p₂.2.1.2, p₂.2.2.1, p₂.2.2.2, p₂.1.1, p₂.1.2⟩,
        ⟨p₃.2.1, p₃.2.2, p₃.1⟩⟩ ((hdual _ _).trans hmA₁) ?_
    rw [← hwt (m₁ (B₀, R₀) (by simp))]
    linear_combination -d * qR₀ - qS₂ - qS₃ + d * hwQ
  · refine false_of_weedTenThree_four hst h5 h21 (c := c) (a := A₀) (b := A₁) (A := B₁) (B := B₀)
      (Ta := T₀) (Tm := T₂) (Tb := T₁) (W := W)
      ⟨hc, g₀, g₁.of_perm (List.Perm.swap _ _ _),
        g₂.of_perm ((List.Perm.swap _ _ _).cons _), g₃,
        p₀, ⟨p₁.2.1, p₁.2.2, p₁.1.1, p₁.1.2⟩,
        ⟨p₂.1.2, p₂.1.1, p₂.2.2.2, p₂.2.2.1, p₂.2.1.2, p₂.2.1.1⟩,
        ⟨p₃.1, p₃.2.2, p₃.2.1⟩⟩ ((hdual _ _).trans hmA₀) ?_
    rw [← hwt (m₁ (B₁, R₁) (by simp))]
    linear_combination -d * qR₁ - qS₀ - qS₁ + d * hwQ

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- **No W10.3 or W10.4 forking at depth `4`** with squared modulus in `(5, 21 / 4]`. -/
theorem false_of_weedTenThreeTails_four (hst : L.IsStandard) (h5 : 5 < L.modulus ^ 2)
    (h21 : L.modulus ^ 2 ≤ 21 / 4) {m r : ℕ} (hmr : m + r = 3) {c : ℕ → L.PrincipalVertex}
    {c' : ℕ → L.dual.PrincipalVertex} (hc : L.wgraph.IsChainOf (m + r + 1) c)
    (hc' : L.dual.wgraph.IsChainOf (m + r + 1) c') {lv : ℕ → List L.PrincipalVertex}
    {lv' : ℕ → List L.dual.PrincipalVertex} {s : List LevelUnits}
    (h : IsTruncationFrom (depthMatching L hst) m lv lv' s)
    (hs : (weedTenThreeTails.any fun t =>
      hasTail r t s || hasTail r (t.map LevelUnits.exchange) s) = true) : False := by
  simp only [weedTenThreeTails, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true]
    at hs
  obtain ⟨above, row', row, habove, hrow, hs⟩ : ∃ above row' row,
      above.flatMap unitRows = [[1, 0], [1, 0]] ∧
      (row' = [1, 0, 0] ∧ row = [0, 1, 0, 0] ∨ row' = [0, 1, 0] ∧ row = [0, 0, 0, 1]) ∧
      (hasTail r (weedTenThreeTail above row' row) s = true ∨
        hasTail r ((weedTenThreeTail above row' row).map LevelUnits.exchange) s = true) :=
    hs.elim (fun e => ⟨_, _, _, rfl, Or.inl ⟨rfl, rfl⟩, e⟩)
      fun e => ⟨_, _, _, rfl, Or.inr ⟨rfl, rfl⟩, e⟩
  rcases hs with hs | hs
  · obtain ⟨kv, kv', hkv⟩ := h.exists_of_hasTail hs
    exact false_of_weedTenThreeTail_four L hst h5 h21 (Equiv.refl _)
      (fun v => ⟨rfl, rfl, fun _ => rfl⟩)
      (fun v hv => congrArg Subtype.val (depthDual_of_even hst hv ⟨v, rfl⟩).symm)
      (fun _ hn => wt_depthMatching_across hst hn) hmr habove hrow hkv hc hc'
  · obtain ⟨kv, kv', hkv⟩ := h.exists_of_hasTail_exchange hs
    obtain ⟨σ, -, hσ⟩ := exists_wgraph_dual_dual_equiv L
    refine false_of_weedTenThreeTail_four L.dual (L.dual_isStandard hst)
      (by rwa [L.dual_modulus]) (by rwa [L.dual_modulus]) σ hσ
      (fun v hv =>
        congrArg Subtype.val (depthDual_of_even (L.dual_isStandard hst) hv ⟨v, rfl⟩).symm)
      (fun n hn v => ?_) hmr habove hrow hkv hc' hc
    have := wt_depthMatching_across hst hn (((depthMatching L hst).across n hn).symm v)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm

end FarTopology.Subf
