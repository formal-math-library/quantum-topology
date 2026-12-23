import Canon.Lemmas.TopologicalTheories.Subfactor.LoneNeighbour.LongTail

/-!
# A univalent branch opposite one with a short dual

Both graphs branch in two at an even depth, one branch `A` of the first graph is univalent and the
vertex `B` above the other one that is paired with the branch not opposite `A` ends at once: it
has no vertex above it, or one univalent one. Then the branch `P` opposite `A` is at least as
heavy as in the long tails, so the square at the branch point fails as it does there.

## Main definitions

* `FarTopology.Subf.shortBranchDead`: the test.

## Main results

* `FarTopology.Subf.false_of_shortBranchDead`: soundness of the test.
-/

namespace FarTopology.Subf

open GapArithmetic LambdaLattice Subfactor.Gap SmallIndexSubfactors
  SmallIndexSubfactors.Enumeration SmallIndexSubfactors.Vines

/-- The two depths at which the graphs branch. -/
def shortBranchHead : List LevelUnits :=
  [.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
    .odd [([0, 1], [0, 1]), ([0, 1], [1, 0])]]

/-- The depths that end the short vertex: nothing above it, in two forms, or one univalent
vertex. -/
def shortBranchTails : List (List LevelUnits) :=
  [shortBranchHead ++ [.even [Sum.inl [0, 1]] [Sum.inl [0, 1], Sum.inr ([0, 1], [1, 0])]],
    shortBranchHead ++ [.even [Sum.inl [0, 1], Sum.inl [0, 1]]
      [Sum.inl [0, 1], Sum.inl [0, 1], Sum.inr ([0, 1], [1, 0])]],
    shortBranchHead ++ [.even [Sum.inl [0, 1], Sum.inl [0, 1], Sum.inl [1, 0]]
      [Sum.inl [0, 1], Sum.inl [1, 1]], .odd [([0, 1, 0], [1, 0]), ([1, 0, 0], [1, 0])]]]

/-- The test on a state with `r` chain edges. -/
def shortBranchDead (r : ℕ) (s : List LevelUnits) : Bool :=
  Nat.ble 2 r &&
    shortBranchTails.any fun t => hasTail r t s || hasTail r (t.map LevelUnits.exchange) s

section Weights

variable {V V' : Type*} {G : WGraph V} {G' : WGraph V'} {d : ℝ} {D : DepthMatching G G'}
  {m r : ℕ} {c : ℕ → V} {c' : ℕ → V'} {kv : ℕ → List V} {kv' : ℕ → List V'}

/-- The equations of the branches of a truncation with the two first depths. -/
theorem wt_shortBranchHead (hG : G.IsGraded d) (hG' : G'.IsGraded d)
    (hacr : ∀ n (hn : Odd n) (v : {v // G.depth v = n}), G'.wt (D.across n hn v).1 = G.wt v.1)
    (hr : 1 ≤ r) (hc : G.IsChainOf (m + r + 1) c) (hc' : G'.IsChainOf (m + r + 1) c')
    {u : LevelUnits} {us : List LevelUnits}
    (h : IsTruncationFrom D m kv kv' (chainState r ++ (shortBranchHead ++ u :: us))) :
    Even (r + 1) ∧ ∃ A P B B', (kv (r + 1))[0]? = some A ∧ (kv' (r + 1))[0]? = some P ∧
      kv (r + 2) = [B, B'] ∧ d * G.wt A = cheb d (m + r) ∧
      d * G.wt B = cheb d (m + r + 1) - G.wt A +
        ((kv (r + 3)).map fun y => (G.adj B y : ℝ) * G.wt y).sum ∧
      d * G'.wt P = d * (cheb d (m + r + 1) - G.wt A) - G.wt B := by
  have heven : Even (m + (r + 1)) := by
    have := h.describes r (by simp [length_chainState, shortBranchHead])
    rw [List.getElem_append_right (by simp [length_chainState])] at this
    simp only [length_chainState, Nat.sub_self, shortBranchHead, List.cons_append,
      List.getElem_cons_zero] at this
    exact this.1
  have he : Even (r + 1) := h.even_add_iff.1 heven
  obtain ⟨g₀, g₀', p₀, p₀'⟩ := h.rows_tail (i := 0) (by simp [shortBranchHead])
  obtain ⟨g₁, g₁', p₁, p₁'⟩ := h.rows_tail (i := 1) (by simp [shortBranchHead])
  obtain ⟨g₂, -, -, -⟩ := h.rows_tail (i := 2) (by simp [shortBranchHead])
  have m₁ := h.matched_tail (i := 1) (by simp [shortBranchHead]) he.add_one
  simp only [Nat.add_zero, show r + 1 + 1 = r + 2 from rfl, show r + 2 + 1 = r + 3 from rfl,
    shortBranchHead, List.cons_append, List.nil_append, List.getElem_cons_zero,
    List.getElem_cons_succ, LevelUnits.leftRows, LevelUnits.rightRows, List.flatMap_cons,
    List.flatMap_nil, List.map_cons, List.map_nil, unitRows, List.append_nil]
    at g₀ g₀' g₁ g₁' g₂ p₀ p₀' p₁ p₁' m₁
  obtain ⟨A₀, A₁, hA⟩ := List.length_eq_two.1
    (show (kv (r + 1)).length = 2 by simpa using congrArg List.length p₀)
  obtain ⟨P₀, P₁, hP⟩ := List.length_eq_two.1
    (show (kv' (r + 1)).length = 2 by simpa using congrArg List.length p₀')
  obtain ⟨B₀, B₁, hB⟩ := List.length_eq_two.1
    (show (kv (r + 2)).length = 2 by simpa using congrArg List.length p₁)
  obtain ⟨S₀, S₁, hS⟩ := List.length_eq_two.1
    (show (kv' (r + 2)).length = 2 by simpa using congrArg List.length p₁')
  have hb := levelList_eq_chain hc (Nat.lt_succ_self _)
    (h.isLevelList_left r (by simp [length_chainState]))
  have hb' := levelList_eq_chain hc' (Nat.lt_succ_self _)
    (h.isLevelList_right r (by simp [length_chainState]))
  rw [hA] at g₀ p₀ p₁
  rw [hP] at g₀' p₀' p₁'
  rw [hB] at g₁ p₁ m₁
  rw [hS] at g₁' p₁' m₁
  rw [hb] at p₀
  rw [hb'] at p₀'
  simp only [List.map_cons, List.map_nil, levelRow, List.cons.injEq, and_true]
    at p₀ p₁ p₀' p₁'
  refine ⟨he, A₀, P₀, B₀, B₁, by rw [hA]; rfl, by rw [hP]; rfl, hB, ?_⟩
  have hbl : IsLevelList G (m + r) [c (m + r)] :=
    hb ▸ h.isLevelList_left r (by simp [length_chainState])
  have hbl' : IsLevelList G' (m + r) [c' (m + r)] :=
    hb' ▸ h.isLevelList_right r (by simp [length_chainState])
  -- the eigenvector equations
  have eA₀ := sum_map_add_sum_map_eq hG hbl (above := [B₀, B₁])
    (by rwa [show m + r + 2 = m + (r + 2) by omega]) (w := A₀) ((g₀.2 A₀).1 (by simp))
  have eA₁ := sum_map_add_sum_map_eq hG hbl (above := [B₀, B₁])
    (by rwa [show m + r + 2 = m + (r + 2) by omega]) (w := A₁) ((g₀.2 A₁).1 (by simp))
  have eP₀ := sum_map_add_sum_map_eq hG' hbl' (above := [S₀, S₁])
    (by rwa [show m + r + 2 = m + (r + 2) by omega]) (w := P₀) ((g₀'.2 P₀).1 (by simp))
  have eB₀ := sum_map_add_sum_map_eq hG g₀ (above := kv (r + 3))
    (by rwa [show m + (r + 1) + 2 = m + (r + 3) by omega]) (w := B₀) ((g₁.2 B₀).1 (by simp))
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, p₀, p₁, p₀', p₁',
    Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, zero_add, add_zero]
    at eA₀ eA₁ eP₀ eB₀
  have hS₁ : G'.wt S₁ = G.wt B₁ := (m₁ (B₁, S₁) (by simp)).wt_eq hacr
  rw [hG.wt_chain_eq_cheb hc _ (Nat.lt_succ_self _)] at eA₀ eA₁
  rw [hG'.wt_chain_eq_cheb hc' _ (Nat.lt_succ_self _), hS₁] at eP₀
  have hA01 : A₀ ≠ A₁ := by simpa using g₀.1
  have hsum := wt_add_wt_eq_cheb hG (n := m + r + 1) (by omega) hc hA01
    (fun w => by rw [show m + r + 1 = m + (r + 1) by omega]; simp [← g₀.2])
    (by rw [Nat.add_sub_cancel]; exact p₀.1) (by rw [Nat.add_sub_cancel]; exact p₀.2)
  refine ⟨eA₀.symm, ?_, ?_⟩
  · linear_combination -eB₀ + hsum
  · linear_combination -eP₀ + eA₁ + d * hsum

/-- The univalent branch of the first graph and a bound on the branch opposite it. -/
theorem wt_shortBranchTail (hG : G.IsGraded d) (hG' : G'.IsGraded d)
    (hacr : ∀ n (hn : Odd n) (v : {v // G.depth v = n}), G'.wt (D.across n hn v).1 = G.wt v.1)
    (hr : 1 ≤ r) (hc : G.IsChainOf (m + r + 1) c)
    (hc' : G'.IsChainOf (m + r + 1) c') {t : List LevelUnits} (ht : t ∈ shortBranchTails)
    (h : IsTruncationFrom D m kv kv' (chainState r ++ t)) :
    Even (r + 1) ∧ ∃ A P, (kv (r + 1))[0]? = some A ∧ (kv' (r + 1))[0]? = some P ∧
      d * G.wt A = cheb d (m + r) ∧
      (d * cheb d (m + r + 1) - cheb d (m + r)) * (d ^ 2 - 2) ≤
        d * (d ^ 2 - 1) * G'.wt P := by
  -- it is enough that the vertices above `B` weigh at most `B / d` together
  suffices key : Even (r + 1) ∧ ∃ A P B, (kv (r + 1))[0]? = some A ∧
      (kv' (r + 1))[0]? = some P ∧ d * G.wt A = cheb d (m + r) ∧
      (d ^ 2 - 1) * G.wt B ≤ d * (cheb d (m + r + 1) - G.wt A) ∧
      d * G'.wt P = d * (cheb d (m + r + 1) - G.wt A) - G.wt B by
    obtain ⟨he, A, P, B, hA, hP, eA, hB, eP⟩ := key
    refine ⟨he, A, P, hA, hP, eA, ?_⟩
    rw [show d * (d ^ 2 - 1) * G'.wt P = (d ^ 2 - 1) * (d * G'.wt P) by ring, eP,
      show d * cheb d (m + r + 1) - cheb d (m + r) = d * (cheb d (m + r + 1) - G.wt A) by
        rw [← eA]; ring]
    linarith
  simp only [shortBranchTails, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  all_goals
    obtain ⟨he, A, P, B, B', hA, hP, hB, eA, eB, eP⟩ := wt_shortBranchHead hG hG' hacr hr hc hc' h
    refine ⟨he, A, P, B, hA, hP, eA, ?_, eP⟩
    obtain ⟨g₂, -, p₂, -⟩ := h.rows_tail (i := 2) (by simp [shortBranchHead])
    simp only [show r + 2 + 1 = r + 3 from rfl, shortBranchHead, List.cons_append, List.nil_append,
      List.getElem_cons_zero, List.getElem_cons_succ, LevelUnits.leftRows, List.flatMap_cons,
      List.flatMap_nil, unitRows, List.append_nil] at g₂ p₂
    rw [hB] at p₂
  iterate 2
    have hz : ∀ y ∈ kv (r + 3), G.adj B y = 0 := fun y hy => by
      have : levelRow G [B, B'] y ∈ (kv (r + 3)).map (levelRow G [B, B']) :=
        List.mem_map_of_mem hy
      rw [p₂] at this
      simp [levelRow] at this
      exact this.1
    have hsum : ((kv (r + 3)).map fun y => (G.adj B y : ℝ) * G.wt y).sum = 0 :=
      List.sum_eq_zero fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        rw [hz y hy, Nat.cast_zero, zero_mul]
    rw [hsum] at eB
    have := hG.wt_pos B
    linear_combination (exp := 1) (d * eB + (hG.wt_pos B).le)
  · obtain ⟨C₀, C₁, C₂, hC⟩ := List.length_eq_three.1
      (show (kv (r + 3)).length = 3 by simpa using congrArg List.length p₂)
    obtain ⟨g₁, -, -, -⟩ := h.rows_tail (i := 1) (by simp [shortBranchHead])
    obtain ⟨g₃, -, p₃, -⟩ := h.rows_tail (i := 3) (by simp [shortBranchHead])
    simp only [show r + 1 + 1 = r + 2 from rfl, show r + 3 + 1 = r + 4
        from rfl, shortBranchHead, List.cons_append, List.nil_append,
      List.getElem_cons_zero, List.getElem_cons_succ, LevelUnits.leftRows, List.map_cons,
      List.map_nil] at g₁ g₃ p₃
    obtain ⟨E₀, E₁, hE⟩ := List.length_eq_two.1
      (show (kv (r + 4)).length = 2 by simpa using congrArg List.length p₃)
    rw [hB] at g₁
    rw [hC] at g₂ p₂ p₃ eB
    rw [hE] at g₃ p₃
    simp only [List.map_cons, List.map_nil, levelRow, List.cons.injEq, and_true] at p₂ p₃
    have eC := sum_map_add_sum_map_eq hG g₁ (above := [E₀, E₁])
      (by rwa [show m + (r + 2) + 2 = m + (r + 4) by omega]) (w := C₂) ((g₂.2 C₂).1 (by simp))
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, p₂, p₃,
      Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, zero_add, add_zero] at eB eC
    exact le_of_eq (by linear_combination d * eB - eC)

end Weights

/-- The square keeps failing when the branch opposite the univalent one gets heavier. -/
theorem shortBranch_square_lt {d : ℝ} (hd : 0 < d) (h5 : 5 < d ^ 2) (h21 : d ^ 2 ≤ 21 / 4) (k : ℕ)
    {b b' : ℝ} (hb : d * b = cheb d (k + 3))
    (hb' : (d * cheb d (k + 4) - cheb d (k + 3)) * (d ^ 2 - 2) ≤ d * (d ^ 2 - 1) * b') :
    2 * (b * b') < b * b' * (cheb d (k + 4) - cheb d (k + 2)) -
      cheb d (k + 3) ^ 2 * (cheb d (k + 4) - b - b') := by
  have hx : 0 < d * (d ^ 2 - 1) := mul_pos hd (by linarith)
  have h := longTail_square_lt hd h5 h21 k hb
    (mul_div_cancel₀ ((d * cheb d (k + 4) - cheb d (k + 3)) * (d ^ 2 - 2)) hx.ne')
  have hle : (d * cheb d (k + 4) - cheb d (k + 3)) * (d ^ 2 - 2) / (d * (d ^ 2 - 1)) ≤ b' := by
    rw [div_le_iff₀ hx]
    linarith
  obtain ⟨r, hr, hr1, -, hv⟩ := exists_chain_ratio hd h5 h21 k
  obtain ⟨hd1, hd2⟩ := modulus_bounds hd h5 h21
  have hu : cheb d (k + 2) = d * cheb d (k + 3) - cheb d (k + 4) := by
    rw [cheb_add_two _ (k + 2)]
    ring
  have hb1 : b ≤ cheb d (k + 3) := by nlinarith
  have hb0 : 0 ≤ b := by nlinarith
  have hgap : 0 ≤ cheb d (k + 4) - cheb d (k + 2) := by
    rw [hu, hr]
    nlinarith
  have hcoef : 0 ≤ b * (cheb d (k + 4) - cheb d (k + 2)) + cheb d (k + 3) ^ 2 - 2 * b := by
    nlinarith [mul_nonneg hb0 hgap]
  nlinarith [mul_le_mul_of_nonneg_left hle hcoef]

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- **Soundness of the test.** -/
theorem false_of_shortBranchDead (hst : L.IsStandard) (h5 : 5 < L.modulus ^ 2)
    (h21 : L.modulus ^ 2 ≤ 21 / 4) {m r : ℕ} {c : ℕ → L.PrincipalVertex}
    {c' : ℕ → L.dual.PrincipalVertex} (hc : L.wgraph.IsChainOf (m + r + 1) c)
    (hc' : L.dual.wgraph.IsChainOf (m + r + 1) c') {lv : ℕ → List L.PrincipalVertex}
    {lv' : ℕ → List L.dual.PrincipalVertex} {s : List LevelUnits}
    (h : IsTruncationFrom (depthMatching L hst) m lv lv' s)
    (hdead : shortBranchDead r s = true) : False := by
  simp only [shortBranchDead, Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true, List.any_eq_true]
    at hdead
  obtain ⟨hr, t, ht, hs⟩ := hdead
  have hG := L.isGraded_wgraph hst
  have hG' : L.dual.wgraph.IsGraded L.modulus :=
    L.dual_modulus ▸ L.dual.isGraded_wgraph (L.dual_isStandard hst)
  have hlt : ∀ {b b' : ℝ}, Even (r + 1) → L.modulus * b = cheb L.modulus (m + r) →
      (L.modulus * cheb L.modulus (m + r + 1) - cheb L.modulus (m + r)) * (L.modulus ^ 2 - 2) ≤
        L.modulus * (L.modulus ^ 2 - 1) * b' →
      2 * (b * b') < b * b' * (cheb L.modulus (m + r + 1) - cheb L.modulus (m + r - 1)) -
        cheb L.modulus (m + r) ^ 2 * (cheb L.modulus (m + r + 1) - b - b') := by
    intro b b' he hb hb'
    obtain ⟨k, hk⟩ : ∃ k, m + r = k + 3 := ⟨m + r - 3, by
      obtain ⟨t, ht⟩ := he
      omega⟩
    rw [hk] at hb hb' ⊢
    exact shortBranch_square_lt L.modulus_pos h5 h21 k hb hb'
  have hlen : 2 ≤ t.length := (by decide : ∀ t ∈ shortBranchTails, 2 ≤ t.length) t ht
  obtain ⟨ht₀, ht₀', ht₁, ht₁'⟩ :
      t[0]'(by omega) = .even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]] ∧
      (t[0]'(by omega)).exchange = .even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]] ∧
      t[1]'(by omega) = .odd [([0, 1], [0, 1]), ([0, 1], [1, 0])] ∧
      (t[1]'(by omega)).exchange = .odd [([0, 1], [0, 1]), ([1, 0], [0, 1])] := by
    simp only [shortBranchTails, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩
  rcases hs with hs | hs
  · obtain ⟨kv, kv', hkv⟩ := h.exists_of_hasTail hs
    obtain ⟨he, A, P, hA, hP, hb, hb'⟩ := wt_shortBranchTail hG hG'
      (fun _ hn => wt_depthMatching_across hst hn) (by omega) hc hc' ht hkv
    refine false_of_square_lt (hG.wt_pos A) (hG'.wt_pos P) ?_ (hlt he hb hb')
    refine sq_le_of_truncation hst (by omega) hc hc' hkv
      (by simp only [List.length_append, length_chainState]; omega) ?_ ?_ 0 0 hA hP ?_
    · rw [levelAt_chainState_append r (i := 0) (by omega), ht₀]
      rfl
    · rw [levelAt_chainState_append r (i := 0) (by omega), ht₀]
      rfl
    · rw [branchTwistedColumns, if_neg (by rw [Nat.even_add_one, Nat.even_iff] at he; omega),
        show r + 2 = r + 1 + 1 from rfl, levelAt_chainState_append r (i := 1) (by omega),
        show r + 1 = r + 0 + 1 from rfl, levelAt_chainState_append r (i := 0) (by omega), ht₀, ht₁]
      rfl
  · obtain ⟨kv, kv', hkv⟩ := h.exists_of_hasTail_exchange hs
    obtain ⟨he, A, P, hA, hP, hb, hb'⟩ := wt_shortBranchTail hG' hG
      (fun n hn v => by
        have := wt_depthMatching_across hst hn (((depthMatching L hst).across n hn).symm v)
        rw [Equiv.apply_symm_apply] at this
        exact this.symm) (by omega) hc' hc ht hkv
    have hk := hkv.exchange
    have hlt' := hlt he hb hb'
    rw [mul_comm (L.dual.wgraph.wt A), sub_right_comm (cheb L.modulus (m + r + 1))] at hlt'
    refine false_of_square_lt (hG.wt_pos P) (hG'.wt_pos A) ?_ hlt'
    refine sq_le_of_truncation hst (by omega) hc hc' hk
      (by simp only [List.length_map, List.length_append, length_chainState]; omega)
      ?_ ?_ 0 0 hP hA ?_
    all_goals simp only [List.map_append, map_exchange_chainState]
    · rw [levelAt_chainState_append r (i := 0) (by simp; omega), List.getElem_map, ht₀']
      rfl
    · rw [levelAt_chainState_append r (i := 0) (by simp; omega), List.getElem_map, ht₀']
      rfl
    · rw [branchTwistedColumns, if_neg (by rw [Nat.even_add_one, Nat.even_iff] at he; omega),
        show r + 2 = r + 1 + 1 from rfl, levelAt_chainState_append r (i := 1) (by simp; omega),
        show r + 1 = r + 0 + 1 from rfl, levelAt_chainState_append r (i := 0) (by simp; omega),
        List.getElem_map, List.getElem_map, ht₀', ht₁']
      rfl

end FarTopology.Subf
