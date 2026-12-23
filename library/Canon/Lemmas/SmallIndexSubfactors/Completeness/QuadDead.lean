import Canon.Lemmas.SmallIndexSubfactors.Obstructions.QuadrupleSquare
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.Truncation
import Canon.Lemmas.SmallIndexSubfactors.Vines.Leaf

/-!
# States with a quadruple point next to two univalent branches on both sides

The test `SmallIndexSubfactors.quadDead` accepts a state whose first branch level has, in both
graphs, three vertices with one edge each to the end of the chain, two of them univalent. The
third branch then weighs as much as the vertex two depths below it, so at modulus `√5` the chain
weights `s` would have `3 * s (n - 1) = 2 * √5 * s (n - 2)`, which holds for no `n ≥ 2`.

## Main results

* `SmallIndexSubfactors.false_of_quadDead`: soundness of the test.
-/

open Subfactor.Gap GapArithmetic SmallIndexSubfactors.Enumeration SmallIndexSubfactors.Vines

namespace SmallIndexSubfactors

/-- The test on one graph: three single edges at the branch level and two of its vertices without
an edge above. -/
def isTwoLeafBranch (branch above : List (List ℕ)) : Bool :=
  branch == [[1], [1], [1]] &&
    Nat.ble 2 ((List.range 3).filter fun i => above.all fun ρ => ρ.getD i 0 == 0).length

/-- The test on a state with `r` chain edges. -/
def quadDead (r : ℕ) (s : List LevelUnits) : Bool :=
  Nat.ble 1 r && Nat.ble (r + 2) s.length &&
    isTwoLeafBranch (s.getD r (.even [] [])).leftRows (s.getD (r + 1) (.even [] [])).leftRows &&
    isTwoLeafBranch (s.getD r (.even [] [])).rightRows (s.getD (r + 1) (.even [] [])).rightRows

/-- What the test on one graph gives. -/
theorem exists_leaves_of_isTwoLeafBranch {V : Type*} {G : WGraph V} {d : ℝ} (hG : G.IsGraded d)
    {n : ℕ} {c : ℕ → V} (hc : G.IsChainOf (n + 1) c) {lA lB : List V}
    (hA : IsLevelList G (n + 1) lA) (hB : IsLevelList G (n + 1 + 1) lB)
    (h : isTwoLeafBranch (lA.map (levelRow G [c n])) (lB.map (levelRow G lA)) = true) :
    ∃ P B C, P ≠ B ∧ P ≠ C ∧ B ≠ C ∧
      (∀ w, G.depth w = n + 1 ↔ w = P ∨ w = B ∨ w = C) ∧
      (∀ w, G.depth w = n + 1 → G.adj (c (n + 1 - 1)) w = 1) ∧
      d * G.wt B = G.wt (c (n + 1 - 1)) ∧ d * G.wt C = G.wt (c (n + 1 - 1)) := by
  simp only [isTwoLeafBranch, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at h
  obtain ⟨hrows, hcount⟩ := h
  obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.1 (by simpa using congrArg List.length hrows)
  simp only [List.map_cons, List.map_nil, List.cons.injEq, levelRow, and_true] at hrows
  have hnd : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
    have := hA.1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_self, and_true] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hlev : ∀ w, G.depth w = n + 1 ↔ w = x ∨ w = y ∨ w = z := fun w => by simp [← hA.2]
  have hdown : ∀ w, G.depth w = n + 1 → G.adj (c (n + 1 - 1)) w = 1 := fun w hw => by
    rcases (hlev w).1 hw with rfl | rfl | rfl
    exacts [hrows.1, hrows.2.1, hrows.2.2]
  have hleaf : ∀ i (hi : i < 3),
      ((lB.map (levelRow G [x, y, z])).all fun ρ => ρ.getD i 0 == 0) = true →
        d * G.wt ([x, y, z][i]) = G.wt (c (n + 1 - 1)) := fun i hi hall => by
    have hdep : G.depth ([x, y, z][i]) = n + 1 := (hA.2 _).1 (List.getElem_mem _)
    refine modulus_mul_wt_of_isLeaf hG hc (by omega) hdep (hdown _ hdep) fun w hw => ?_
    have := beq_iff_eq.1 (List.all_eq_true.1 hall _
      (List.mem_map.2 ⟨w, (hB.2 w).2 hw, rfl⟩))
    rwa [levelRow, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map] at this
  simp only [show List.range 3 = [0, 1, 2] from rfl, List.filter_cons, List.filter_nil] at hcount
  by_cases h0 : ((lB.map (levelRow G [x, y, z])).all fun ρ => ρ.getD 0 0 == 0) = true
  · by_cases h1 : ((lB.map (levelRow G [x, y, z])).all fun ρ => ρ.getD 1 0 == 0) = true
    · exact ⟨z, x, y, hnd.2.1.symm, hnd.2.2.symm, hnd.1, fun w => by rw [hlev]; tauto, hdown,
        hleaf 0 (by omega) h0, hleaf 1 (by omega) h1⟩
    · refine ⟨y, x, z, hnd.1.symm, hnd.2.2, hnd.2.1, fun w => by rw [hlev]; tauto, hdown,
        hleaf 0 (by omega) h0, hleaf 2 (by omega) ?_⟩
      by_contra h2
      simp only [h0, h1, h2, Bool.false_eq_true, ↓reduceIte, List.length_cons,
        List.length_nil] at hcount
      omega
  · refine ⟨x, y, z, hnd.1, hnd.2.1, hnd.2.2, hlev, hdown, hleaf 1 (by omega) ?_,
      hleaf 2 (by omega) ?_⟩
    all_goals
      by_contra h'
      simp only [h0, h', Bool.false_eq_true, ↓reduceIte] at hcount
      split_ifs at hcount <;> simp only [List.length_cons, List.length_nil] at hcount <;> omega

/-- At modulus `√5` three times a chain weight exceeds `2 * √5` times the one before it. -/
theorem two_mul_sqrt_mul_cheb_lt (k : ℕ) :
    2 * √5 * cheb (√5) k < 3 * cheb (√5) (k + 1) := by
  have h5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hs : 0 < √5 := by positivity
  have := (Vines.pos_of_recursion (fun j => 3 * cheb (√5) (j + 1) - 2 * √5 * cheb (√5) j)
    (fun j => by
      rw [show j + 2 + 1 = j + 1 + 2 by rfl, cheb_add_two (√5) (j + 1), cheb_add_two (√5) j]
      ring)
    (by simp only [Nat.zero_add, cheb_one, cheb_zero]; linarith)
    (by simp only [Nat.zero_add, show (1 : ℕ) + 1 = 2 from rfl, cheb_two, cheb_one, cheb_zero]
        nlinarith) k).1
  linarith

/-- **Soundness of the test.** -/
theorem false_of_quadDead {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
    (L : LambdaLattice 𝔄) (hst : L.IsStandard) (hd : L.modulus = √5)
    {D : DepthMatching L.wgraph L.dual.wgraph} {m r : ℕ} {c : ℕ → L.PrincipalVertex}
    {c' : ℕ → L.dual.PrincipalVertex} (hc : L.wgraph.IsChainOf (m + r + 1) c)
    (hc' : L.dual.wgraph.IsChainOf (m + r + 1) c') {lv : ℕ → List L.PrincipalVertex}
    {lv' : ℕ → List L.dual.PrincipalVertex} {s : List LevelUnits}
    (h : IsTruncationFrom D m lv lv' s) (hdead : quadDead r s = true) : False := by
  classical
  simp only [quadDead, Bool.and_eq_true, Nat.ble_eq] at hdead
  obtain ⟨⟨⟨hr, hlen⟩, hl⟩, hrt⟩ := hdead
  obtain ⟨h0, h0'⟩ := (h.describes r (by omega)).rows_eq
  obtain ⟨h1, h1'⟩ := (h.describes (r + 1) (by omega)).rows_eq
  rw [List.getD_eq_getElem _ _ (show r < s.length by omega),
    List.getD_eq_getElem _ _ (show r + 1 < s.length by omega)] at hl hrt
  rw [h0, h1, levelList_eq_chain hc (Nat.lt_succ_self _) (h.isLevelList_left r (by omega))] at hl
  rw [h0', h1', levelList_eq_chain hc' (Nat.lt_succ_self _)
    (h.isLevelList_right r (by omega))] at hrt
  have g := L.isGraded_wgraph hst
  have g' : L.dual.wgraph.IsGraded L.modulus := by
    have := L.dual.isGraded_wgraph (L.dual_isStandard hst)
    rwa [L.dual_modulus] at this
  have hA : IsLevelList L.wgraph (m + r + 1) (lv (r + 1)) := by
    rw [Nat.add_assoc]; exact h.isLevelList_left (r + 1) (by omega)
  have hB : IsLevelList L.wgraph (m + r + 1 + 1) (lv (r + 1 + 1)) := by
    rw [show m + r + 1 + 1 = m + (r + 1 + 1) by omega]
    exact h.isLevelList_left (r + 1 + 1) (by omega)
  have hA' : IsLevelList L.dual.wgraph (m + r + 1) (lv' (r + 1)) := by
    rw [Nat.add_assoc]; exact h.isLevelList_right (r + 1) (by omega)
  have hB' : IsLevelList L.dual.wgraph (m + r + 1 + 1) (lv' (r + 1 + 1)) := by
    rw [show m + r + 1 + 1 = m + (r + 1 + 1) by omega]
    exact h.isLevelList_right (r + 1 + 1) (by omega)
  obtain ⟨P, B, C, n₁, n₂, n₃, hlev, hdown, hwB, hwC⟩ :=
    exists_leaves_of_isTwoLeafBranch g hc hA hB hl
  obtain ⟨P', B', C', n₁', n₂', n₃', hlev', hdown', hwB', hwC'⟩ :=
    exists_leaves_of_isTwoLeafBranch g' hc' hA' hB' hrt
  have hP := wt_eq_of_quadruple_two_univalent L hst (n := m + r + 1) (by omega) hc hc' n₁ n₂ n₃
    n₁' n₂' n₃' hlev hlev' hdown hdown' hwB hwC hwB' hwC'
  obtain ⟨k, hk⟩ : ∃ k, m + r = k + 1 := ⟨m + r - 1, by omega⟩
  rw [hk] at hc hlev hdown hwB hwC hP
  rw [show k + 1 + 1 - 2 = k from rfl] at hP
  rw [show k + 1 + 1 - 1 = k + 1 from rfl] at hwB hwC hdown
  have htop := g.up_chain_top hc
  have hlevel : L.wgraph.level (k + 1 + 1) = {P, B, C} := by
    ext w
    simp [g.mem_level, hlev]
  rw [WGraph.up, (hc.1 (k + 1) (by omega)).1, hlevel, Finset.sum_insert (by simp [n₁, n₂]),
    Finset.sum_insert (by simp [n₃]), Finset.sum_singleton, hdown P ((hlev P).2 (.inl rfl)),
    hdown B ((hlev B).2 (.inr (.inl rfl))), hdown C ((hlev C).2 (.inr (.inr rfl))), hP,
    g.wt_chain_eq_cheb hc (k + 1) (by omega), g.wt_chain_eq_cheb hc k (by omega)] at htop
  rw [g.wt_chain_eq_cheb hc (k + 1) (by omega)] at hwB hwC
  simp only [Nat.cast_one, one_mul, hd] at htop hwB hwC
  have h5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hlt := two_mul_sqrt_mul_cheb_lt k
  have heq : 3 * cheb (√5) (k + 1) = 2 * √5 * cheb (√5) k := by
    linear_combination -√5 * htop - cheb (√5) (k + 1) * h5 + hwB + hwC
  linarith

end SmallIndexSubfactors
