import Canon.Lemmas.SmallIndexSubfactors.Completeness.QuadDead

/-!
# The quadruple point with two univalent branches at squared modulus at least five

A state accepted by `SmallIndexSubfactors.quadDead` gives a third branch that weighs as much as
the vertex two depths below it, so the chain weights `s` of modulus `d` would have
`(d ^ 2 - 2) * s (n - 1) = 2 * d * s (n - 2)`; this holds for no `n ≥ 2` when `d ^ 2 ≥ 5`.

## Main results

* `FarTopology.Subf.false_of_quadDead_of_five_le`: soundness of the test.
-/

open Subfactor.Gap GapArithmetic SmallIndexSubfactors SmallIndexSubfactors.Enumeration
  SmallIndexSubfactors.Vines

namespace FarTopology.Subf

/-- At a squared modulus at least `5` three times a chain weight exceeds `2 * d` times the one
before it. -/
theorem two_mul_mul_cheb_lt {d : ℝ} (hd0 : 0 < d) (hd : 5 ≤ d ^ 2) (k : ℕ) :
    2 * d * cheb d k < 3 * cheb d (k + 1) := by
  have h2 : (41 / 20 : ℝ) ≤ d := by nlinarith
  have key : ∀ j, 0 < 3 * cheb d (j + 1) - 2 * d * cheb d j ∧
      4 / 5 * (3 * cheb d (j + 1) - 2 * d * cheb d j) ≤
        3 * cheb d (j + 2) - 2 * d * cheb d (j + 1) := by
    intro j
    induction j with
    | zero =>
      simp only [Nat.zero_add, show (1 : ℕ) + 1 = 2 from rfl, cheb_two, cheb_one, cheb_zero]
      constructor <;> nlinarith
    | succ j ih =>
      refine ⟨lt_of_lt_of_le (by linarith [ih.1]) ih.2, ?_⟩
      rw [cheb_add_two d (j + 1), cheb_add_two d j] at *
      nlinarith [ih.1, ih.2]
  linarith [(key k).1]

/-- **Soundness of the test** at a squared modulus at least `5`. -/
theorem false_of_quadDead_of_five_le {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄]
    (L : LambdaLattice 𝔄) (hst : L.IsStandard) (hd : 5 ≤ L.modulus ^ 2)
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
  simp only [Nat.cast_one, one_mul] at htop hwB hwC
  have hlt := two_mul_mul_cheb_lt L.modulus_pos hd k
  have heq : (L.modulus ^ 2 - 2) * cheb L.modulus (k + 1) =
      2 * L.modulus * cheb L.modulus k := by
    linear_combination -L.modulus * htop + hwB + hwC
  have hpos := (g.wt_pos (c (k + 1))).trans_eq (g.wt_chain_eq_cheb hc (k + 1) (by omega))
  have := mul_le_mul_of_nonneg_right (show (3 : ℝ) ≤ L.modulus ^ 2 - 2 by linarith) hpos.le
  linarith

end FarTopology.Subf
