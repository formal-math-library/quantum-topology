import Canon.Lemmas.TopologicalTheories.Subfactor.SearchFiveQuarter.Five
import Canon.Lemmas.TopologicalTheories.Subfactor.SearchFiveQuarter.Three
import Canon.Lemmas.TopologicalTheories.Subfactor.Weeds.BranchPairs
import Canon.Lemmas.TopologicalTheories.Subfactor.Weeds.SquareBounds
import Canon.Lemmas.SmallIndexSubfactors.Completeness.WeedPrefix
import Canon.Lemmas.SmallIndexSubfactors.Duality.Matching
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.LevelEquations
import Mathlib.Tactic.LinearCombination

/-!
# The long tails of the searches from three and five chain edges

In these states both graphs branch in two at an even depth, one branch of the first graph is
univalent and it has, with the branch opposite it, no common neighbour. With `x = d²`, `v` the
weight of the end of the chain and `r v` the next one they weigh `v / d` and
`(d r - 1) (x - 2) v / (d (x - 1))`, and with these the square at the branch point fails.

## Main definitions

* `FarTopology.Subf.longTailDead`: the test.

## Main results

* `FarTopology.Subf.false_of_longTailDead`: soundness of the test.
* `FarTopology.Subf.false_of_mem_fiveQuarterTailsThree`,
  `FarTopology.Subf.false_of_mem_fiveQuarterTailsFive`: no lattice has these truncations.
-/

namespace FarTopology.Subf

open GapArithmetic LambdaLattice Subfactor.Gap SmallIndexSubfactors
  SmallIndexSubfactors.Enumeration SmallIndexSubfactors.Vines

/-- The first four depths of the long tails past the chain. -/
def longTailPrefix : List LevelUnits :=
  [.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
    .odd [([0, 1], [0, 1]), ([0, 1], [1, 0])],
    .even [Sum.inl [0, 1], Sum.inl [0, 1], Sum.inl [1, 0]] [Sum.inl [0, 1], Sum.inl [1, 1]],
    .odd [([0, 1, 0], [1, 0]), ([0, 1, 0], [1, 0])]]

/-- The test on a state with `r` chain edges. -/
def longTailDead (r : ℕ) (s : List LevelUnits) : Bool :=
  Nat.ble 2 r &&
    (hasTail r longTailPrefix s || hasTail r (longTailPrefix.map LevelUnits.exchange) s)

/-- The univalent branch of the first graph and the branch opposite it in a truncation with the
depths of the long tails. -/
theorem wt_longTailPrefix {V V' : Type*} {G : WGraph V} {G' : WGraph V'} {d : ℝ}
    (hG : G.IsGraded d) (hG' : G'.IsGraded d) {D : DepthMatching G G'}
    (hacr : ∀ n (hn : Odd n) (v : {v // G.depth v = n}), G'.wt (D.across n hn v).1 = G.wt v.1)
    {m r : ℕ} (hr : 1 ≤ r) {c : ℕ → V} {c' : ℕ → V'}
    (hc : G.IsChainOf (m + r + 1) c) (hc' : G'.IsChainOf (m + r + 1) c') {kv : ℕ → List V}
    {kv' : ℕ → List V'}
    (h : IsTruncationFrom D m kv kv' (chainState r ++ longTailPrefix)) :
    Even (r + 1) ∧ ∃ A P, (kv (r + 1))[0]? = some A ∧ (kv' (r + 1))[0]? = some P ∧
      d * G.wt A = cheb d (m + r) ∧
      d * (d ^ 2 - 1) * G'.wt P =
        (d * cheb d (m + r + 1) - cheb d (m + r)) * (d ^ 2 - 2) := by
  have heven : Even (m + (r + 1)) := by
    have := h.describes r (by simp [length_chainState, longTailPrefix])
    rw [List.getElem_append_right (by simp [length_chainState])] at this
    simp only [length_chainState, Nat.sub_self, longTailPrefix, List.getElem_cons_zero] at this
    exact this.1
  have he : Even (r + 1) := h.even_add_iff.1 heven
  obtain ⟨g₀, g₀', p₀, p₀'⟩ := h.rows_tail (i := 0) (by simp [longTailPrefix])
  obtain ⟨g₁, g₁', p₁, p₁'⟩ := h.rows_tail (i := 1) (by simp [longTailPrefix])
  obtain ⟨g₂, g₂', p₂, -⟩ := h.rows_tail (i := 2) (by simp [longTailPrefix])
  obtain ⟨g₃, -, p₃, -⟩ := h.rows_tail (i := 3) (by simp [longTailPrefix])
  have m₁ := h.matched_tail (i := 1) (by simp [longTailPrefix]) he.add_one
  simp only [Nat.add_zero, show r + 1 + 1 = r + 2 from rfl, show r + 2 + 1 = r + 3 from rfl,
    show r + 3 + 1 = r + 4 from rfl, longTailPrefix, List.getElem_cons_zero,
    List.getElem_cons_succ, LevelUnits.leftRows, LevelUnits.rightRows, List.flatMap_cons,
    List.flatMap_nil, List.map_cons, List.map_nil, unitRows, List.cons_append, List.nil_append,
    List.append_nil]
    at g₀ g₀' g₁ g₁' g₂ g₂' g₃ p₀ p₀' p₁ p₁' p₂ p₃ m₁
  obtain ⟨A₀, A₁, hA⟩ := List.length_eq_two.1
    (show (kv (r + 1)).length = 2 by simpa using congrArg List.length p₀)
  obtain ⟨P₀, P₁, hP⟩ := List.length_eq_two.1
    (show (kv' (r + 1)).length = 2 by simpa using congrArg List.length p₀')
  obtain ⟨B₀, B₁, hB⟩ := List.length_eq_two.1
    (show (kv (r + 2)).length = 2 by simpa using congrArg List.length p₁)
  obtain ⟨S₀, S₁, hS⟩ := List.length_eq_two.1
    (show (kv' (r + 2)).length = 2 by simpa using congrArg List.length p₁')
  obtain ⟨C₀, C₁, C₂, hC⟩ := List.length_eq_three.1
    (show (kv (r + 3)).length = 3 by simpa using congrArg List.length p₂)
  obtain ⟨E₀, E₁, hE⟩ := List.length_eq_two.1
    (show (kv (r + 4)).length = 2 by simpa using congrArg List.length p₃)
  have hb := levelList_eq_chain hc (Nat.lt_succ_self _)
    (h.isLevelList_left r (by simp [length_chainState]))
  have hb' := levelList_eq_chain hc' (Nat.lt_succ_self _)
    (h.isLevelList_right r (by simp [length_chainState]))
  rw [hA] at g₀ p₀ p₁
  rw [hP] at g₀' p₀' p₁'
  rw [hB] at g₁ p₁ p₂ m₁
  rw [hS] at g₁' p₁' m₁
  rw [hC] at g₂ p₂ p₃
  rw [hE] at g₃ p₃
  rw [hb] at p₀
  rw [hb'] at p₀'
  simp only [List.map_cons, List.map_nil, levelRow, List.cons.injEq, and_true]
    at p₀ p₁ p₂ p₃ p₀' p₁'
  refine ⟨he, A₀, P₀, by rw [hA]; rfl, by rw [hP]; rfl, ?_⟩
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
  have eB₀ := sum_map_add_sum_map_eq hG g₀ (above := [C₀, C₁, C₂])
    (by rwa [show m + (r + 1) + 2 = m + (r + 3) by omega]) (w := B₀) ((g₁.2 B₀).1 (by simp))
  have eC₂ := sum_map_add_sum_map_eq hG g₁ (above := [E₀, E₁])
    (by rwa [show m + (r + 2) + 2 = m + (r + 4) by omega]) (w := C₂) ((g₂.2 C₂).1 (by simp))
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, p₀, p₁, p₂, p₃, p₀', p₁',
    Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, zero_add, add_zero]
    at eA₀ eA₁ eP₀ eB₀ eC₂
  have hS₁ : G'.wt S₁ = G.wt B₁ := (m₁ (B₁, S₁) (by simp)).wt_eq hacr
  rw [hG.wt_chain_eq_cheb hc _ (Nat.lt_succ_self _)] at eA₀ eA₁
  rw [hG'.wt_chain_eq_cheb hc' _ (Nat.lt_succ_self _), hS₁] at eP₀
  have hA01 : A₀ ≠ A₁ := by simpa using g₀.1
  have hsum := wt_add_wt_eq_cheb hG (n := m + r + 1) (by omega) hc hA01
    (fun w => by rw [show m + r + 1 = m + (r + 1) by omega]; simp [← g₀.2])
    (by rw [Nat.add_sub_cancel]; exact p₀.1) (by rw [Nat.add_sub_cancel]; exact p₀.2)
  refine ⟨eA₀.symm, ?_⟩
  linear_combination -(d ^ 2 - 1) * eP₀ + (d ^ 2 - 1) * eA₁ + d * eB₀ + eC₂ +
    (d ^ 2 - 2) * d * hsum + (d ^ 2 - 2) * eA₀

/-- At a branch point past at least three chain edges the weights of the two branches break the
square. -/
theorem longTail_square_lt {d : ℝ} (hd : 0 < d) (h5 : 5 < d ^ 2) (h21 : d ^ 2 ≤ 21 / 4) (k : ℕ)
    {b b' : ℝ} (hb : d * b = cheb d (k + 3))
    (hb' : d * (d ^ 2 - 1) * b' = (d * cheb d (k + 4) - cheb d (k + 3)) * (d ^ 2 - 2)) :
    2 * (b * b') < b * b' * (cheb d (k + 4) - cheb d (k + 2)) -
      cheb d (k + 3) ^ 2 * (cheb d (k + 4) - b - b') := by
  obtain ⟨hd1, hd2⟩ := modulus_bounds hd h5 h21
  obtain ⟨r, hr, hr1, hr2, hv⟩ := exists_chain_ratio hd h5 h21 k
  have hu : cheb d (k + 2) = d * cheb d (k + 3) - cheb d (k + 4) := by
    rw [cheb_add_two _ (k + 2)]
    ring
  -- the reduced inequality
  have hP : 0 < cheb d (k + 3) * (2 * r * ((d * r - 1) * (d ^ 2 - 2)) + d * (d ^ 2 - 1) -
      r * d ^ 2 * (d ^ 2 - 1)) - 2 * ((d * r - 1) * (d ^ 2 - 2)) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have e3 : cheb d 3 = d * (d ^ 2 - 2) := by rw [cheb_add_two, cheb_two, cheb_one]; ring
      have e4 : cheb d 4 = d ^ 4 - 3 * d ^ 2 + 1 := by rw [cheb_add_two, e3, cheb_two]; ring
      rw [e3, e4] at hr
      rw [e3]
      have e : d * (d ^ 2 - 2) * (2 * r * ((d * r - 1) * (d ^ 2 - 2)) + d * (d ^ 2 - 1) -
          r * d ^ 2 * (d ^ 2 - 1)) - 2 * ((d * r - 1) * (d ^ 2 - 2)) =
          d ^ 2 * (d ^ 2 - 1) * ((d ^ 2 - 3) * (d ^ 2 - 5)) := by
        linear_combination -(2 * (r * (d * (d ^ 2 - 2)) + (d ^ 4 - 3 * d ^ 2 + 1)) -
          2 * (d ^ 2 - 2) - d ^ 2 * (d ^ 2 - 1) - 2) * hr
      rw [e]
      exact mul_pos (mul_pos (pow_pos hd 2) (by linarith))
        (mul_pos (by linarith) (by linarith))
    · have h11 : 11 ≤ cheb d (k + 3) := by
        have h4 : 11 ≤ cheb d 4 := by
          rw [cheb_add_two, cheb_add_two d 1, cheb_two, cheb_one]
          nlinarith
        exact h4.trans ((monotone_nat_of_le_succ fun n =>
          (cheb_pos_and_le_succ (show (2 : ℝ) ≤ d by linarith) n).2) (show 4 ≤ k + 3 by omega))
      have hK : 2 * ((d * r - 1) * (d ^ 2 - 2)) <
          11 * (2 * r * ((d * r - 1) * (d ^ 2 - 2)) + d * (d ^ 2 - 1) -
            r * d ^ 2 * (d ^ 2 - 1)) := by
        have h0 : 0 < 11 * (16 / 5 * ((d * (8 / 5) - 1) * (d ^ 2 - 2)) + d * (d ^ 2 - 1) -
            8 / 5 * d ^ 2 * (d ^ 2 - 1)) - 2 * ((d * (8 / 5) - 1) * (d ^ 2 - 2)) := by
          nlinarith [mul_nonneg (sub_nonneg.2 hd1) (sub_nonneg.2 hd2)]
        have h1 : 0 ≤ 11 * (2 * (16 / 5 * d - 1) * (d ^ 2 - 2) - d ^ 2 * (d ^ 2 - 1)) -
            2 * d * (d ^ 2 - 2) := by
          nlinarith [mul_nonneg (sub_nonneg.2 hd1) (sub_nonneg.2 hd2)]
        have h2 := mul_nonneg (mul_nonneg hd.le (show (0 : ℝ) ≤ d ^ 2 - 2 by linarith))
          (sq_nonneg (r - 8 / 5))
        nlinarith [mul_nonneg h1 (sub_nonneg.2 hr1)]
      have hq : (0 : ℝ) ≤ 2 * ((d * r - 1) * (d ^ 2 - 2)) :=
        mul_nonneg zero_le_two (mul_nonneg (by nlinarith) (by linarith))
      nlinarith [mul_le_mul_of_nonneg_right h11 (show (0 : ℝ) ≤ 2 * r * ((d * r - 1) * (d ^ 2 - 2))
        + d * (d ^ 2 - 1) - r * d ^ 2 * (d ^ 2 - 1) by linarith)]
  rw [hr] at hb'
  rw [hu, hr]
  generalize cheb d (k + 3) = v at *
  have hx : 0 < d ^ 2 * (d ^ 2 - 1) := mul_pos (pow_pos hd 2) (by linarith)
  have e : d ^ 2 * (d ^ 2 - 1) * (b * b' * (r * v - (d * v - r * v)) -
      v ^ 2 * (r * v - b - b') - 2 * (b * b')) = v ^ 2 * (v * (2 * r * ((d * r - 1) * (d ^ 2 - 2)) +
        d * (d ^ 2 - 1) - r * d ^ 2 * (d ^ 2 - 1)) - 2 * ((d * r - 1) * (d ^ 2 - 2))) := by
    linear_combination
      (d * (d ^ 2 - 1) * b' * (r * v - (d * v - r * v) - 2) + v ^ 2 * d * (d ^ 2 - 1)) * hb +
      (v * (r * v - (d * v - r * v) - 2) + v ^ 2 * d) * hb'
  have := e.trans_gt (mul_pos (pow_pos (show (0 : ℝ) < v by linarith) 2) hP)
  exact sub_pos.1 (pos_of_mul_pos_right this hx.le)

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- **Soundness of the test.** -/
theorem false_of_longTailDead (hst : L.IsStandard) (h5 : 5 < L.modulus ^ 2)
    (h21 : L.modulus ^ 2 ≤ 21 / 4) {m r : ℕ} {c : ℕ → L.PrincipalVertex}
    {c' : ℕ → L.dual.PrincipalVertex} (hc : L.wgraph.IsChainOf (m + r + 1) c)
    (hc' : L.dual.wgraph.IsChainOf (m + r + 1) c') {lv : ℕ → List L.PrincipalVertex}
    {lv' : ℕ → List L.dual.PrincipalVertex} {s : List LevelUnits}
    (h : IsTruncationFrom (depthMatching L hst) m lv lv' s)
    (hdead : longTailDead r s = true) : False := by
  simp only [longTailDead, Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true] at hdead
  obtain ⟨hr, hs⟩ := hdead
  have hG := L.isGraded_wgraph hst
  have hG' : L.dual.wgraph.IsGraded L.modulus :=
    L.dual_modulus ▸ L.dual.isGraded_wgraph (L.dual_isStandard hst)
  have hlt : ∀ {b b' : ℝ}, Even (r + 1) → L.modulus * b = cheb L.modulus (m + r) →
      L.modulus * (L.modulus ^ 2 - 1) * b' =
        (L.modulus * cheb L.modulus (m + r + 1) - cheb L.modulus (m + r)) *
          (L.modulus ^ 2 - 2) →
      2 * (b * b') < b * b' * (cheb L.modulus (m + r + 1) - cheb L.modulus (m + r - 1)) -
        cheb L.modulus (m + r) ^ 2 * (cheb L.modulus (m + r + 1) - b - b') := by
    intro b b' he hb hb'
    obtain ⟨k, hk⟩ : ∃ k, m + r = k + 3 := ⟨m + r - 3, by
      obtain ⟨t, ht⟩ := he
      omega⟩
    rw [hk] at hb hb' ⊢
    exact longTail_square_lt L.modulus_pos h5 h21 k hb hb'
  rcases hs with hs | hs
  · obtain ⟨kv, kv', hkv⟩ := h.exists_of_hasTail hs
    obtain ⟨he, A, P, hA, hP, hb, hb'⟩ := wt_longTailPrefix hG hG'
      (fun _ hn => wt_depthMatching_across hst hn) (by omega) hc hc' hkv
    refine false_of_square_lt (hG.wt_pos A) (hG'.wt_pos P) ?_ (hlt he hb hb')
    refine sq_le_of_truncation hst (by omega) hc hc' hkv
      (by simp [length_chainState, longTailPrefix]) ?_ ?_ 0 0 hA hP ?_
    · exact congrArg LevelUnits.leftRows
        (levelAt_chainState_append r (i := 0) (by simp [longTailPrefix]))
    · exact congrArg LevelUnits.rightRows
        (levelAt_chainState_append r (i := 0) (by simp [longTailPrefix]))
    · rw [branchTwistedColumns, if_neg (by rw [Nat.even_add_one, Nat.even_iff] at he; omega),
        show r + 2 = r + 1 + 1 from rfl, levelAt_chainState_append r (i := 1)
          (by simp [longTailPrefix]),
        show r + 1 = r + 0 + 1 from rfl,
        levelAt_chainState_append r (i := 0) (by simp [longTailPrefix])]
      rfl
  · obtain ⟨kv, kv', hkv⟩ := h.exists_of_hasTail_exchange hs
    obtain ⟨he, A, P, hA, hP, hb, hb'⟩ := wt_longTailPrefix hG' hG
      (fun n hn v => by
        have := wt_depthMatching_across hst hn (((depthMatching L hst).across n hn).symm v)
        rw [Equiv.apply_symm_apply] at this
        exact this.symm) (by omega) hc' hc hkv
    have hk := hkv.exchange
    have hlt' := hlt he hb hb'
    rw [mul_comm (L.dual.wgraph.wt A), sub_right_comm (cheb L.modulus (m + r + 1))] at hlt'
    refine false_of_square_lt (hG.wt_pos P) (hG'.wt_pos A) ?_ hlt'
    refine sq_le_of_truncation hst (by omega) hc hc' hk
      (by simp [length_chainState, longTailPrefix]) ?_ ?_ 0 0 hP hA ?_
    all_goals simp only [List.map_append, map_exchange_chainState]
    · exact congrArg LevelUnits.leftRows
        (levelAt_chainState_append r (i := 0) (by simp [longTailPrefix]))
    · exact congrArg LevelUnits.rightRows
        (levelAt_chainState_append r (i := 0) (by simp [longTailPrefix]))
    · rw [branchTwistedColumns, if_neg (by rw [Nat.even_add_one, Nat.even_iff] at he; omega),
        show r + 2 = r + 1 + 1 from rfl, levelAt_chainState_append r (i := 1)
          (by simp [longTailPrefix]),
        show r + 1 = r + 0 + 1 from rfl,
        levelAt_chainState_append r (i := 0) (by simp [longTailPrefix])]
      rfl

/-- **The long tails from three chain edges are impossible.** -/
theorem false_of_mem_fiveQuarterTailsThree (hst : L.IsStandard) (h5 : 5 < L.modulus ^ 2)
    (h21 : L.modulus ^ 2 ≤ 21 / 4) {m : ℕ} {c : ℕ → L.PrincipalVertex}
    {c' : ℕ → L.dual.PrincipalVertex} (hc : L.wgraph.IsChainOf (m + 3 + 1) c)
    (hc' : L.dual.wgraph.IsChainOf (m + 3 + 1) c') {lv : ℕ → List L.PrincipalVertex}
    {lv' : ℕ → List L.dual.PrincipalVertex} {t : List LevelUnits}
    (ht : t ∈ fiveQuarterTailsThree)
    (h : IsTruncationFrom (depthMatching L hst) m lv lv' (chainState 3 ++ t)) : False :=
  false_of_longTailDead hst h5 h21 hc hc' h
    ((by decide +kernel : ∀ t ∈ fiveQuarterTailsThree, longTailDead 3 (chainState 3 ++ t) = true)
      t ht)

/-- **The long tails from five chain edges are impossible.** -/
theorem false_of_mem_fiveQuarterTailsFive (hst : L.IsStandard) (h5 : 5 < L.modulus ^ 2)
    (h21 : L.modulus ^ 2 ≤ 21 / 4) {m : ℕ} {c : ℕ → L.PrincipalVertex}
    {c' : ℕ → L.dual.PrincipalVertex} (hc : L.wgraph.IsChainOf (m + 5 + 1) c)
    (hc' : L.dual.wgraph.IsChainOf (m + 5 + 1) c') {lv : ℕ → List L.PrincipalVertex}
    {lv' : ℕ → List L.dual.PrincipalVertex} {t : List LevelUnits}
    (ht : t ∈ fiveQuarterTailsFive)
    (h : IsTruncationFrom (depthMatching L hst) m lv lv' (chainState 5 ++ t)) : False :=
  false_of_longTailDead hst h5 h21 hc hc' h
    ((by decide +kernel : ∀ t ∈ fiveQuarterTailsFive, longTailDead 5 (chainState 5 ++ t) = true)
      t ht)

end FarTopology.Subf
