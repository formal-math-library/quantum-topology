import Canon.Lemmas.TopologicalTheories.Subfactor.DepthTwo.Pullback
import Canon.Lemmas.TopologicalTheories.Subfactor.DepthTwo.SharedChild
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.DepthTwo.BelowFive

/-!
# Two heavy branches at depth two on both sides

Let the squared modulus of a standard λ-lattice lie in `(5, 21 / 4]` and let depth `2` of both
principal graphs consist of two branches of weight at least the golden ratio. If the heavier branch
misses the child of the lighter one, then equal weights contradict the triple point obstruction,
and otherwise a branch of the dual has no common vertex with the lighter branch, so the weight
equation of the pull-down holds and admits no Jones weights. So both graphs are the ones of the
even part of `su(2)` at level five.

## Main results

* `FarTopology.Subfactor.exists_dual_branch_without_common_vertex`: that branch of the dual.
* `FarTopology.Subfactor.false_of_weight_relation`: the weight equation has no Jones weights.
* `FarTopology.Subfactor.hasSuTwoFiveGraph_of_hasHeavyPair`: the graphs.
-/

open Module LambdaLattice SmallIndexSubfactors

namespace FarTopology.Subfactor

open _root_.Subfactor.Gap

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄} {c : ℕ → L.PrincipalVertex}

/-- The branches of depth `2` of a heavy pair, the lighter first. -/
theorem exists_branches_of_hasHeavyPair (hst : L.IsStandard) (h01 : L.alg 0 1 = ⊥)
    (h5 : 5 < L.modulus ^ 2) (h21 : L.modulus ^ 2 ≤ 21 / 4) (hc : L.wgraph.IsChainOf 2 c)
    (hp : HasHeavyPair L) :
    ∃ P Q : L.PrincipalVertex, P ≠ Q ∧ (∀ w : L.PrincipalVertex, w.1 = 2 ↔ w = P ∨ w = Q) ∧
      (1 + √5) / 2 ≤ L.wgraph.wt P ∧ (1 + √5) / 2 ≤ L.wgraph.wt Q ∧
      L.wgraph.wt P ≤ L.wgraph.wt Q ∧
      L.wgraph.wt P + L.wgraph.wt Q = L.modulus ^ 2 - 1 := by
  classical
  have h := L.isGraded_wgraph hst
  obtain ⟨A, B, hAB, hl⟩ := Finset.card_eq_two.1 hp.1
  have hS := sum_wt_level_two hst h01 h5 h21 hc
  rw [hl, Finset.sum_pair hAB] at hS
  have hlev : ∀ w : L.PrincipalVertex, w.1 = 2 ↔ w = A ∨ w = B := fun w => by
    change L.wgraph.depth w = 2 ↔ _
    rw [← h.mem_level, hl, Finset.mem_insert, Finset.mem_singleton]
  have hA := hp.2 A (h.mem_level.2 ((hlev A).2 (Or.inl rfl)))
  have hB := hp.2 B (h.mem_level.2 ((hlev B).2 (Or.inr rfl)))
  rcases le_total (L.wgraph.wt A) (L.wgraph.wt B) with hle | hle
  · exact ⟨A, B, hAB, hlev, hA, hB, hle, hS⟩
  · exact ⟨B, A, hAB.symm, fun w => (hlev w).trans or_comm, hB, hA, hle, by linarith⟩

/-- **Equal branches share their child.** -/
theorem false_of_equal_unshared (hst : L.IsStandard) (h01 : L.alg 0 1 = ⊥)
    (h5 : 5 < L.modulus ^ 2) (h21 : L.modulus ^ 2 ≤ 21 / 4) (hc : L.wgraph.IsChainOf 2 c)
    {c' : ℕ → L.dual.PrincipalVertex} (hc' : L.dual.wgraph.IsChainOf 2 c')
    {P Q T : L.PrincipalVertex} (hPQ : P ≠ Q)
    (hlev : ∀ w : L.PrincipalVertex, w.1 = 2 ↔ w = P ∨ w = Q)
    (hlo : (1 + √5) / 2 ≤ L.wgraph.wt P) (heq : L.wgraph.wt Q = L.wgraph.wt P)
    (hhi : L.wgraph.wt P ≤ 17 / 8)
    (hT : T.1 = 3) (hPT : L.wgraph.adj P T = 1)
    (hTuniq : ∀ y : L.PrincipalVertex, y.1 = 3 → L.wgraph.adj P y ≠ 0 → y = T)
    (hwT : L.wgraph.wt T = L.modulus * (L.wgraph.wt P - 1)) (hQT : L.wgraph.adj Q T = 0)
    {R S : L.dual.PrincipalVertex} (hRS : R ≠ S)
    (hlev' : ∀ w : L.dual.PrincipalVertex, w.1 = 2 ↔ w = R ∨ w = S)
    (hR : (1 + √5) / 2 ≤ L.dual.wgraph.wt R) (hS : (1 + √5) / 2 ≤ L.dual.wgraph.wt S) :
    False := by
  classical
  obtain ⟨hd1, hd2, hd'⟩ := modulus_bounds h5 h21
  set G := L.wgraph with hG
  have h := L.isGraded_wgraph hst
  have hst' := L.dual_isStandard hst
  have h01' := alg_zero_one_dual_eq_bot h01
  have hQ2 : Q.1 = 2 := (hlev Q).2 (Or.inr rfl)
  have hadj' : ∀ {v : L.dual.PrincipalVertex}, v.1 = 2 → L.dual.wgraph.adj (c' 1) v = 1 :=
    fun hv => adj_level_two_eq_one hst' h01' (by rwa [L.dual_modulus]) (by rwa [L.dual_modulus])
      hc' hv
  obtain ⟨U, hU, hQU, hUuniq, hwU, -⟩ := exists_only_child_of_le hst h01 h5 h21 hc hQ2
    (by rwa [heq]) (by rwa [heq])
  rw [heq, ← hwT] at hwU
  have hUT : U ≠ T := by
    intro h0
    rw [h0, hQT] at hQU
    exact absurd hQU zero_ne_one
  have hPU : G.adj P U = 0 := by
    by_contra hne
    exact hUT (hTuniq U hU hne)
  have hl3 : G.level 3 = {T, U} := by
    ext w
    rw [h.mem_level, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hw => ?_, fun hw => by rcases hw with rfl | rfl <;> assumption⟩
    obtain ⟨u, hu, huw⟩ := h.exists_parent w (show w.1 ≠ 0 by have : w.1 = 3 := hw; omega)
    rcases (hlev u).1 (show u.1 = 2 by
        have h1 : u.1 + 1 = w.1 := hu; have h2 : w.1 = 3 := hw; omega) with rfl | rfl
    · exact Or.inl (hTuniq w hw huw)
    · exact Or.inr (hUuniq w hw huw)
  obtain ⟨mP, mQ, hm1, hm2, hm3, hm4⟩ := L.tpoLink_wgraph_dual hst (by linarith) 2 c c' le_rfl
    hc hc' P Q hPQ hlev (adj_level_two_eq_one hst h01 h5 h21 hc ((hlev P).2 (Or.inl rfl)))
    (adj_level_two_eq_one hst h01 h5 h21 hc hQ2) R S hRS hlev'
    (hadj' ((hlev' R).2 (Or.inl rfl))) (hadj' ((hlev' S).2 (Or.inr rfl)))
  have hmT : mP T + mQ T = 1 := by rw [hm1 T hT, ← hG, hPT, hQT]
  have hmU : mP U + mQ U = 1 := by rw [hm1 U hU, ← hG, hPU, hQU]
  have hm := hm2 (G.level 3) fun _ => h.mem_level
  rw [show (2 : ℕ) - 1 = 1 from rfl, wt_chain_one h01 hc, hl3, Finset.sum_pair hUT.symm,
    Finset.sum_pair hUT.symm, hwU] at hm
  have h3 : mP T ≠ 0 ∨ mQ U ≠ 0 := by
    rcases hm3 with ⟨y, hy, hne⟩ | ⟨y, hy, hne⟩ <;> obtain ⟨h1, h2⟩ := Nat.mul_ne_zero_iff.1 hne
    · exact Or.inl (hTuniq y hy h1 ▸ h2)
    · exact Or.inr (hUuniq y hy h1 ▸ h2)
  have h4 : mQ T ≠ 0 ∨ mP U ≠ 0 := by
    rcases hm4 with ⟨y, hy, hne⟩ | ⟨y, hy, hne⟩ <;> obtain ⟨h1, h2⟩ := Nat.mul_ne_zero_iff.1 hne
    · exact Or.inl (hTuniq y hy h1 ▸ h2)
    · exact Or.inr (hUuniq y hy h1 ▸ h2)
  have hg : 8 / 5 < (1 + √5) / 2 := by
    nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  by_cases h0 : mP T = 0
  · have e1 : mP U = 0 := by omega
    rw [h0, e1] at hm
    obtain ⟨hm, -⟩ := hm
    simp only [Nat.cast_zero, zero_mul, add_zero] at hm
    nlinarith
  · have e1 : mQ T = 0 := by omega
    have e2 : mQ U = 0 := by omega
    rw [e1, e2] at hm
    obtain ⟨-, hm⟩ := hm
    simp only [Nat.cast_zero, zero_mul, add_zero] at hm
    nlinarith

/-- Of two branches of the dual one has no common vertex of depth `3` with a branch `P` whose
only child is missed by the other branch. -/
theorem exists_dual_branch_without_common_vertex
    {c' : ℕ → L.dual.PrincipalVertex} (hc : L.wgraph.IsChainOf 2 c)
    (hc' : L.dual.wgraph.IsChainOf 2 c') {P Q T : L.PrincipalVertex} (hPQ : P ≠ Q)
    (hlev : ∀ w : L.PrincipalVertex, w.1 = 2 ↔ w = P ∨ w = Q)
    (hP : L.wgraph.adj (c 1) P = 1) (hQ : L.wgraph.adj (c 1) Q = 1) (hT : T.1 = 3)
    (hPT : L.wgraph.adj P T = 1)
    (hTuniq : ∀ y : L.PrincipalVertex, y.1 = 3 → L.wgraph.adj P y ≠ 0 → y = T)
    (hQT : L.wgraph.adj Q T = 0)
    {R S : L.dual.PrincipalVertex} (hRS : R ≠ S)
    (hlev' : ∀ w : L.dual.PrincipalVertex, w.1 = 2 ↔ w = R ∨ w = S)
    (hR : L.dual.wgraph.adj (c' 1) R = 1) (hS : L.dual.wgraph.adj (c' 1) S = 1) :
    (∀ y : L.PrincipalVertex, y.1 = 3 → L.wgraph.adj P y ≠ 0 →
        finrank ℂ (L.corner 3 (R.2.out.1 : 𝔄) y.2.out.1) = 0) ∨
      ∀ y : L.PrincipalVertex, y.1 = 3 → L.wgraph.adj P y ≠ 0 →
        finrank ℂ (L.corner 3 (S.2.out.1 : 𝔄) y.2.out.1) = 0 := by
  have h := L.isForkData_of_isChainOf le_rfl hc hPQ hlev hP hQ
  have h' := IsForkData.isDualForkData L
    (L.dual.isForkData_of_isChainOf le_rfl hc' hRS hlev' hR hS)
  have hcount := L.finrank_corner_add_eq (m := 3)
    (L.mem_alg_zero_of_le (by omega) h.p_mem) (L.mem_alg_zero_of_le (by omega) h.q_mem)
    (L.alg_mono 1 3 0 3 (by omega) le_rfl h'.p_mem) (L.alg_mono 1 3 0 3 (by omega) le_rfl h'.q_mem)
    h.p_proj h.q_proj h'.p_proj h'.q_proj h.p_mul_q h'.p_mul_q
    (L.basicIdeal_le_succ 2 h.one_sub_mem) (L.dualIdeal_le_basicIdeal_succ 2 h'.one_sub_mem) T hT
  rw [(L.adj_eq_finrank_corner ((hlev P).2 (Or.inl rfl)) hT).symm.trans hPT,
    (L.adj_eq_finrank_corner ((hlev Q).2 (Or.inr rfl)) hT).symm.trans hQT] at hcount
  rcases Nat.eq_zero_or_pos (finrank ℂ (L.corner 3 (R.2.out.1 : 𝔄) T.2.out.1)) with h0 | h0
  · exact Or.inl fun y hy hPy => by rw [hTuniq y hy hPy]; exact h0
  · exact Or.inr fun y hy hPy => by rw [hTuniq y hy hPy]; omega

/-- The bound from the weight equation with the minus sign. -/
theorem weight_bound_of_relation {x a s : ℝ} (h5 : 5 < x) (h21 : x ≤ 21 / 4) (hs : 0 < s)
    (hrel : (x - 4) * a * s + x * (a + s) = x * (x - 1)) (ha : 173 / 100 ≤ a) :
    s < 1787 / 1000 := by
  have e : s * (x + (x - 4) * a) = x * (x - 1 - a) := by linarith
  by_contra hlt
  nlinarith only [e, h5, h21, ha, mul_nonneg (mul_nonneg (by linarith : 0 ≤ x - 4)
    (by linarith : 0 ≤ a - 173 / 100)) hs.le,
    mul_le_mul_of_nonneg_left (not_lt.1 hlt) (by nlinarith : 0 ≤ x + (x - 4) * (173 / 100))]

/-- A branch of weight the golden ratio at depth `2` puts the squared modulus at `3 + √5`. -/
theorem modulus_sq_eq_of_golden (hst : L.IsStandard) (h01 : L.alg 0 1 = ⊥)
    (h5 : 5 < L.modulus ^ 2) (h21 : L.modulus ^ 2 ≤ 21 / 4) (hc : L.wgraph.IsChainOf 2 c)
    {P : L.PrincipalVertex} (hP : P.1 = 2) (hw : L.wgraph.wt P = (1 + √5) / 2) :
    L.modulus ^ 2 = 3 + √5 := by
  obtain ⟨hd1, hd2, -⟩ := modulus_bounds h5 h21
  have hs5 : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have b5 : 2236 / 1000 < √5 ∧ √5 < 2237 / 1000 :=
    ⟨by nlinarith [Real.sqrt_nonneg 5], by nlinarith [Real.sqrt_nonneg 5]⟩
  obtain ⟨T, -, -, -, hwT, hT2⟩ :=
    exists_only_child_of_le hst h01 h5 h21 hc hP hw.ge (by rw [hw]; linarith)
  rw [hw] at hwT
  have hlt : L.modulus * ((1 + √5) / 2 - 1) < 2292 / 1000 * (619 / 1000) :=
    mul_lt_mul'' hd2 (by linarith) L.modulus_pos.le (by linarith)
  rw [← hwT] at hlt
  have hs2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rcases wt_cases_of_sq_lt_three hst T (by nlinarith [Real.sqrt_nonneg 2]) with h | h | h
  · nlinarith [Real.sqrt_nonneg 2]
  · have hsq : L.modulus ^ 2 * ((1 + √5) / 2 - 1) ^ 2 = 2 := by rw [← mul_pow, ← hwT, h, hs2]
    linear_combination ((3 + √5) / 2) * hsq +
      (-L.modulus ^ 2 * (√5 + 1) / 8) * hs5
  · linarith

/-- No pair of branches without a common vertex has the weights of the weight equation. -/
theorem false_of_weight_relation (hst : L.IsStandard) (h01 : L.alg 0 1 = ⊥)
    (h5 : 5 < L.modulus ^ 2) (h21 : L.modulus ^ 2 ≤ 21 / 4) (hc : L.wgraph.IsChainOf 2 c)
    {c' : ℕ → L.dual.PrincipalVertex} (hc' : L.dual.wgraph.IsChainOf 2 c')
    {P : L.PrincipalVertex} (hP : P.1 = 2) (hlo : (1 + √5) / 2 ≤ L.wgraph.wt P)
    {S : L.dual.PrincipalVertex} (hS : S.1 = 2) (hlo' : (1 + √5) / 2 ≤ L.dual.wgraph.wt S)
    (hrel : (L.modulus ^ 2 - 4) * L.wgraph.wt P * L.dual.wgraph.wt S +
      L.modulus ^ 2 * (L.wgraph.wt P + L.dual.wgraph.wt S) =
      L.modulus ^ 2 * (L.modulus ^ 2 - 1)) : False := by
  obtain ⟨hd1, hd2, -⟩ := modulus_bounds h5 h21
  have hst' := L.dual_isStandard hst
  set a := L.wgraph.wt P with ha
  set s := L.dual.wgraph.wt S with hs
  set x := L.modulus ^ 2 with hx
  have hs5 : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have b5 : 22360 / 10000 < √5 ∧ √5 < 22361 / 10000 :=
    ⟨by nlinarith [Real.sqrt_nonneg 5], by nlinarith [Real.sqrt_nonneg 5]⟩
  have hrel' : (x - 4) * s * a + x * (s + a) = x * (x - 1) := by linarith
  -- a branch of weight the golden ratio puts the other one into a gap
  have hgold : ∀ u : ℝ, u * (x + (x - 4) * ((1 + √5) / 2)) = x * (x - 1 - (1 + √5) / 2) →
      x = 3 + √5 → 1881 / 1000 < u ∧ u < 1901 / 1000 := by
    intro u hu hxe
    rw [hxe] at hu
    have e : (3 + √5 - 4) * ((1 + √5) / 2) = 2 := by linear_combination (1 / 2 : ℝ) * hs5
    rw [e] at hu
    constructor <;> nlinarith only [hu, b5.1, b5.2, hs5]
  by_cases h3 : a ^ 2 < 3
  · rcases wt_cases_of_sq_lt_three hst P h3 with h | h | h
    · linarith
    · nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    · rw [← ha] at h
      obtain ⟨h1, h2⟩ := hgold s (by rw [← h]; linarith)
        (modulus_sq_eq_of_golden hst h01 h5 h21 hc hP h)
      exact not_wt_mem_Ioo_nine hst' S h1 h2
  by_cases h3' : s ^ 2 < 3
  · rcases wt_cases_of_sq_lt_three hst' S h3' with h | h | h
    · linarith
    · nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    · rw [← hs] at h
      have hm := modulus_sq_eq_of_golden hst' (alg_zero_one_dual_eq_bot h01)
        (by rwa [L.dual_modulus]) (by rwa [L.dual_modulus]) hc' hS h
      rw [L.dual_modulus] at hm
      obtain ⟨h1, h2⟩ := hgold a (by rw [← h]; linarith) hm
      exact not_wt_mem_Ioo_nine hst P h1 h2
  -- both at least `√3`: then both are `√3`, and the child of `P` is no weight
  have ha3 : 173 / 100 ≤ a := by nlinarith
  have hs3 : 173 / 100 ≤ s := by nlinarith
  have ha179 : a < 179 / 100 := by
    linarith [weight_bound_of_relation h5 h21 (by linarith) hrel' hs3]
  obtain ⟨T, -, -, -, hwT, -⟩ :=
    exists_only_child_of_le hst h01 h5 h21 hc hP hlo (by rw [← ha]; linarith)
  rcases wt_sq_cases_of_lt hst P ha179 with h | h
  · rw [← ha] at h
    have ha' : a < 17321 / 10000 := by nlinarith
    have e1 : 2236 / 1000 * (73 / 100) ≤ L.modulus * (a - 1) :=
      mul_le_mul hd1.le (by linarith) (by norm_num) (by linarith)
    have e2 : L.modulus * (a - 1) ≤ 2292 / 1000 * (7321 / 10000) :=
      mul_le_mul hd2.le (by linarith) (by linarith) (by norm_num)
    rw [← hwT] at e1 e2
    have hs2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have b2 : √2 < 15 / 10 := by nlinarith [Real.sqrt_nonneg 2]
    rcases wt_cases_of_sq_lt_three hst T (by nlinarith) with ht | ht | ht <;> linarith
  · linarith

/-- **Two heavy branches on both sides give the graph of `su(2)` at level five.** -/
theorem hasSuTwoFiveGraph_of_hasHeavyPair (hst : L.IsStandard) (h01 : L.alg 0 1 = ⊥)
    (h5 : 5 < L.modulus ^ 2) (h21 : L.modulus ^ 2 ≤ 21 / 4) (hc : L.wgraph.IsChainOf 2 c)
    (hp : HasHeavyPair L) (hp' : HasHeavyPair L.dual) : HasSuTwoFiveGraph L := by
  have hst' := L.dual_isStandard hst
  have h01' := alg_zero_one_dual_eq_bot h01
  have h5' : 5 < L.dual.modulus ^ 2 := by rwa [L.dual_modulus]
  have h21' : L.dual.modulus ^ 2 ≤ 21 / 4 := by rwa [L.dual_modulus]
  obtain ⟨c', hc'⟩ := isChain_two_wgraph_of_alg_eq_bot hst' h01'
  obtain ⟨P, Q, hPQ, hlev, hlo, -, hle, hsum⟩ :=
    exists_branches_of_hasHeavyPair hst h01 h5 h21 hc hp
  obtain ⟨R, S, hRS, hlev', hR, hS, -, hsum'⟩ :=
    exists_branches_of_hasHeavyPair hst' h01' h5' h21' hc' hp'
  rw [L.dual_modulus] at hsum'
  have hP2 : P.1 = 2 := (hlev P).2 (Or.inl rfl)
  have hhi : L.wgraph.wt P ≤ 17 / 8 := by linarith
  obtain ⟨T, hT, hPT, hTuniq, hwT, -⟩ := exists_only_child_of_le hst h01 h5 h21 hc hP2 hlo hhi
  by_cases hQT : L.wgraph.adj Q T = 0
  swap
  · exact hasSuTwoFiveGraph_of_shared_child hst h01 h5 h21 hc hPQ hlev hlo hle hsum hT hPT hTuniq
      hwT hQT
  exfalso
  rcases hle.eq_or_lt with heq | hlt
  · exact false_of_equal_unshared hst h01 h5 h21 hc hc' hPQ hlev hlo heq.symm hhi hT hPT hTuniq
      hwT hQT hRS hlev' hR hS
  have hP1 := adj_level_two_eq_one hst h01 h5 h21 hc hP2
  have hQ1 := adj_level_two_eq_one hst h01 h5 h21 hc ((hlev Q).2 (Or.inr rfl))
  have hR1 := adj_level_two_eq_one hst' h01' h5' h21' hc' ((hlev' R).2 (Or.inl rfl))
  have hS1 := adj_level_two_eq_one hst' h01' h5' h21' hc' ((hlev' S).2 (Or.inr rfl))
  have hg : 8 / 5 < (1 + √5) / 2 := by
    nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  obtain ⟨R, S, hRS, hlev', hR, hS, hR1, hS1, hsum', hno⟩ :
      ∃ R S, R ≠ S ∧ (∀ w : L.dual.PrincipalVertex, w.1 = 2 ↔ w = R ∨ w = S) ∧
        (1 + √5) / 2 ≤ L.dual.wgraph.wt R ∧ (1 + √5) / 2 ≤ L.dual.wgraph.wt S ∧
        L.dual.wgraph.adj (c' 1) R = 1 ∧ L.dual.wgraph.adj (c' 1) S = 1 ∧
        L.dual.wgraph.wt R + L.dual.wgraph.wt S = L.modulus ^ 2 - 1 ∧
        ∀ y : L.PrincipalVertex, y.1 = 3 → L.wgraph.adj P y ≠ 0 →
          finrank ℂ (L.corner 3 (S.2.out.1 : 𝔄) y.2.out.1) = 0 := by
    rcases exists_dual_branch_without_common_vertex hc hc' hPQ hlev hP1 hQ1 hT hPT hTuniq
      hQT hRS hlev' hR1 hS1 with h | h
    · exact ⟨S, R, hRS.symm, fun w => (hlev' w).trans or_comm, hS, hR, hS1, hR1, by linarith, h⟩
    · exact ⟨R, S, hRS, hlev', hR, hS, hR1, hS1, hsum', h⟩
  have hS2 : S.1 = 2 := (hlev' S).2 (Or.inr rfl)
  have hr : L.dual.wgraph.wt R = L.modulus ^ 2 - 1 - L.dual.wgraph.wt S := by linarith
  rcases weight_relation_of_no_common_vertex hst h01 hc hc' hPQ hlev hP1 hQ1 (by linarith) hlt
    hRS hlev' hR1 hS1 hno with h | h <;> rw [hr] at h
  · -- the plus sign: `d ^ 2 = (1 + a) * (1 + s)`
    have h1 : L.modulus ^ 2 * ((1 + L.wgraph.wt P) * (1 + L.dual.wgraph.wt S) - L.modulus ^ 2)
        = 0 := by linear_combination -h
    have h2 := (mul_eq_zero.1 h1).resolve_left (by positivity)
    nlinarith
  · exact false_of_weight_relation hst h01 h5 h21 hc hc' hP2 hlo hS2 hS
      (by linear_combination -h)

end FarTopology.Subfactor
