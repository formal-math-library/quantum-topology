import Canon.Lemmas.SmallIndexSubfactors.Obstructions.DepthTwo.BelowFiveLevel
import Canon.Lemmas.Subfactor.Gap.TpoLink

/-!
# No supertransitivity one between four and five

Let a standard λ-lattice have squared modulus in `(4, 5)`. Its principal graph is a chain up to
depth `3`: depth `2` has one vertex, joined by one edge. Two branches of weight at least the
golden ratio have a child each, of weight `d (a - 1)` for a branch of weight `a ≤ 2`; by the
triple point obstruction either they share it, or a child of weight `1` appears, and both end in
a weight whose square is no Jones value.

## Main results

* `SmallIndexSubfactors.isChain_three_of_sq_mem_Ioo`: the chain reaches depth `3`.
-/

open LambdaLattice Subfactor.Gap

namespace SmallIndexSubfactors

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄} {c : ℕ → L.PrincipalVertex}

/-- A weight below `179 / 100` is `√3` or has square below `3`, by Jones's restriction. -/
theorem wt_sq_cases_of_lt (hst : L.IsStandard) (v : L.PrincipalVertex)
    (hv : L.wgraph.wt v < 179 / 100) :
    L.wgraph.wt v ^ 2 = 3 ∨ L.wgraph.wt v ^ 2 < 3 := by
  obtain ⟨n, hn, hw⟩ := exists_wt_eq_two_cos hst v (by linarith)
  have hn7 : n < 7 := by
    by_contra h7
    rw [not_lt] at h7
    have hle : Real.pi / n ≤ 449 / 1000 :=
      (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
        (show (7 : ℝ) ≤ n by exact_mod_cast h7)).trans (by linarith [Real.pi_lt_d4])
    have hsq : (Real.pi / n) ^ 2 ≤ (449 / 1000) ^ 2 := pow_le_pow_left₀ (by positivity) hle 2
    linarith [Real.one_sub_sq_div_two_le_cos (x := Real.pi / n)]
  rcases Nat.lt_or_ge n 6 with h6 | h6
  · right
    rw [hw]
    interval_cases n
    · rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, Real.cos_pi_div_three]
      norm_num
    · rw [show ((4 : ℕ) : ℝ) = 4 by norm_num, Real.cos_pi_div_four, mul_pow, div_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    · rw [show ((5 : ℕ) : ℝ) = 5 by norm_num, Real.cos_pi_div_five]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
  · left
    rw [hw, show n = 6 by omega, show ((6 : ℕ) : ℝ) = 6 by norm_num, Real.cos_pi_div_six,
      mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num

/-- With squared modulus in `(4, 5)`, a branch `P` of weight less than `2` beside a branch `Q`,
neither of weight `1`, has a single child, joined by one edge, of weight `d (wt P - 1) ≥ √2`; so
`wt P ≥ √3`. -/
theorem exists_child_of_sq_mem_Ioo (hst : L.IsStandard) (h4 : 4 < L.modulus ^ 2)
    (h5 : L.modulus ^ 2 < 5) (hc : L.wgraph.IsChainOf 2 c) {P : L.PrincipalVertex}
    (hP : P.1 = 2) (hlo : (1 + √5) / 2 ≤ L.wgraph.wt P) (hhi : L.wgraph.wt P < 2) :
    ∃ T : L.PrincipalVertex, T.1 = 3 ∧ L.wgraph.adj P T = 1 ∧
      (∀ y : L.PrincipalVertex, y.1 = 3 → L.wgraph.adj P y ≠ 0 → y = T) ∧
      L.wgraph.wt T = L.modulus * (L.wgraph.wt P - 1) ∧ √2 ≤ L.wgraph.wt T ∧
      3 ≤ L.wgraph.wt P ^ 2 := by
  classical
  obtain ⟨hd2, hd9, hd'⟩ := modulus_bounds_of_sq_mem_Ioo h4 h5
  set G := L.wgraph
  have h := L.isGraded_wgraph hst
  have hup := up_eq_of_depth_two hst (alg_zero_one_eq_bot_of_sq_mem_Ioo hst h4 h5) hc hP
  rw [(adj_eq_one_and_wt_cases hst h4 h5 hc hP).1, Nat.cast_one] at hup
  have hs2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs5 : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have b2 : 7 / 5 < √2 := by nlinarith [Real.sqrt_nonneg 2]
  have b5 : 11 / 5 < √5 := by nlinarith [Real.sqrt_nonneg 5]
  have hbig : ∀ y : L.PrincipalVertex, G.adj P y ≠ 0 → √2 ≤ G.wt y := fun y hPy =>
    (wt_eq_one_or_sqrt_two_le hst y).resolve_left fun hy => by
      have := (wt_eq_modulus_of_adj_of_wt_eq_one hst hd2 hd' hy
        (by rwa [h.adj_comm] : G.adj y P ≠ 0)).2
      linarith
  obtain ⟨T, hT, hPT⟩ : ∃ T : L.PrincipalVertex, T.1 = 3 ∧ G.adj P T ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h0 : G.up P = 0 := (h.up_eq_zero_iff P).2 fun y hy =>
      hcon y (show y.1 = 3 by have : y.1 = P.1 + 1 := hy; omega)
    rw [hup] at h0
    nlinarith
  have huniq : ∀ y : L.PrincipalVertex, y.1 = 3 → G.adj P y ≠ 0 → y = T := fun y hy hPy => by
    by_contra hne
    have hpair := h.sum_le_up P {y, T} fun t ht => by
      rw [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact ⟨show _ = P.1 + 1 by rw [hP]; exact hy, hPy⟩
      · exact ⟨show _ = P.1 + 1 by rw [hP]; exact hT, hPT⟩
    rw [Finset.sum_pair hne, hup] at hpair
    nlinarith [hbig y hPy, hbig T hPT]
  have hsingle : G.up P = (G.adj P T : ℝ) * G.wt T := by
    rw [WGraph.up]
    refine Finset.sum_eq_single_of_mem T (h.mem_level.2 (show T.1 = P.1 + 1 by omega))
      fun y hy hne => ?_
    have hy' : y.1 = P.1 + 1 := h.mem_level.1 hy
    by_cases hPy : G.adj P y = 0
    · rw [hPy, Nat.cast_zero, zero_mul]
    · exact absurd (huniq y (by omega) hPy) hne
  have hone : G.adj P T = 1 := by
    by_contra hne
    have : (2 : ℝ) ≤ (G.adj P T : ℝ) := by exact_mod_cast (by omega : 2 ≤ G.adj P T)
    rw [hup] at hsingle
    nlinarith [hbig T hPT]
  rw [hone, Nat.cast_one, one_mul, hup] at hsingle
  refine ⟨T, hT, hone, huniq, hsingle.symm, hbig T hPT, ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  rcases wt_cases_of_sq_lt_three hst P hlt with hw | hw | hw
  · linarith
  · nlinarith
  · have hT2 := hbig T hPT
    rw [← hsingle, hw] at hT2
    nlinarith

/-- With squared modulus in `(4, 5)` two vertices of depth `2` do not share a child. -/
theorem false_of_shared_child (hst : L.IsStandard) (h4 : 4 < L.modulus ^ 2)
    (h5 : L.modulus ^ 2 < 5) (hc : L.wgraph.IsChainOf 2 c) {P Q T : L.PrincipalVertex}
    (hPQ : P ≠ Q) (hlev : ∀ w : L.PrincipalVertex, w.1 = 2 ↔ w = P ∨ w = Q)
    (hle : L.wgraph.wt P ≤ L.wgraph.wt Q)
    (hsum : L.wgraph.wt P + L.wgraph.wt Q = L.modulus ^ 2 - 1)
    (hlo : 3 ≤ L.wgraph.wt P ^ 2) (hT : T.1 = 3) (hPT : L.wgraph.adj P T = 1)
    (hwT : L.wgraph.wt T = L.modulus * (L.wgraph.wt P - 1)) (hQT : L.wgraph.adj Q T ≠ 0) :
    False := by
  classical
  obtain ⟨hd2, hd9, -⟩ := modulus_bounds_of_sq_mem_Ioo h4 h5
  set G := L.wgraph
  set a := G.wt P with ha
  set b := G.wt Q with hb
  set x := L.modulus ^ 2 with hx
  have h := L.isGraded_wgraph hst
  have hb1 : 1 ≤ b := h.one_le_wt Q
  have ha0 : 0 < a := h.wt_pos P
  have hl : G.level 2 = {P, Q} := by
    ext w
    rw [h.mem_level, Finset.mem_insert, Finset.mem_singleton]
    exact hlev w
  have he := h.up_add_sum_level (x := T) (k := 2) hT
  rw [hl, Finset.sum_pair hPQ, h.adj_comm T P, h.adj_comm T Q, hPT, Nat.cast_one, one_mul, hwT,
    ← mul_assoc, ← pow_two, ← hx, ← ha, ← hb] at he
  -- the edge from `Q` is simple and nothing is above `T`
  have hQ1 : G.adj Q T = 1 := by
    by_contra hne
    have h2 : (2 : ℝ) ≤ (G.adj Q T : ℝ) := by exact_mod_cast (by omega : 2 ≤ G.adj Q T)
    rcases h.up_eq_zero_or_one_le T with h0 | h0 <;> nlinarith
  rw [hQ1, Nat.cast_one, one_mul] at he
  have hT0 : G.up T = 0 := (h.up_eq_zero_or_one_le T).resolve_right fun h1 => by nlinarith
  rw [hT0, zero_add] at he
  have hax : x * a = 2 * x - 1 := by linarith
  -- nothing but `T` is above `Q`
  have hQ : Q.1 = 2 := (hlev Q).2 (Or.inr rfl)
  have hupQ := up_eq_of_depth_two hst (alg_zero_one_eq_bot_of_sq_mem_Ioo hst h4 h5) hc hQ
  rw [(adj_eq_one_and_wt_cases hst h4 h5 hc hQ).1, Nat.cast_one, ← hb] at hupQ
  have honly : ∀ y ∈ G.level (G.depth Q + 1), y ≠ T → (G.adj Q y : ℝ) * G.wt y = 0 := by
    intro y hy hne
    by_contra hne0
    have hQy : G.adj Q y ≠ 0 := fun h0 => hne0 (by rw [h0, Nat.cast_zero, zero_mul])
    have hs := h.sum_le_up Q {y, T} fun t ht => by
      rw [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact ⟨h.mem_level.1 hy, hQy⟩
      · exact ⟨show _ = Q.1 + 1 by rw [hQ]; exact hT, hQT⟩
    rw [Finset.sum_pair hne, hupQ, hwT] at hs
    have hy1 := h.one_le_wt y
    -- `d (b - a) ≥ 1` against `b - a = x + 2 / x - 5 < 2 / 5`
    have hxd : x * (b - a) < 2 := by nlinarith
    have h1 : 1 ≤ L.modulus * (b - a) := by nlinarith
    nlinarith
  have hupQ' : G.up Q = G.wt T := by
    have hTlev : G.depth T = G.depth Q + 1 := by change T.1 = Q.1 + 1; omega
    rw [WGraph.up, Finset.sum_eq_single_of_mem T (h.mem_level.2 hTlev)
      honly, hQ1, Nat.cast_one, one_mul]
  rw [hupQ, hwT] at hupQ'
  have hab : b = a := by
    have := mul_left_cancel₀ L.modulus_pos.ne' hupQ'
    linarith
  -- so `x² - 5 x + 2 = 0` and `a` is no weight
  have hxq : x * x - 5 * x + 2 = 0 := by rw [hab] at hsum; nlinarith
  have hx1 : 9 / 2 < x := by nlinarith
  have hx2 : x < 23 / 5 := by nlinarith
  rcases wt_sq_cases_of_lt hst P (by rw [← ha]; nlinarith) with hw | hw
  · rw [← ha] at hw
    have : 7 / 4 < a := by nlinarith
    nlinarith
  · linarith

/-- With squared modulus in `(4, 5)`, no child `y` of the heavier branch `Q` fits beside the
child of weight `d (wt P - 1)` of the lighter one in the triple point equations. -/
theorem false_of_light_child (hst : L.IsStandard) (h4 : 4 < L.modulus ^ 2)
    (h5 : L.modulus ^ 2 < 5) {P Q T y : L.PrincipalVertex} (hQy : L.wgraph.adj Q y ≠ 0)
    (hsum : L.wgraph.wt P + L.wgraph.wt Q = L.modulus ^ 2 - 1)
    (hlo : 3 ≤ L.wgraph.wt P ^ 2) (hwT : L.wgraph.wt T = L.modulus * (L.wgraph.wt P - 1))
    {W : ℝ} (hW : 3 ≤ W ^ 2) (hW0 : 0 ≤ W)
    (hbound : L.modulus * L.wgraph.wt P + L.wgraph.wt y ≤
      L.modulus * (L.modulus ^ 2 - 1 - W)) : False := by
  obtain ⟨hd2, hd9, hd'⟩ := modulus_bounds_of_sq_mem_Ioo h4 h5
  have h := L.isGraded_wgraph hst
  have hs2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have b2 : 7 / 5 < √2 ∧ √2 < 3 / 2 :=
    ⟨by nlinarith only [hs2, Real.sqrt_nonneg 2], by nlinarith only [hs2, Real.sqrt_nonneg 2]⟩
  have hs5 : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have b5 : √5 < 2237 / 1000 := by nlinarith only [hs5, Real.sqrt_nonneg 5]
  have ha173 : 173 / 100 ≤ L.wgraph.wt P := by nlinarith only [hlo, h.wt_pos P]
  have hW173 : 173 / 100 ≤ W := by nlinarith only [hW, hW0]
  have hgap : L.modulus ^ 2 - 1 - L.wgraph.wt P - W < 54 / 100 := by linarith
  -- the child has weight `1`, so `Q` has weight `d`
  have hy1 : L.wgraph.wt y = 1 := by
    refine (wt_eq_one_or_sqrt_two_le hst y).resolve_right fun hy2 => ?_
    nlinarith only [hy2, b2.1, hbound, mul_le_mul_of_nonneg_left hgap.le L.modulus_pos.le, hd9]
  have hQd : L.wgraph.wt Q = L.modulus :=
    (wt_eq_modulus_of_adj_of_wt_eq_one hst hd2 hd' hy1 (u := Q)
      (by rwa [h.adj_comm])).2
  rw [hQd] at hsum
  -- so `P` has weight `√3` and its child none
  have hdlt : L.modulus < 2237 / 1000 :=
    lt_of_pow_lt_pow_left₀ 2 (by norm_num) (h5.trans_le (by norm_num))
  have hPhi : L.wgraph.wt P < 179 / 100 := by
    nlinarith only [hsum, hdlt, mul_pos (sub_pos.2 hd2) (sub_pos.2 hdlt)]
  rcases wt_sq_cases_of_lt hst P hPhi with hw | hw
  · have hs3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hP3 : L.wgraph.wt P = √3 :=
      (sq_eq_sq₀ (h.wt_pos P).le (Real.sqrt_nonneg 3)).1 (by rw [hs3]; exact hw)
    have b3 : 1732 / 1000 < √3 ∧ √3 < 17321 / 10000 :=
      ⟨by nlinarith only [hs3, Real.sqrt_nonneg 3], by nlinarith only [hs3, Real.sqrt_nonneg 3]⟩
    rw [hP3] at hwT hsum
    have hd22 : 2226 / 1000 < L.modulus := by nlinarith only [hsum, b3.1, hd2]
    have hlow : 162 / 100 < L.wgraph.wt T := by rw [hwT]; nlinarith only [hd22, b3.1]
    have hhigh : L.wgraph.wt T < 164 / 100 := by rw [hwT]; nlinarith only [hdlt, b3, hd2]
    rcases wt_cases_of_sq_lt_three hst T (by nlinarith only [hlow, hhigh]) with ht | ht | ht <;>
      rw [ht] at hlow hhigh <;> linarith [b2.2, b5]
  · nlinarith only [hw, hlo]

/-- **No supertransitivity one between four and five**: the principal graph of a standard
λ-lattice of squared modulus in `(4, 5)` is a chain up to depth `3`. -/
theorem isChain_three_of_sq_mem_Ioo (hst : L.IsStandard) (h4 : 4 < L.modulus ^ 2)
    (h5 : L.modulus ^ 2 < 5) : L.wgraph.IsChain 3 := by
  classical
  obtain ⟨hd2, hd9, hd'⟩ := modulus_bounds_of_sq_mem_Ioo h4 h5
  have h01 := alg_zero_one_eq_bot_of_sq_mem_Ioo hst h4 h5
  have hst' := L.dual_isStandard hst
  have hMd : L.dual.modulus = L.modulus := L.dual_modulus
  have h4' : 4 < L.dual.modulus ^ 2 := by rw [hMd]; exact h4
  have h5' : L.dual.modulus ^ 2 < 5 := by rw [hMd]; exact h5
  obtain ⟨c, hc⟩ := isChain_two_wgraph_of_alg_eq_bot hst h01
  obtain ⟨c', hc'⟩ :=
    isChain_two_wgraph_of_alg_eq_bot hst' (alg_zero_one_eq_bot_of_sq_mem_Ioo hst' h4' h5')
  set G := L.wgraph with hG
  have h := L.isGraded_wgraph hst
  have h' := L.dual.isGraded_wgraph hst'
  have hadj := fun v (hv : v ∈ G.level 2) =>
    (adj_eq_one_and_wt_cases hst h4 h5 hc (h.mem_level.1 hv)).1
  rcases level_two_cases_of_sq_mem_Ioo hst h4 h5 hc with h1 | ⟨h2, hbig⟩ | ⟨h3, -⟩
  · obtain ⟨P, hP⟩ := Finset.card_eq_one.1 h1
    have hPm : P ∈ G.level 2 := hP ▸ Finset.mem_singleton_self P
    refine ⟨fun k => if k < 2 then c k else P, fun k hk => ?_, fun k hk => ?_⟩
    · by_cases hk2 : k < 2
      · simp only [if_pos hk2]
        exact hc.1 k hk2
      · obtain rfl : k = 2 := by omega
        simp only [if_neg hk2]
        refine ⟨h.mem_level.1 hPm, fun Q hQ => ?_⟩
        have : Q ∈ G.level 2 := h.mem_level.2 hQ
        rwa [hP, Finset.mem_singleton] at this
    · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · exact hc.2 0 (by omega)
      · exact hadj P hPm
  swap
  · exact absurd h3 (level_two_card_ne_three_of_sq_mem_Ioo hst h4 h5 hc hc')
  exfalso
  have h2' : (L.dual.wgraph.level 2).card = 2 := by
    rw [card_level_two_dual_eq hst h4 h5 hc hc', ← hG, h2]
  have hbig' : ∀ v ∈ L.dual.wgraph.level 2, (1 + √5) / 2 ≤ L.dual.wgraph.wt v := by
    rcases level_two_cases_of_sq_mem_Ioo hst' h4' h5' hc' with h1 | ⟨-, h1⟩ | ⟨h1, -⟩
    · omega
    · exact h1
    · omega
  obtain ⟨A, B, hAB, hl⟩ := Finset.card_eq_two.1 h2
  obtain ⟨P', Q', hPQ', hl'⟩ := Finset.card_eq_two.1 h2'
  have hsum : G.wt A + G.wt B = L.modulus ^ 2 - 1 := by
    have e := sum_level_two_eq hst h01 hc
    have hAm : A ∈ G.level 2 := hl ▸ Finset.mem_insert_self A _
    have hBm : B ∈ G.level 2 := hl ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self B)
    rwa [← hG, hl, Finset.sum_pair hAB, hadj A hAm, hadj B hBm, Nat.cast_one,
      one_mul, one_mul] at e
  -- name `P` the lighter branch
  obtain ⟨P, Q, hPQ, hlevel, hle, hsum⟩ : ∃ P Q, P ≠ Q ∧ G.level 2 = {P, Q} ∧
      G.wt P ≤ G.wt Q ∧ G.wt P + G.wt Q = L.modulus ^ 2 - 1 := by
    rcases le_total (G.wt A) (G.wt B) with hle | hle
    · exact ⟨A, B, hAB, hl, hle, hsum⟩
    · exact ⟨B, A, hAB.symm, by rw [hl, Finset.pair_comm], hle, by linarith⟩
  have hlev : ∀ w : L.PrincipalVertex, w.1 = 2 ↔ w = P ∨ w = Q := fun w => by
    change G.depth w = 2 ↔ _
    rw [← h.mem_level, hlevel, Finset.mem_insert, Finset.mem_singleton]
  have hlev' : ∀ w : L.dual.PrincipalVertex, w.1 = 2 ↔ w = P' ∨ w = Q' := fun w => by
    change L.dual.wgraph.depth w = 2 ↔ _
    rw [← h'.mem_level, hl', Finset.mem_insert, Finset.mem_singleton]
  have hP2 := (hlev P).2 (Or.inl rfl)
  have hQ2 := (hlev Q).2 (Or.inr rfl)
  have hPm : P ∈ G.level 2 := h.mem_level.2 hP2
  have hQm : Q ∈ G.level 2 := h.mem_level.2 hQ2
  have hQbig := hbig Q hQm
  obtain ⟨T, hT, hPT, hTuniq, hwT, hT2, hlo⟩ :=
    exists_child_of_sq_mem_Ioo hst h4 h5 hc hP2 (hbig P hPm) (by nlinarith)
  by_cases hQT : G.adj Q T ≠ 0
  · exact false_of_shared_child hst h4 h5 hc hPQ hlev hle hsum hlo hT hPT hwT hQT
  rw [not_not] at hQT
  -- the weights of the branches of the dual are at least `√3` as well
  have hsum' : L.dual.wgraph.wt P' + L.dual.wgraph.wt Q' = L.modulus ^ 2 - 1 := by
    have e := sum_level_two_eq hst' (alg_zero_one_eq_bot_of_sq_mem_Ioo hst' h4' h5') hc'
    rwa [hl', Finset.sum_pair hPQ',
      (adj_eq_one_and_wt_cases hst' h4' h5' hc' ((hlev' P').2 (Or.inl rfl))).1,
      (adj_eq_one_and_wt_cases hst' h4' h5' hc' ((hlev' Q').2 (Or.inr rfl))).1, Nat.cast_one,
      one_mul, one_mul, hMd] at e
  have hlo' : ∀ v ∈ L.dual.wgraph.level 2, 3 ≤ L.dual.wgraph.wt v ^ 2 := fun v hv => by
    by_cases hv2 : L.dual.wgraph.wt v < 2
    · obtain ⟨-, -, -, -, -, -, hge⟩ :=
        exists_child_of_sq_mem_Ioo hst' h4' h5' hc' (h'.mem_level.1 hv) (hbig' v hv) hv2
      exact hge
    · nlinarith
  obtain ⟨mP, mQ, hm1, hm2, hm3, hm4⟩ := L.tpoLink_wgraph_dual hst hd2 2 c c' le_rfl hc hc'
    P Q hPQ hlev (hadj P hPm) (hadj Q hQm)
    P' Q' hPQ' hlev' (adj_eq_one_and_wt_cases hst' h4' h5' hc' ((hlev' P').2 (Or.inl rfl))).1
    (adj_eq_one_and_wt_cases hst' h4' h5' hc' ((hlev' Q').2 (Or.inr rfl))).1
  have hTone : mP T + mQ T = 1 := by
    have := hm1 T hT
    rw [← hG, hPT, hQT] at this
    omega
  -- the multiplicity with `T` has a child of `Q` as well, of weight `1`
  have main : ∀ (m : L.PrincipalVertex → ℕ) (W W' : ℝ), m T ≠ 0 → 3 ≤ W' ^ 2 → 0 ≤ W' →
      W + W' = L.modulus ^ 2 - 1 →
      L.modulus * W = L.modulus + ∑ y ∈ G.level 3, (m y : ℝ) * G.wt y →
      ∀ y : L.PrincipalVertex, y.1 = 3 → G.adj Q y ≠ 0 → m y ≠ 0 → False := by
    intro m W W' hmT hW' hW'0 hWW hm y hy hQy hmy
    have hne : y ≠ T := fun he => hQy (he ▸ hQT)
    have hpair : (m y : ℝ) * G.wt y + (m T : ℝ) * G.wt T ≤
        ∑ z ∈ G.level 3, (m z : ℝ) * G.wt z := by
      rw [← Finset.sum_pair (f := fun z => (m z : ℝ) * G.wt z) hne]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => by
        rw [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact h.mem_level.2 hy
        · exact h.mem_level.2 hT)
        fun z _ _ => mul_nonneg (Nat.cast_nonneg _) (h.wt_pos z).le
    have hy0 : G.wt y ≤ (m y : ℝ) * G.wt y := le_mul_of_one_le_left (h.wt_pos y).le
      (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hmy)
    have hT0 : G.wt T ≤ (m T : ℝ) * G.wt T := le_mul_of_one_le_left (h.wt_pos T).le
      (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hmT)
    have hbound : L.modulus * G.wt P + G.wt y ≤ L.modulus * (L.modulus ^ 2 - 1 - W') := by
      rw [← hWW, add_sub_cancel_right, hm]
      rw [hwT] at hT0 hpair
      linarith
    exact false_of_light_child hst h4 h5 hQy hsum hlo hwT hW' hW'0 hbound
  have hm := hm2 (G.level 3) fun _ => h.mem_level
  rw [show (2 : ℕ) - 1 = 1 from rfl, wt_chain_one h01 hc] at hm
  by_cases hmT : mP T = 0
  · have hmQ : mQ T ≠ 0 := by omega
    rcases hm3 with ⟨y, hy, hne⟩ | ⟨y, hy, hne⟩
    · obtain ⟨h1, h2⟩ := Nat.mul_ne_zero_iff.1 hne
      exact h2 (hTuniq y hy h1 ▸ hmT)
    · obtain ⟨h1, h2⟩ := Nat.mul_ne_zero_iff.1 hne
      exact main mQ _ _ hmQ (hlo' P' (h'.mem_level.2 ((hlev' P').2 (Or.inl rfl)))) (h'.wt_pos P').le
        (by rw [add_comm, hsum']) hm.2 y hy h1 h2
  · rcases hm4 with ⟨y, hy, hne⟩ | ⟨y, hy, hne⟩
    · obtain ⟨h1, h2⟩ := Nat.mul_ne_zero_iff.1 hne
      rw [hTuniq y hy h1] at h2
      omega
    · obtain ⟨h1, h2⟩ := Nat.mul_ne_zero_iff.1 hne
      exact main mP _ _ hmT (hlo' Q' (h'.mem_level.2 ((hlev' Q').2 (Or.inr rfl))))
        (h'.wt_pos Q').le hsum' hm.1 y hy h1 h2

end SmallIndexSubfactors
