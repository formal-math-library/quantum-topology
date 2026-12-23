import Canon.Lemmas.SmallIndexSubfactors.Obstructions.DepthTwo.Branches
import Canon.Lemmas.Subfactor.Gap.DimLink
import Canon.Lemmas.Subfactor.Gap.TpoLink

/-!
# The two graphs of supertransitivity one at index five

Let `L` be a standard λ-lattice of modulus `√5` with at least two vertices of depth `2`, or one
with a multiple edge. Then `L` and its dual branch alike at depth `2`: both have the graph of
`ℤ/5` (four leaves of weight `1` at depth `2`) or both that of the dihedral group of order `10`
(weights `1, √5, {2, 2}, √5, 1`). Three branches contradict the branch inequality, and two
branches with different children contradict the triple point obstruction.

## Main results

* `SmallIndexSubfactors.card_level_two_dual`: the dual has as many branches.
* `SmallIndexSubfactors.level_two_card_ne_three`: there are not three branches.
* `SmallIndexSubfactors.four_branches_shape`: the graph of `ℤ/5`.
* `SmallIndexSubfactors.two_branches_shape`: the graph of the dihedral group.
* `SmallIndexSubfactors.depth_two_pairs`: the two pairs.
-/

open LambdaLattice Subfactor.Gap

namespace SmallIndexSubfactors

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄}

/-- In a graded graph with no vertex of depth `n` there is none of larger depth. -/
theorem depth_lt_of_empty_level {V : Type*} {G : WGraph V} {d : ℝ} (h : G.IsGraded d) {n : ℕ}
    (hn : ∀ v, G.depth v ≠ n) (v : V) : G.depth v < n := by
  by_contra hlt
  rw [not_lt] at hlt
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hlt
  induction j generalizing v with
  | zero => exact hn v hj
  | succ j ih =>
    obtain ⟨u, hu, -⟩ := h.exists_parent v (by omega)
    exact ih u (by omega) (by omega)

/-- At modulus `√5`, with at least two vertices of depth `2` each has one edge down. -/
theorem adj_level_two_eq_one (hst : L.IsStandard) (hd : L.modulus = √5)
    {c : ℕ → L.PrincipalVertex} (hc : L.wgraph.IsChainOf 2 c)
    (hbr : 2 ≤ (L.wgraph.level 2).card) :
    ∀ v ∈ L.wgraph.level 2, L.wgraph.adj (c 1) v = 1 := by
  rcases level_two_cases hst hd hc with h1 | ⟨-, h1⟩ | ⟨-, h1, -⟩ | ⟨-, h1⟩
  · omega
  · exact h1
  · exact h1
  · exact fun v hv => (h1 v hv).1

/-- At modulus `√5`, when there are at least two vertices of depth `2`, the dual has as many. -/
theorem card_level_two_dual (hst : L.IsStandard) (hd : L.modulus = √5)
    {c : ℕ → L.PrincipalVertex} {c' : ℕ → L.dual.PrincipalVertex}
    (hc : L.wgraph.IsChainOf 2 c) (hc' : L.dual.wgraph.IsChainOf 2 c')
    (hbr : 2 ≤ (L.wgraph.level 2).card) :
    (L.dual.wgraph.level 2).card = (L.wgraph.level 2).card := by
  classical
  have hst' := L.dual_isStandard hst
  have hd' : L.dual.modulus = √5 := by rw [L.dual_modulus, hd]
  have h := L.isGraded_wgraph hst
  have h' := L.dual.isGraded_wgraph hst'
  have hlink := L.dimLink_wgraph_dual 2 c c' (by omega) hc hc' (L.wgraph.level 2)
    (L.dual.wgraph.level 2) (fun _ => h.mem_level) (fun _ => h'.mem_level)
  rw [Finset.sum_congr rfl fun v hv => by rw [adj_level_two_eq_one hst hd hc hbr v hv],
    Finset.sum_const, smul_eq_mul, one_pow, mul_one] at hlink
  have hbr' : 2 ≤ (L.dual.wgraph.level 2).card := by
    by_contra hlt
    rw [not_le] at hlt
    rcases (by omega : (L.dual.wgraph.level 2).card = 0 ∨ (L.dual.wgraph.level 2).card = 1)
      with h0 | h1
    · rw [Finset.card_eq_zero.1 h0, Finset.sum_empty] at hlink
      omega
    · obtain ⟨P, hP⟩ := Finset.card_eq_one.1 h1
      have hP2 : L.dual.wgraph.depth P = 2 := h'.mem_level.1 (by
        rw [hP]; exact Finset.mem_singleton_self P)
      have hone := adj_eq_one_of_level_two_subsingleton hst' hd' hc' (P := P) hP2 fun Q hQ => by
        have hQ' : Q ∈ L.dual.wgraph.level 2 := h'.mem_level.2 hQ
        rwa [hP, Finset.mem_singleton] at hQ'
      rw [hP, Finset.sum_singleton, show (2 : ℕ) - 1 = 1 from rfl, hone] at hlink
      omega
  rw [Finset.sum_congr rfl fun v hv => by rw [adj_level_two_eq_one hst' hd' hc' hbr' v hv],
    Finset.sum_const, smul_eq_mul, one_pow, mul_one] at hlink
  exact hlink.symm

/-- At modulus `√5` there are not three vertices of depth `2`. -/
theorem level_two_card_ne_three (hst : L.IsStandard) (hd : L.modulus = √5)
    {c : ℕ → L.PrincipalVertex} {c' : ℕ → L.dual.PrincipalVertex}
    (hc : L.wgraph.IsChainOf 2 c) (hc' : L.dual.wgraph.IsChainOf 2 c') :
    (L.wgraph.level 2).card ≠ 3 := by
  classical
  intro h3
  have hst' := L.dual_isStandard hst
  have hd' : L.dual.modulus = √5 := by rw [L.dual_modulus, hd]
  have h := L.isGraded_wgraph hst
  have h' := L.dual.isGraded_wgraph hst'
  have h3' := card_level_two_dual hst hd hc hc' (by omega)
  rw [h3] at h3'
  rcases level_two_cases hst hd hc with h1 | ⟨h1, -⟩ | ⟨-, hadj, x, hx, hwx, -, -⟩ | ⟨h1, -⟩ <;>
    try omega
  rcases level_two_cases hst' hd' hc' with h1 | ⟨h1, -⟩ | ⟨-, -, x', hx', -, -, hrest⟩ | ⟨h1, -⟩ <;>
    try omega
  have hR : ∀ r ∈ (L.dual.wgraph.level 2).erase x', L.dual.wgraph.depth r = 2 ∧
      L.modulus * L.dual.wgraph.wt r = L.dual.wgraph.wt (c' (2 - 1)) := fun r hr => by
    obtain ⟨hne, hr⟩ := Finset.mem_erase.1 hr
    refine ⟨h'.mem_level.1 hr, ?_⟩
    rw [(hrest r hr hne).1, mul_one, show (2 : ℕ) - 1 = 1 from rfl,
      wt_chain_one_eq_sqrt_five hst' hd' hc', hd]
  have key := branch_inequality L hst le_rfl hc hc' (P := x) (h.mem_level.1 hx)
    (by rw [show (2 : ℕ) - 1 = 1 from rfl]; exact hadj x hx) _ hR
  rw [Finset.card_erase_of_mem hx', h3', hwx, show (2 : ℕ) - 1 = 1 from rfl,
    show (2 : ℕ) - 2 = 0 from rfl, wt_chain_one_eq_sqrt_five hst hd hc, hd,
    h.eq_base _ (hc.1 0 (by omega)).1, h.wt_base, div_self (by positivity),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)] at key
  norm_num at key

/-- The graph of `ℤ/5`: with four vertices of depth `2` each has weight `1` and one edge down, and
no vertex is deeper. -/
theorem four_branches_shape (hst : L.IsStandard) (hd : L.modulus = √5)
    {c : ℕ → L.PrincipalVertex} (hc : L.wgraph.IsChainOf 2 c)
    (h4 : (L.wgraph.level 2).card = 4) :
    (∀ v : L.PrincipalVertex, v.1 = 2 → L.wgraph.adj (c 1) v = 1 ∧ L.wgraph.wt v = 1) ∧
      ∀ v : L.PrincipalVertex, v.1 < 3 := by
  have h := L.isGraded_wgraph hst
  rcases level_two_cases hst hd hc with h1 | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, hall⟩ <;> try omega
  refine ⟨fun v hv => ⟨(hall v (h.mem_level.2 hv)).1, (hall v (h.mem_level.2 hv)).2.1⟩,
    depth_lt_of_empty_level h fun v hv => ?_⟩
  obtain ⟨u, hu, hadj⟩ := h.exists_parent v (by omega)
  have hu2 : u ∈ L.wgraph.level 2 := h.mem_level.2 (by omega)
  exact hadj ((h.up_eq_zero_iff u).1 (hall u hu2).2.2 v (by omega))

/-- The graph of the dihedral group of order `10`: with two vertices of depth `2` both have
weight `2` and one edge down, both are joined by one edge to the only vertex `T` of depth `3`, of
weight `√5`, and `T` to the only vertex of depth `4`, of weight `1`; no vertex is deeper. -/
theorem two_branches_shape (hst : L.IsStandard) (hd : L.modulus = √5)
    {c : ℕ → L.PrincipalVertex} {c' : ℕ → L.dual.PrincipalVertex}
    (hc : L.wgraph.IsChainOf 2 c) (hc' : L.dual.wgraph.IsChainOf 2 c')
    (h2 : (L.wgraph.level 2).card = 2) :
    (∀ v : L.PrincipalVertex, v.1 = 2 → L.wgraph.adj (c 1) v = 1 ∧ L.wgraph.wt v = 2) ∧
      ∃ T V : L.PrincipalVertex, T.1 = 3 ∧ (∀ w : L.PrincipalVertex, w.1 = 3 → w = T) ∧
        L.wgraph.wt T = √5 ∧ (∀ v : L.PrincipalVertex, v.1 = 2 → L.wgraph.adj v T = 1) ∧
        V.1 = 4 ∧ (∀ w : L.PrincipalVertex, w.1 = 4 → w = V) ∧ L.wgraph.wt V = 1 ∧
        L.wgraph.adj T V = 1 ∧ ∀ w : L.PrincipalVertex, w.1 < 5 := by
  classical
  set G := L.wgraph with hG
  have hst' := L.dual_isStandard hst
  have hd' : L.dual.modulus = √5 := by rw [L.dual_modulus, hd]
  have h : G.IsGraded √5 := hd ▸ L.isGraded_wgraph hst
  have h' := L.dual.isGraded_wgraph hst'
  have h2' : (L.dual.wgraph.level 2).card = 2 := by
    rw [card_level_two_dual hst hd hc hc' (by rw [← hG]; omega), h2]
  obtain ⟨A, B, hAB, hl⟩ := Finset.card_eq_two.1 h2
  obtain ⟨P', Q', hPQ', hl'⟩ := Finset.card_eq_two.1 h2'
  have hlevAB : ∀ w : L.PrincipalVertex, w.1 = 2 ↔ w = A ∨ w = B := fun w => by
    change G.depth w = 2 ↔ _
    rw [← h.mem_level, hl, Finset.mem_insert, Finset.mem_singleton]
  have hlev' : ∀ w : L.dual.PrincipalVertex, w.1 = 2 ↔ w = P' ∨ w = Q' := fun w => by
    change L.dual.wgraph.depth w = 2 ↔ _
    rw [← h'.mem_level, hl', Finset.mem_insert, Finset.mem_singleton]
  -- name `P` the branch of weight at most `2`
  obtain ⟨P, Q, hPQ, hlev, hle⟩ : ∃ P Q : L.PrincipalVertex, P ≠ Q ∧
      (∀ w : L.PrincipalVertex, w.1 = 2 ↔ w = P ∨ w = Q) ∧ G.wt P ≤ 2 := by
    obtain ⟨-, -, hsum, -⟩ := wt_branch_bounds hst hd hc hAB hlevAB
    rcases le_total (G.wt A) 2 with hA | hA
    · exact ⟨A, B, hAB, hlevAB, hA⟩
    · exact ⟨B, A, hAB.symm, fun w => by rw [hlevAB, or_comm], by
        have : G.wt A + G.wt B = 4 := hsum; linarith⟩
  obtain ⟨hP, hQ, hsum, hPlo, hQlo⟩ := wt_branch_bounds hst hd hc hPQ hlev
  obtain ⟨hP', hQ', hsum', hPlo', hQlo'⟩ := wt_branch_bounds hst' hd' hc' hPQ' hlev'
  obtain ⟨T, hT, hPT, hTuniq, hwT, hT2⟩ :=
    exists_only_child hst hd hc hPQ hlev hP hsum (by linarith) hle
  have h5 : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h50 := Real.sqrt_nonneg (5 : ℝ)
  have b5 : 2236 / 1000 < √5 ∧ √5 < 2237 / 1000 := ⟨by nlinarith, by nlinarith⟩
  have hQ2 : Q.1 = 2 := (hlev Q).2 (Or.inr rfl)
  have hlevel : G.level 2 = {P, Q} := by
    ext w
    rw [h.mem_level, Finset.mem_insert, Finset.mem_singleton]
    exact hlev w
  -- the two branches share the child, by the triple point obstruction
  have hQT : G.adj Q T ≠ 0 := by
    intro h0
    obtain ⟨mP, mQ, hm1, hm2, hm3, hm4⟩ := L.tpoLink_wgraph_dual hst (by rw [hd]; linarith) 2 c c'
      le_rfl hc hc' P Q hPQ hlev hP hQ P' Q' hPQ' hlev' hP' hQ'
    have hT1 := hm1 T hT
    rw [← hG, hPT, h0, add_zero] at hT1
    -- some multiplicity has `T` and one more vertex
    have aux : ∀ (m : L.PrincipalVertex → ℕ) (w : ℝ), m T ≠ 0 → w ≤ 4 - 89 / 50 →
        (∀ u : Finset L.PrincipalVertex, (∀ y, y ∈ u ↔ G.depth y = 3) →
          √5 * w = √5 + ∑ y ∈ u, (m y : ℝ) * G.wt y) →
        ∀ y : L.PrincipalVertex, y.1 = 3 → m y ≠ 0 → y = T := by
      intro m w hmT hw hm y hy hmy
      by_contra hne
      have e := hm (G.level 3) fun _ => h.mem_level
      have hpair : (m y : ℝ) * G.wt y + (m T : ℝ) * G.wt T ≤
          ∑ z ∈ G.level 3, (m z : ℝ) * G.wt z := by
        rw [← Finset.sum_pair (f := fun z => (m z : ℝ) * G.wt z) hne]
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => by
          rw [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact h.mem_level.2 hy
          · exact h.mem_level.2 hT)
          fun z _ _ => mul_nonneg (Nat.cast_nonneg _) (h.wt_pos z).le
      have h1 : (1 : ℝ) ≤ (m y : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hmy
      have h2 : (1 : ℝ) ≤ (m T : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hmT
      have h3 := h.one_le_wt y
      nlinarith [h.wt_pos T]
    have hm2' := fun u hu => hm2 u hu
    rw [hd, show (2 : ℕ) - 1 = 1 from rfl, wt_chain_one_eq_sqrt_five hst hd hc, ← hG] at hm2'
    by_cases hmT : mP T = 0
    · have huniq := aux mQ (L.dual.wgraph.wt Q') (by omega) (by linarith) fun u hu =>
        (hm2' u hu).2
      rcases hm3 with ⟨y, hy, hne⟩ | ⟨y, hy, hne⟩
      · obtain ⟨h1, h2⟩ := Nat.mul_ne_zero_iff.1 hne
        rw [hTuniq y hy h1] at h2
        exact h2 hmT
      · obtain ⟨h1, h2⟩ := Nat.mul_ne_zero_iff.1 hne
        rw [huniq y hy h2] at h1
        exact h1 h0
    · have huniq := aux mP (L.dual.wgraph.wt P') hmT (by linarith) fun u hu => (hm2' u hu).1
      rcases hm4 with ⟨y, hy, hne⟩ | ⟨y, hy, hne⟩
      · obtain ⟨h1, h2⟩ := Nat.mul_ne_zero_iff.1 hne
        rw [hTuniq y hy h1] at h2
        omega
      · obtain ⟨h1, h2⟩ := Nat.mul_ne_zero_iff.1 hne
        rw [huniq y hy h2] at h1
        exact h1 h0
  -- so both weights are `2` and the child is alone
  have hupQ : G.up Q = √5 * (G.wt Q - 1) := up_level_two hst hd hc hQ2 hQ
  have hsingle : ∀ y : L.PrincipalVertex, y.1 = 3 → y = T ∧ G.adj Q T = 1 := by
    intro y hy
    have hmono := h.sum_adj_mul_wt_le Q {T, c 1}
    have hne1 : T ≠ c 1 := fun he => by
      have : (c 1).1 = 1 := (hc.1 1 (by omega)).1
      rw [← he] at this
      omega
    rw [Finset.sum_pair hne1, h.adj_comm Q (c 1), hQ, wt_chain_one_eq_sqrt_five hst hd hc,
      Nat.cast_one, one_mul] at hmono
    have hq1 : (1 : ℝ) ≤ (G.adj Q T : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hQT
    have hone : G.adj Q T = 1 := by
      by_contra hne
      have : (2 : ℝ) ≤ (G.adj Q T : ℝ) := by exact_mod_cast (by omega : 2 ≤ G.adj Q T)
      have h2t : 2 * G.wt T ≤ (G.adj Q T : ℝ) * G.wt T :=
        mul_le_mul_of_nonneg_right this (h.wt_pos T).le
      have hprod : 0 < √5 * (3 * G.wt P - 5) := mul_pos (by linarith) (by rw [hG]; linarith)
      rw [← hG] at *
      nlinarith
    refine ⟨?_, hone⟩
    by_contra hne
    obtain ⟨u, hu, huy⟩ := h.exists_parent y (by change y.1 ≠ 0; omega)
    have hu2 : u.1 = 2 := by have : u.1 + 1 = y.1 := hu; omega
    rcases (hlev u).1 hu2 with rfl | rfl
    · exact hne (hTuniq y hy huy)
    · have hsum2 := h.sum_le_up u {y, T} fun t ht => by
        rw [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact ⟨show _ = u.1 + 1 by rw [hu2]; exact hy, huy⟩
        · exact ⟨show _ = u.1 + 1 by rw [hu2]; exact hT, hQT⟩
      rw [Finset.sum_pair hne, hupQ, hwT] at hsum2
      have h1 := h.one_le_wt y
      have hprod : √5 * (4 - 2 * G.wt P) ≤ 2237 / 1000 * (4 - 2 * (89 / 50)) :=
        mul_le_mul b5.2.le (by linarith) (by linarith) (by norm_num)
      rw [← hG] at *
      nlinarith
  have hQT1 := (hsingle T hT).2
  have hwP : G.wt P = 2 := by
    have hup : G.up Q = G.wt T := by
      change ∑ y ∈ G.level (Q.1 + 1), (G.adj Q y : ℝ) * G.wt y = G.wt T
      rw [Finset.sum_eq_single_of_mem T (h.mem_level.2 (show T.1 = Q.1 + 1 by omega))
        fun y hy hne => absurd (hsingle y (by
          have : y.1 = Q.1 + 1 := h.mem_level.1 hy
          omega)).1 hne, hQT1, Nat.cast_one, one_mul]
    rw [hupQ, hwT] at hup
    have := mul_left_cancel₀ (by linarith : (√5 : ℝ) ≠ 0) hup
    linarith
  have hwQ : G.wt Q = 2 := by linarith
  have hwT' : G.wt T = √5 := by rw [hwT, hwP]; ring
  have hadjT : ∀ v : L.PrincipalVertex, v.1 = 2 → G.adj v T = 1 := fun v hv => by
    rcases (hlev v).1 hv with rfl | rfl
    · exact hPT
    · exact hQT1
  -- the vertex of depth four
  have hupT : G.up T = 1 := by
    have he := h.up_add_sum_level (x := T) (k := 2) hT
    rw [hlevel, Finset.sum_pair hPQ, h.adj_comm T P, h.adj_comm T Q, hPT, hQT1, hwP, hwQ, hwT',
      Nat.cast_one, one_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 5)] at he
    linarith
  obtain ⟨V, hV, hTV⟩ : ∃ V : L.PrincipalVertex, V.1 = 4 ∧ G.adj T V ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have := (h.up_eq_zero_iff T).2 fun y hy => hcon y (by
      have : y.1 = T.1 + 1 := hy
      omega)
    rw [hupT] at this
    exact one_ne_zero this
  have hpar : ∀ w : L.PrincipalVertex, w.1 = 4 → G.adj T w ≠ 0 := fun w hw => by
    obtain ⟨u, hu, huw⟩ := h.exists_parent w (by change w.1 ≠ 0; omega)
    rwa [(hsingle u (by have : u.1 + 1 = w.1 := hu; omega)).1] at huw
  have hVuniq : ∀ w : L.PrincipalVertex, w.1 = 4 → w = V := fun w hw => by
    by_contra hne
    have hs := h.sum_le_up T {w, V} fun t ht => by
      rw [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact ⟨show _ = T.1 + 1 by rw [hT]; exact hw, hpar _ hw⟩
      · exact ⟨show _ = T.1 + 1 by rw [hT]; exact hV, hTV⟩
    rw [Finset.sum_pair hne, hupT] at hs
    linarith [h.one_le_wt w, h.one_le_wt V]
  have hupT' : G.up T = (G.adj T V : ℝ) * G.wt V := by
    rw [WGraph.up]
    exact Finset.sum_eq_single_of_mem V (h.mem_level.2 (show V.1 = T.1 + 1 by omega))
      fun y hy hne => absurd (hVuniq y (by
        have : y.1 = T.1 + 1 := h.mem_level.1 hy
        omega)) hne
  have hTV1 : G.adj T V = 1 := by
    by_contra hne
    have : (2 : ℝ) ≤ (G.adj T V : ℝ) := by exact_mod_cast (by omega : 2 ≤ G.adj T V)
    nlinarith [h.one_le_wt V]
  have hwV : G.wt V = 1 := by rw [hupT, hTV1, Nat.cast_one, one_mul] at hupT'; exact hupT'.symm
  refine ⟨fun v hv => ?_, T, V, hT, fun w hw => (hsingle w hw).1, hwT', hadjT, hV, hVuniq, hwV,
    hTV1, depth_lt_of_empty_level h fun w hw => ?_⟩
  · rcases (hlev v).1 hv with rfl | rfl
    · exact ⟨hP, hwP⟩
    · exact ⟨hQ, hwQ⟩
  -- nothing at depth five
  have hupV : G.up V = 0 := by
    have he := h.up_add_sum_level (x := V) (k := 3) hV
    have hl3 : G.level 3 = {T} := by
      ext z
      rw [h.mem_level, Finset.mem_singleton]
      exact ⟨fun hz => (hsingle z hz).1, fun hz => hz ▸ hT⟩
    rw [hl3, Finset.sum_singleton, h.adj_comm, hTV1, hwT', hwV, Nat.cast_one, one_mul,
      mul_one] at he
    linarith
  obtain ⟨u, hu, huw⟩ := h.exists_parent w (by omega)
  have hu4 : u.1 = 4 := by
    have h1 : u.1 + 1 = w.1 := hu
    have h2 : w.1 = 5 := hw
    omega
  rw [hVuniq u hu4] at huw
  exact huw ((h.up_eq_zero_iff V).1 hupV w (by change w.1 = V.1 + 1; have : w.1 = 5 := hw; omega))

/-- **Supertransitivity one at index five.** A standard λ-lattice of modulus `√5` with at least
two vertices of depth `2` has either four of them, and then so has its dual, or two, and then so
has its dual; `four_branches_shape` and `two_branches_shape` give the whole graphs. -/
theorem depth_two_pairs (hst : L.IsStandard) (hd : L.modulus = √5)
    {c : ℕ → L.PrincipalVertex} {c' : ℕ → L.dual.PrincipalVertex}
    (hc : L.wgraph.IsChainOf 2 c) (hc' : L.dual.wgraph.IsChainOf 2 c')
    (hbr : 2 ≤ (L.wgraph.level 2).card) :
    ((L.wgraph.level 2).card = 4 ∧ (L.dual.wgraph.level 2).card = 4) ∨
      ((L.wgraph.level 2).card = 2 ∧ (L.dual.wgraph.level 2).card = 2) := by
  rw [card_level_two_dual hst hd hc hc' hbr]
  have h3 := level_two_card_ne_three hst hd hc hc'
  rcases level_two_cases hst hd hc with h1 | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega

/-- The principal graph of a standard λ-lattice of modulus `√5` is a chain up to depth `2`; so
`two_branches_shape` applies to the dual of such a lattice too. -/
theorem exists_isChainOf_two (hst : L.IsStandard) (hd : L.modulus = √5) :
    ∃ c, L.wgraph.IsChainOf 2 c :=
  isChain_two_wgraph_of_alg_eq_bot hst (alg_zero_one_eq_bot_of_modulus hst hd)

/-- When depth `2` has a single vertex the chain reaches depth `3`. -/
theorem isChain_three_of_level_two_card_le_one (hst : L.IsStandard) (hd : L.modulus = √5)
    {c : ℕ → L.PrincipalVertex} (hc : L.wgraph.IsChainOf 2 c)
    (hle : (L.wgraph.level 2).card ≤ 1) : L.wgraph.IsChain 3 := by
  have h := L.isGraded_wgraph hst
  have hd5 : L.wgraph.IsGraded √5 := hd ▸ h
  have hne : (L.wgraph.level 2).Nonempty := by
    by_contra hne
    have he := sum_level_two_eq_four hd5 hc
    rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty] at he
    norm_num at he
  obtain ⟨P, hP⟩ := Finset.card_eq_one.1 (le_antisymm hle (Finset.card_pos.2 hne))
  have honly : ∀ Q : L.PrincipalVertex, Q.1 = 2 → Q = P := fun Q hQ => by
    have hQ' : Q ∈ L.wgraph.level 2 := h.mem_level.2 hQ
    rwa [hP, Finset.mem_singleton] at hQ'
  have hP2 : P.1 = 2 := h.mem_level.1 (by rw [hP]; exact Finset.mem_singleton_self P)
  have hone := adj_eq_one_of_level_two_subsingleton hst hd hc hP2 honly
  refine ⟨fun k => if k < 2 then c k else P, fun k hk => ?_, fun k hk => ?_⟩
  · by_cases hk2 : k < 2
    · simp only [if_pos hk2]
      exact hc.1 k hk2
    · obtain rfl : k = 2 := by omega
      simp only [if_neg hk2]
      exact ⟨hP2, honly⟩
  · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact hc.2 0 (by omega)
    · exact hone

end SmallIndexSubfactors
