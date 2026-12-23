import Canon.Lemmas.SmallIndexSubfactors.Obstructions.DepthTwo.DoubleEdge
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.DepthTwo.SingleInvertible
import Canon.Lemmas.SmallIndexSubfactors.ReducedIndex.LevelTwoFive

/-!
# The branches at depth two at index five

At modulus `√5`, a vertex of depth `2` that is the only one has one edge down, and when there are
two, neither has weight below `89 / 50`: one of weight `1` would be a single invertible vertex,
and a small one would need a child whose weight is no Jones value. A branch of weight at most `2`
has a single child.

## Main results

* `SmallIndexSubfactors.adj_eq_one_of_level_two_subsingleton`: no lone double edge.
* `SmallIndexSubfactors.exists_only_child`: the child of a branch of weight at most `2`.
* `SmallIndexSubfactors.wt_branch_bounds`: the weights of two branches.
-/

open LambdaLattice Subfactor.Gap

namespace SmallIndexSubfactors

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄}

/-- In a standard λ-lattice of modulus `√5` the algebra `A 0 1` is the scalars. -/
theorem alg_zero_one_eq_bot_of_modulus (hst : L.IsStandard) (hd : L.modulus = √5) :
    L.alg 0 1 = ⊥ := by
  have h5 : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have b2 : 14 / 10 < √2 := by nlinarith [Real.sqrt_nonneg 2]
  exact L.alg_succ_eq_bot hst (by rw [hd]; nlinarith [Real.sqrt_nonneg 5])
    (by rw [hd]; nlinarith [Real.sqrt_nonneg 5]) 0

/-- The weight at the end of a chain up to depth `2` at modulus `√5`. -/
theorem wt_chain_one_eq_sqrt_five (hst : L.IsStandard) (hd : L.modulus = √5)
    {c : ℕ → L.PrincipalVertex} (hc : L.wgraph.IsChainOf 2 c) : L.wgraph.wt (c 1) = √5 := by
  rw [wt_chain_one (alg_zero_one_eq_bot_of_modulus hst hd) hc, hd]

/-- At modulus `√5`, if depth `2` has a single vertex it is joined to the chain by one edge. -/
theorem adj_eq_one_of_level_two_subsingleton (hst : L.IsStandard) (hd : L.modulus = √5)
    {c : ℕ → L.PrincipalVertex} (hc : L.wgraph.IsChainOf 2 c) {P : L.PrincipalVertex}
    (hP : P.1 = 2) (honly : ∀ Q : L.PrincipalVertex, Q.1 = 2 → Q = P) :
    L.wgraph.adj (c 1) P = 1 := by
  by_contra hne
  have h := L.isGraded_wgraph hst
  obtain ⟨hm, ⟨hup, hle, hw⟩ | ⟨-, h1, -⟩⟩ := level_two_vertex_cases hst hd hc (v := P) hP
  · have h2 : L.wgraph.adj (c 1) P = 2 := by omega
    refine false_of_double_edge hst hP honly (by rw [hw, h2]; norm_num) fun Q hQ => ?_
    obtain ⟨u, hu, hadj⟩ := h.exists_parent Q (show Q.1 ≠ 0 by omega)
    have hu2 : u.1 = 2 := by have : u.1 + 1 = Q.1 := hu; omega
    rw [honly u hu2] at hadj
    exact hadj ((h.up_eq_zero_iff P).1 hup Q (show Q.1 = P.1 + 1 by omega))
  · exact hne h1

/-- The weights one level above a branch of weight `a` of depth `2` add up to `√5 (a - 1)`. -/
theorem up_level_two (hst : L.IsStandard) (hd : L.modulus = √5)
    {c : ℕ → L.PrincipalVertex} (hc : L.wgraph.IsChainOf 2 c) {P : L.PrincipalVertex}
    (hP : P.1 = 2) (hadj : L.wgraph.adj (c 1) P = 1) :
    L.wgraph.up P = √5 * (L.wgraph.wt P - 1) := by
  have h := L.isGraded_wgraph hst
  have he := h.up_add_sum_level (x := P) (k := 1) hP
  have hlevel1 : L.wgraph.level 1 = {c 1} := by
    ext w
    rw [h.mem_level, Finset.mem_singleton]
    exact ⟨(hc.1 1 (by omega)).2 w, fun hw => hw ▸ (hc.1 1 (by omega)).1⟩
  rw [hlevel1, Finset.sum_singleton, h.adj_comm, hadj, wt_chain_one_eq_sqrt_five hst hd hc, hd,
    Nat.cast_one, one_mul] at he
  linarith

/-- At modulus `√5`, a branch `P` of weight in `[8 / 5, 2]` beside a branch `Q` has a single
child, of weight `√5 (wt P - 1) ≥ √2`, joined to it by one edge. -/
theorem exists_only_child (hst : L.IsStandard) (hd : L.modulus = √5)
    {c : ℕ → L.PrincipalVertex} (hc : L.wgraph.IsChainOf 2 c) {P Q : L.PrincipalVertex}
    (hPQ : P ≠ Q) (hlev : ∀ w : L.PrincipalVertex, w.1 = 2 ↔ w = P ∨ w = Q)
    (hadj : L.wgraph.adj (c 1) P = 1) (hsum : L.wgraph.wt P + L.wgraph.wt Q = 4)
    (hlo : 8 / 5 ≤ L.wgraph.wt P) (hhi : L.wgraph.wt P ≤ 2) :
    ∃ T : L.PrincipalVertex, T.1 = 3 ∧ L.wgraph.adj P T = 1 ∧
      (∀ y : L.PrincipalVertex, y.1 = 3 → L.wgraph.adj P y ≠ 0 → y = T) ∧
      L.wgraph.wt T = √5 * (L.wgraph.wt P - 1) ∧ √2 ≤ L.wgraph.wt T := by
  classical
  set G := L.wgraph with hG
  have h : G.IsGraded √5 := hd ▸ L.isGraded_wgraph hst
  have h5 : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h50 := Real.sqrt_nonneg (5 : ℝ)
  have hs5 : 2 < √5 ∧ √5 < 9 / 4 := ⟨by nlinarith, by nlinarith⟩
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h20 := Real.sqrt_nonneg (2 : ℝ)
  have hs2 : 7 / 5 < √2 := by nlinarith
  have hP : P.1 = 2 := (hlev P).2 (Or.inl rfl)
  have hup : G.up P = √5 * (G.wt P - 1) := up_level_two hst hd hc hP hadj
  -- no child has weight one
  have hbig : ∀ y : L.PrincipalVertex, y.1 = 3 → G.adj P y ≠ 0 → √2 ≤ G.wt y := by
    intro y hy hPy
    refine (wt_eq_one_or_sqrt_two_le hst y).resolve_left fun hy1 => ?_
    have he := h.up_add_sum_level (x := y) (k := 2) hy
    have hl : G.level 2 = {P, Q} := by
      ext w
      rw [h.mem_level, Finset.mem_insert, Finset.mem_singleton]
      exact hlev w
    rw [hl, Finset.sum_pair hPQ, hy1, mul_one, h.adj_comm y P, h.adj_comm y Q] at he
    have hp1 : (1 : ℝ) ≤ (G.adj P y : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hPy
    rcases h.up_eq_zero_or_one_le y with h0 | h0
    · by_cases hQy : G.adj Q y = 0
      · rw [h0, zero_add, hQy, Nat.cast_zero, zero_mul, add_zero] at he
        by_cases hone : G.adj P y = 1
        · rw [hone, Nat.cast_one, one_mul] at he
          linarith
        · have : (2 : ℝ) ≤ (G.adj P y : ℝ) := by exact_mod_cast (by omega : 2 ≤ G.adj P y)
          nlinarith
      · have : (1 : ℝ) ≤ (G.adj Q y : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hQy
        nlinarith [h.wt_pos Q]
    · nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (G.adj Q y)) (h.wt_pos Q).le]
  -- hence there is at most one child
  obtain ⟨T, hT, hPT⟩ : ∃ T : L.PrincipalVertex, T.1 = 3 ∧ G.adj P T ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h0 : G.up P = 0 := (h.up_eq_zero_iff P).2 fun y hy =>
      hcon y (show y.1 = 3 by have : y.1 = P.1 + 1 := hy; omega)
    rw [hup] at h0
    nlinarith
  have hle : G.up P ≤ √5 := by rw [hup]; nlinarith
  have huniq : ∀ y : L.PrincipalVertex, y.1 = 3 → G.adj P y ≠ 0 → y = T := fun y hy hPy => by
    by_contra hne
    have hpair := h.sum_le_up P {y, T} fun t ht => by
      rw [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact ⟨show _ = P.1 + 1 by rw [hP]; exact hy, hPy⟩
      · exact ⟨show _ = P.1 + 1 by rw [hP]; exact hT, hPT⟩
    rw [Finset.sum_pair hne] at hpair
    linarith [hbig y hy hPy, hbig T hT hPT]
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
    nlinarith [hbig T hT hPT]
  refine ⟨T, hT, hone, huniq, ?_, hbig T hT hPT⟩
  rw [← hup, hsingle, hone, Nat.cast_one, one_mul]

/-- At modulus `√5`, two vertices of depth `2` have one edge down each, weights adding up to `4`,
and both weights at least `89 / 50`. -/
theorem wt_branch_bounds (hst : L.IsStandard) (hd : L.modulus = √5)
    {c : ℕ → L.PrincipalVertex} (hc : L.wgraph.IsChainOf 2 c) {P Q : L.PrincipalVertex}
    (hPQ : P ≠ Q) (hlev : ∀ w : L.PrincipalVertex, w.1 = 2 ↔ w = P ∨ w = Q) :
    L.wgraph.adj (c 1) P = 1 ∧ L.wgraph.adj (c 1) Q = 1 ∧
      L.wgraph.wt P + L.wgraph.wt Q = 4 ∧ 89 / 50 ≤ L.wgraph.wt P ∧ 89 / 50 ≤ L.wgraph.wt Q := by
  classical
  set G := L.wgraph with hG
  have h : G.IsGraded √5 := hd ▸ L.isGraded_wgraph hst
  have hl : G.level 2 = {P, Q} := by
    ext w
    rw [h.mem_level, Finset.mem_insert, Finset.mem_singleton]
    exact hlev w
  have hadj : ∀ v ∈ G.level 2, G.adj (c 1) v = 1 := by
    have hc2 : (G.level 2).card = 2 := by rw [hl, Finset.card_pair hPQ]
    rcases level_two_cases hst hd hc with h1 | ⟨-, h1⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [hc2] at h1; omega
    · exact h1
    · rw [hc2] at h1; omega
    · rw [hc2] at h1; omega
  have hP : G.adj (c 1) P = 1 := hadj P (h.mem_level.2 ((hlev P).2 (Or.inl rfl)))
  have hQ : G.adj (c 1) Q = 1 := hadj Q (h.mem_level.2 ((hlev Q).2 (Or.inr rfl)))
  have hsum : G.wt P + G.wt Q = 4 := by
    have he := sum_level_two_eq_four h hc
    rwa [hl, Finset.sum_pair hPQ, hP, hQ, Nat.cast_one, one_mul, one_mul] at he
  -- the weight one is excluded, and small weights with it
  have key : ∀ A B : L.PrincipalVertex, A ≠ B →
      (∀ w : L.PrincipalVertex, w.1 = 2 ↔ w = A ∨ w = B) → G.adj (c 1) A = 1 →
      G.wt A + G.wt B = 4 → 89 / 50 ≤ G.wt A := by
    intro A B hAB hlev' hA hsum'
    have hA2 : A.1 = 2 := (hlev' A).2 (Or.inl rfl)
    have h5 : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have h50 := Real.sqrt_nonneg (5 : ℝ)
    have hA1 : G.wt A ≠ 1 := fun h1 => by
      refine false_of_single_weight_one hst (by rw [hd, h5]) (alg_zero_one_eq_bot_of_modulus hst hd)
        hc hA2 h1 hA fun R hR hR1 => ?_
      rcases (hlev' R).1 hR with rfl | rfl
      · rfl
      · exfalso
        linarith
    by_contra hlt
    rw [not_le] at hlt
    have hgold : (1 + √5) / 2 ≤ G.wt A := by
      obtain ⟨-, ⟨-, -, hw⟩ | ⟨-, -, hge⟩⟩ := level_two_vertex_cases hst hd hc (v := A) hA2
      · rw [hA, Nat.cast_one] at hw
        exact absurd hw hA1
      · exact hge
    have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    obtain ⟨T, -, -, -, hT, hT2⟩ :=
      exists_only_child hst hd hc hAB hlev' hA hsum' (by nlinarith) (by linarith)
    rcases wt_cases_of_lt hst A hlt with hw | hw | hw | hw
    · exact hA1 hw
    · nlinarith [Real.sqrt_nonneg 2]
    · rw [hw] at hT
      have b2 : 14 / 10 < √2 := by nlinarith [Real.sqrt_nonneg 2]
      have b5 : 22 / 10 < √5 := by nlinarith
      nlinarith
    · rw [hw] at hT
      have h30 := Real.sqrt_nonneg (3 : ℝ)
      have b5 : 2236 / 1000 < √5 ∧ √5 < 2237 / 1000 := ⟨by nlinarith, by nlinarith⟩
      have b3 : 1732 / 1000 < √3 ∧ √3 < 17321 / 10000 := ⟨by nlinarith, by nlinarith⟩
      have bt : 1636 / 1000 < L.wgraph.wt T ∧ L.wgraph.wt T < 1639 / 1000 :=
        ⟨by rw [hT]; nlinarith, by rw [hT]; nlinarith⟩
      rcases wt_cases_of_sq_lt_three hst T (by nlinarith) with ht | ht | ht
      · linarith
      · nlinarith
      · linarith
  refine ⟨hP, hQ, hsum, key P Q hPQ hlev hP hsum,
    key Q P hPQ.symm (fun w => by rw [hlev, or_comm]) hQ (by linarith)⟩

end SmallIndexSubfactors
