import Canon.Lemmas.LambdaLattice.WeightBound
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.DepthTwo.SingleInvertible
import Canon.Lemmas.SmallIndexSubfactors.ReducedIndex.SmallWeights
import Canon.Lemmas.SmallIndexSubfactors.ReducedIndex.WeightOneVertex
import Canon.Lemmas.Subfactor.Gap.DimLink

/-!
# Depth two up to five and a quarter

Let a standard λ-lattice with scalar `A 0 1` have squared modulus in `(4, 21 / 4]` but not `5`. A
double edge to depth `2` is too heavy, and a vertex of depth `2` has weight `1` or at least the
golden ratio, since its squared weight is a Jones value. A single weight `1` gives the dual a
projection of weight `d² / 2 - 1`, a weight only at `d² = 3 + √5`. Below five two of weight `1`
give three branches, against the branch inequality; so depth `2` has one vertex or two of weight
at least the golden ratio.

## Main results

* `SmallIndexSubfactors.modulus_sq_eq_of_single_weight_one`: one weight `1` means `d² = 3 + √5`.
* `SmallIndexSubfactors.level_two_cases_of_le`: the possible levels up to `21 / 4`.
* `SmallIndexSubfactors.level_two_cases_of_sq_mem_Ioo`: the possible levels below five.
* `SmallIndexSubfactors.level_two_card_ne_three_of_sq_mem_Ioo`: not three vertices.
-/

open LambdaLattice Subfactor.Gap

namespace SmallIndexSubfactors

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄} {c : ℕ → L.PrincipalVertex}

/-- The bounds on the modulus when its square is in `(4, 5)`. -/
theorem modulus_bounds_of_sq_mem_Ioo (h4 : 4 < L.modulus ^ 2) (h5 : L.modulus ^ 2 < 5) :
    2 < L.modulus ∧ L.modulus < 9 / 4 ∧ L.modulus < 1 + √2 := by
  have hd := L.modulus_pos
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have b2 : 7 / 5 < √2 := by nlinarith [Real.sqrt_nonneg 2]
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- With squared modulus in `(4, 5)` the algebra `A 0 1` is the scalars. -/
theorem alg_zero_one_eq_bot_of_sq_mem_Ioo (hst : L.IsStandard) (h4 : 4 < L.modulus ^ 2)
    (h5 : L.modulus ^ 2 < 5) : L.alg 0 1 = ⊥ :=
  L.alg_succ_eq_bot hst (modulus_bounds_of_sq_mem_Ioo h4 h5).1
    (modulus_bounds_of_sq_mem_Ioo h4 h5).2.2 0

/-- With `A 0 1` the scalars, depth `1` has the one vertex at the end of a chain. -/
theorem level_one_eq (hst : L.IsStandard) (hc : L.wgraph.IsChainOf 2 c) :
    L.wgraph.level 1 = {c 1} := by
  ext w
  rw [(L.isGraded_wgraph hst).mem_level, Finset.mem_singleton]
  exact ⟨(hc.1 1 (by omega)).2 w, fun hw => hw ▸ (hc.1 1 (by omega)).1⟩

/-- With `A 0 1` the scalars, so is `A 0 1` of the dual. -/
theorem alg_zero_one_dual_eq_bot (h01 : L.alg 0 1 = ⊥) : L.dual.alg 0 1 = ⊥ := by
  refine le_antisymm (fun y hy => ?_) bot_le
  have h : (y : 𝔄) ∈ L.alg 1 2 := hy
  rw [alg_succ_eq_bot_of_alg_one h01 1, StarSubalgebra.mem_bot] at h
  obtain ⟨z, hz⟩ := h
  exact StarSubalgebra.mem_bot.2 ⟨z, Subtype.ext hz⟩

/-- The weights of depth `2`, counted with edges, add up to `d² - 1`. -/
theorem sum_level_two_eq (hst : L.IsStandard) (h01 : L.alg 0 1 = ⊥)
    (hc : L.wgraph.IsChainOf 2 c) :
    ∑ w ∈ L.wgraph.level 2, (L.wgraph.adj (c 1) w : ℝ) * L.wgraph.wt w = L.modulus ^ 2 - 1 := by
  have h := L.isGraded_wgraph hst
  obtain ⟨hd0, hu0⟩ := hc.1 0 (by omega)
  have hlevel0 : L.wgraph.level 0 = {c 0} := by
    ext w
    rw [h.mem_level, Finset.mem_singleton]
    exact ⟨hu0 w, fun hw => hw ▸ hd0⟩
  have e2 := h.up_add_sum_level (x := c 1) (k := 0) (hc.1 1 (by omega)).1
  rw [hlevel0, Finset.sum_singleton, h.adj_comm, hc.2 0 (by omega), Nat.cast_one, one_mul,
    h.eq_base _ hd0, h.wt_base, wt_chain_one h01 hc] at e2
  have hup : L.wgraph.up (c 1) =
      ∑ w ∈ L.wgraph.level 2, (L.wgraph.adj (c 1) w : ℝ) * L.wgraph.wt w := by
    rw [WGraph.up, show L.wgraph.depth (c 1) + 1 = 2 from congrArg (· + 1) (hc.1 1 (by omega)).1]
  rw [← hup]
  linarith

/-- What is above a vertex of depth `2` is `d` times its weight less its edges down. -/
theorem up_eq_of_depth_two (hst : L.IsStandard) (h01 : L.alg 0 1 = ⊥)
    (hc : L.wgraph.IsChainOf 2 c) {v : L.PrincipalVertex} (hv : v.1 = 2) :
    L.wgraph.up v = L.modulus * (L.wgraph.wt v - L.wgraph.adj (c 1) v) := by
  have h := L.isGraded_wgraph hst
  have he := h.up_add_sum_level (x := v) (k := 1) hv
  rw [level_one_eq hst hc, Finset.sum_singleton, h.adj_comm, wt_chain_one h01 hc] at he
  linarith

/-- With squared modulus in `(4, 21 / 4]` but not `5` and scalar `A 0 1`, a vertex of depth `2`
has one edge down, and its weight is `1` or at least the golden ratio. -/
theorem adj_eq_one_and_wt_cases_of_le (hst : L.IsStandard) (h01 : L.alg 0 1 = ⊥)
    (h4 : 4 < L.modulus ^ 2) (h21 : L.modulus ^ 2 ≤ 21 / 4) (hne5 : L.modulus ^ 2 ≠ 5)
    (hc : L.wgraph.IsChainOf 2 c) {v : L.PrincipalVertex} (hv : v.1 = 2) :
    L.wgraph.adj (c 1) v = 1 ∧ (L.wgraph.wt v = 1 ∨ (1 + √5) / 2 ≤ L.wgraph.wt v) := by
  have hd2 : 2 < L.modulus := by nlinarith [L.modulus_pos]
  have hd23 : L.modulus < 23 / 10 := by nlinarith [L.modulus_pos]
  have h := L.isGraded_wgraph hst
  obtain ⟨u, hu, hadj⟩ := h.exists_parent v (show v.1 ≠ 0 by omega)
  rw [(hc.1 1 (by omega)).2 u (show u.1 = 1 by have : u.1 + 1 = v.1 := hu; omega)] at hadj
  have he := up_eq_of_depth_two hst h01 hc hv
  have hup0 : 0 ≤ L.wgraph.up v := by
    rcases h.up_eq_zero_or_one_le v with hup | hup
    · exact hup.ge
    · linarith
  have hle : (L.wgraph.adj (c 1) v : ℝ) * L.wgraph.wt v ≤ L.modulus ^ 2 - 1 := by
    rw [← sum_level_two_eq hst h01 hc]
    exact Finset.single_le_sum (f := fun w => (L.wgraph.adj (c 1) w : ℝ) * L.wgraph.wt w)
      (fun w _ => mul_nonneg (Nat.cast_nonneg _) (h.wt_pos w).le) (h.mem_level.2 hv)
  have hone : L.wgraph.adj (c 1) v = 1 := by
    by_contra hne
    have h2 : (2 : ℝ) ≤ (L.wgraph.adj (c 1) v : ℝ) := by
      exact_mod_cast (by omega : 2 ≤ L.wgraph.adj (c 1) v)
    rcases h.up_eq_zero_or_one_le v with hup | hup
    · -- no vertex above: the weight is the number of edges, and the squared modulus is `5`
      rw [hup, eq_comm, mul_eq_zero] at he
      have hw := he.resolve_left (by linarith)
      have hrest : ∀ w ∈ L.wgraph.level 2, w = v := fun w hw' => by
        by_contra hwv
        have hpos : ∀ y : L.PrincipalVertex, y.1 = 2 → (1 : ℝ) ≤ L.wgraph.adj (c 1) y := by
          intro y hy
          obtain ⟨t, ht, hty⟩ := h.exists_parent y (show y.1 ≠ 0 by omega)
          rw [(hc.1 1 (by omega)).2 t (show t.1 = 1 by have : t.1 + 1 = y.1 := ht; omega)] at hty
          exact_mod_cast Nat.one_le_iff_ne_zero.2 hty
        have h3 : (L.wgraph.adj (c 1) v : ℝ) * L.wgraph.wt v +
            (L.wgraph.adj (c 1) w : ℝ) * L.wgraph.wt w ≤ L.modulus ^ 2 - 1 := by
          rw [← sum_level_two_eq hst h01 hc]
          exact Finset.add_le_sum (fun y _ => mul_nonneg (Nat.cast_nonneg _) (h.wt_pos y).le)
            (h.mem_level.2 hv) hw' (Ne.symm hwv)
        nlinarith [hpos w (h.mem_level.1 hw'), h.one_le_wt w]
      have hS := sum_level_two_eq hst h01 hc
      rw [Finset.sum_eq_single_of_mem v (h.mem_level.2 hv)
        fun w hw' hwv => absurd (hrest w hw') hwv] at hS
      have h3 : L.wgraph.adj (c 1) v < 3 := by
        have : (L.wgraph.adj (c 1) v : ℝ) < 3 := by nlinarith
        exact_mod_cast this
      rw [show L.wgraph.adj (c 1) v = 2 by omega] at hw hS
      push_cast at hw hS
      apply hne5
      nlinarith
    · rw [he] at hup
      have hw : (L.wgraph.adj (c 1) v : ℝ) + 2 / 5 ≤ L.wgraph.wt v := by nlinarith
      nlinarith
  refine ⟨hone, ?_⟩
  rw [hone, Nat.cast_one] at he
  rcases h.up_eq_zero_or_one_le v with hup | hup
  · left
    rw [hup, eq_comm, mul_eq_zero] at he
    linarith [he.resolve_left (by linarith)]
  · right
    by_contra hlt
    rw [not_le] at hlt
    have h50 := Real.sqrt_nonneg (5 : ℝ)
    have hs5 : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hgap : 71 / 50 ≤ L.wgraph.wt v := by nlinarith
    rcases wt_cases_of_sq_lt_three hst v (by nlinarith) with hw | hw | hw
    · linarith
    · have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    · linarith

/-- With squared modulus in `(4, 5)` a vertex of depth `2` has one edge down, and its weight is
`1` or at least the golden ratio. -/
theorem adj_eq_one_and_wt_cases (hst : L.IsStandard) (h4 : 4 < L.modulus ^ 2)
    (h5 : L.modulus ^ 2 < 5) (hc : L.wgraph.IsChainOf 2 c) {v : L.PrincipalVertex}
    (hv : v.1 = 2) :
    L.wgraph.adj (c 1) v = 1 ∧ (L.wgraph.wt v = 1 ∨ (1 + √5) / 2 ≤ L.wgraph.wt v) :=
  adj_eq_one_and_wt_cases_of_le hst (alg_zero_one_eq_bot_of_sq_mem_Ioo hst h4 h5) h4 (by linarith)
    h5.ne hc hv

/-- With squared modulus in `(4, 21 / 4]` but not `5` and scalar `A 0 1`, exactly one vertex of
weight `1` at depth `2` puts the squared modulus at `3 + √5`. -/
theorem modulus_sq_eq_of_single_weight_one (hst : L.IsStandard) (h01 : L.alg 0 1 = ⊥)
    (h4 : 4 < L.modulus ^ 2) (h21 : L.modulus ^ 2 ≤ 21 / 4) (hne5 : L.modulus ^ 2 ≠ 5)
    (hc : L.wgraph.IsChainOf 2 c) {P : L.PrincipalVertex} (hP : P.1 = 2)
    (hwP : L.wgraph.wt P = 1)
    (huniq : ∀ Q : L.PrincipalVertex, Q.1 = 2 → L.wgraph.wt Q = 1 → Q = P) :
    L.modulus ^ 2 = 3 + √5 := by
  obtain ⟨g, hgd, hgp, hg0, htg⟩ := exists_dual_projection_of_single_weight_one hst
    (by linarith) h01 hc hP hwP (adj_eq_one_and_wt_cases_of_le hst h01 h4 h21 hne5 hc hP).1 huniq
  have hst' := L.dual_isStandard hst
  set M := L.dual with hM
  have hMd : M.modulus = L.modulus := L.dual_modulus
  have hW : M.modulus ^ 2 * (M.tr g).re = L.modulus ^ 2 / 2 - 1 := by
    rw [htg, Complex.ofReal_re, hMd, mul_sub, inv_pow,
      mul_inv_cancel₀ (pow_ne_zero 2 L.modulus_pos.ne')]
    ring
  -- the projection is minimal, so it is `e 1` or a vertex of weight `d² / 2 - 1 < 2`
  have := M.alg_finite 0 2
  obtain ⟨r, hr, hgr⟩ := M.exists_isMinimalProjection_mul_eq _ hgd hgp hg0
  have hgeq : g = r := by
    by_contra hne
    have h1 := hst'.one_le_modulus_pow_mul_tr hr.1 hr.2.1 hr.2.2.1
    have h2 := hst'.one_le_modulus_pow_mul_tr (k := 2) (sub_mem hgd hr.1)
      (hr.2.1.sub_of_mul_eq_right hgp hgr) (sub_ne_zero.2 hne)
    rw [map_sub, Complex.sub_re, mul_sub, hW] at h2
    nlinarith
  subst hgeq
  by_cases hI : g ∈ M.basicIdeal 2
  · obtain ⟨r₀, hr₀, hv⟩ := M.exists_projectionEquiv_mul_e 0 hr hI
    rw [M.eq_one_of_isMinimalProjection_alg_zero_zero hr₀, one_mul] at hv
    rw [hv.tr_eq M, M.tr_e le_rfl, M.inv_modulus_sq_eq_ofReal, Complex.ofReal_re, inv_pow,
      mul_inv_cancel₀ (pow_ne_zero 2 M.modulus_pos.ne')] at hW
    linarith
  · obtain ⟨w, hw, hgw⟩ := M.exists_vertex_projectionEquiv hr hI
    have hwt : M.wgraph.wt w = L.modulus ^ 2 / 2 - 1 := by
      change M.modulus ^ w.1 * (M.tr w.2.out.1).re = _
      rw [← hW, hgw.tr_eq M]
      exact congrArg (fun k => M.modulus ^ k * _) hw
    obtain ⟨c', hc'⟩ := isChain_two_wgraph_of_alg_eq_bot hst' (alg_zero_one_dual_eq_bot h01)
    have hs5 : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hlt : M.wgraph.wt w ^ 2 < 3 := by rw [hwt]; nlinarith
    rcases (adj_eq_one_and_wt_cases_of_le hst' (alg_zero_one_dual_eq_bot h01)
      (by rw [hMd]; exact h4) (by rw [hMd]; exact h21) (by rw [hMd]; exact hne5) hc' hw).2
      with h | h
    · rw [hwt] at h
      linarith
    · rcases wt_cases_of_sq_lt_three hst' w hlt with h' | h' | h' <;> rw [h'] at h hwt
      · nlinarith [Real.sqrt_nonneg 5]
      · nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2,
          Real.sqrt_nonneg 5]
      · linarith

/-- With squared modulus in `(4, 21 / 4]` but not `5` and scalar `A 0 1`, depth `2` has one vertex,
two of weight at least the golden ratio, or three of which all but one have weight `1`, unless
the squared modulus is `3 + √5`. -/
theorem level_two_cases_of_le (hst : L.IsStandard) (h01 : L.alg 0 1 = ⊥)
    (h4 : 4 < L.modulus ^ 2) (h21 : L.modulus ^ 2 ≤ 21 / 4) (hne5 : L.modulus ^ 2 ≠ 5)
    (hc : L.wgraph.IsChainOf 2 c) :
    L.modulus ^ 2 = 3 + √5 ∨ (L.wgraph.level 2).card = 1 ∨
      ((L.wgraph.level 2).card = 2 ∧ ∀ v ∈ L.wgraph.level 2, (1 + √5) / 2 ≤ L.wgraph.wt v) ∨
      ((L.wgraph.level 2).card = 3 ∧ ∃ x ∈ L.wgraph.level 2, (1 + √5) / 2 ≤ L.wgraph.wt x ∧
        ∀ v ∈ L.wgraph.level 2, v ≠ x → L.wgraph.wt v = 1) := by
  classical
  set G := L.wgraph
  have h := L.isGraded_wgraph hst
  have hS : ∑ w ∈ G.level 2, G.wt w = L.modulus ^ 2 - 1 := by
    rw [← sum_level_two_eq hst h01 hc]
    exact Finset.sum_congr rfl fun w hw => by
      rw [(adj_eq_one_and_wt_cases_of_le hst h01 h4 h21 hne5 hc (h.mem_level.1 hw)).1,
        Nat.cast_one, one_mul]
  set T := (G.level 2).filter fun w => G.wt w ≠ 1 with hT
  set U := (G.level 2).filter fun w => ¬G.wt w ≠ 1 with hU
  have hcard : T.card + U.card = (G.level 2).card := Finset.card_filter_add_card_filter_not _
  have hbig : ∀ w ∈ T, (1 + √5) / 2 ≤ G.wt w := fun w hw => by
    rw [hT, Finset.mem_filter] at hw
    exact (adj_eq_one_and_wt_cases_of_le hst h01 h4 h21 hne5 hc
      (h.mem_level.1 hw.1)).2.resolve_left hw.2
  have hU1 : ∀ w ∈ U, G.wt w = 1 := fun w hw => not_not.1 (Finset.mem_filter.1 hw).2
  have hsplit : ∑ w ∈ T, G.wt w + (U.card : ℝ) = L.modulus ^ 2 - 1 := by
    have e : ∑ w ∈ U, G.wt w = (U.card : ℝ) := by
      rw [Finset.sum_congr rfl hU1, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [← e, hT, hU, Finset.sum_filter_add_sum_filter_not, hS]
  have hTle : (T.card : ℝ) * ((1 + √5) / 2) ≤ ∑ w ∈ T, G.wt w := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hbig
  have hs5 : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hg : 8 / 5 < (1 + √5) / 2 := by nlinarith [Real.sqrt_nonneg 5]
  have hTU : (T.card : ℝ) * (8 / 5) + (U.card : ℝ) ≤ 17 / 4 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) T.card]
  have hTU' : T.card * 32 + U.card * 20 ≤ 85 := by
    exact_mod_cast (by linarith : (T.card : ℝ) * 32 + (U.card : ℝ) * 20 ≤ 85)
  -- the weights `1` alone do not make up the level, and exactly one puts the modulus at `3 + √5`
  have hTne : T.card ≠ 0 := fun h0 => by
    rw [Finset.card_eq_zero.1 h0, Finset.sum_empty, zero_add] at hsplit
    rcases (by omega : U.card ≤ 3 ∨ U.card = 4) with hu | hu
    · have : (U.card : ℝ) ≤ 3 := by exact_mod_cast hu
      linarith
    · rw [hu] at hsplit
      exact hne5 (by push_cast at hsplit; linarith)
  by_cases hU1' : U.card = 1
  · obtain ⟨P, hP⟩ := Finset.card_eq_one.1 hU1'
    have hPU : P ∈ U := hP ▸ Finset.mem_singleton_self P
    refine Or.inl (modulus_sq_eq_of_single_weight_one hst h01 h4 h21 hne5 hc
      (h.mem_level.1 (Finset.mem_filter.1 hPU).1) (hU1 P hPU) fun Q hQ hQ1 => ?_)
    have : Q ∈ U := Finset.mem_filter.2 ⟨h.mem_level.2 hQ, not_not.2 hQ1⟩
    rwa [hP, Finset.mem_singleton] at this
  right
  rcases (by omega : T.card = 1 ∧ U.card = 0 ∨ T.card = 2 ∧ U.card = 0 ∨
      T.card = 1 ∧ U.card = 2) with ⟨ht, hu⟩ | ⟨ht, hu⟩ | ⟨ht, hu⟩
  · exact Or.inl (by omega)
  · refine Or.inr (Or.inl ⟨by omega, fun v hv => hbig v (Finset.mem_filter.2 ⟨hv, fun h1 => ?_⟩)⟩)
    exact Finset.eq_empty_iff_forall_notMem.1 (Finset.card_eq_zero.1 hu) v
      (Finset.mem_filter.2 ⟨hv, not_not.2 h1⟩)
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.1 ht
    have hxT : x ∈ T := hx ▸ Finset.mem_singleton_self x
    refine Or.inr (Or.inr
      ⟨by omega, x, (Finset.mem_filter.1 hxT).1, hbig x hxT, fun v hv hvx => ?_⟩)
    by_contra hne
    have : v ∈ T := Finset.mem_filter.2 ⟨hv, hne⟩
    rw [hx, Finset.mem_singleton] at this
    exact hvx this

/-- With squared modulus in `(4, 5)` depth `2` has one vertex, two of weight at least the golden
ratio, or three of which all but one have weight `1`. -/
theorem level_two_cases_of_sq_mem_Ioo (hst : L.IsStandard) (h4 : 4 < L.modulus ^ 2)
    (h5 : L.modulus ^ 2 < 5) (hc : L.wgraph.IsChainOf 2 c) :
    (L.wgraph.level 2).card = 1 ∨
      ((L.wgraph.level 2).card = 2 ∧ ∀ v ∈ L.wgraph.level 2, (1 + √5) / 2 ≤ L.wgraph.wt v) ∨
      ((L.wgraph.level 2).card = 3 ∧ ∃ x ∈ L.wgraph.level 2, (1 + √5) / 2 ≤ L.wgraph.wt x ∧
        ∀ v ∈ L.wgraph.level 2, v ≠ x → L.wgraph.wt v = 1) :=
  (level_two_cases_of_le hst (alg_zero_one_eq_bot_of_sq_mem_Ioo hst h4 h5) h4 (by linarith) h5.ne
    hc).resolve_left fun h => by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]

/-- With squared modulus in `(4, 5)` the dual has as many vertices of depth `2`. -/
theorem card_level_two_dual_eq (hst : L.IsStandard) (h4 : 4 < L.modulus ^ 2)
    (h5 : L.modulus ^ 2 < 5) {c' : ℕ → L.dual.PrincipalVertex} (hc : L.wgraph.IsChainOf 2 c)
    (hc' : L.dual.wgraph.IsChainOf 2 c') :
    (L.dual.wgraph.level 2).card = (L.wgraph.level 2).card := by
  have hst' := L.dual_isStandard hst
  have hlink := L.dimLink_wgraph_dual 2 c c' (by omega) hc hc' (L.wgraph.level 2)
    (L.dual.wgraph.level 2) (fun _ => (L.isGraded_wgraph hst).mem_level)
    (fun _ => (L.dual.isGraded_wgraph hst').mem_level)
  have h1 : ∀ v ∈ L.wgraph.level 2, L.wgraph.adj (c 1) v ^ 2 = 1 := fun v hv => by
    rw [(adj_eq_one_and_wt_cases hst h4 h5 hc ((L.isGraded_wgraph hst).mem_level.1 hv)).1, one_pow]
  have h2 : ∀ v ∈ L.dual.wgraph.level 2, L.dual.wgraph.adj (c' 1) v ^ 2 = 1 := fun v hv => by
    rw [(adj_eq_one_and_wt_cases hst' (by rw [L.dual_modulus]; exact h4)
      (by rw [L.dual_modulus]; exact h5) hc'
      ((L.dual.isGraded_wgraph hst').mem_level.1 hv)).1, one_pow]
  rw [show (2 : ℕ) - 1 = 1 from rfl, Finset.sum_congr rfl h1, Finset.sum_congr rfl h2,
    Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hlink
  exact hlink.symm

/-- With squared modulus in `(4, 5)` there are not three vertices of depth `2`. -/
theorem level_two_card_ne_three_of_sq_mem_Ioo (hst : L.IsStandard) (h4 : 4 < L.modulus ^ 2)
    (h5 : L.modulus ^ 2 < 5) {c' : ℕ → L.dual.PrincipalVertex} (hc : L.wgraph.IsChainOf 2 c)
    (hc' : L.dual.wgraph.IsChainOf 2 c') : (L.wgraph.level 2).card ≠ 3 := by
  classical
  intro h3
  have h := L.isGraded_wgraph hst
  have hst' := L.dual_isStandard hst
  have h' := L.dual.isGraded_wgraph hst'
  have h4' : 4 < L.dual.modulus ^ 2 := by rw [L.dual_modulus]; exact h4
  have h5' : L.dual.modulus ^ 2 < 5 := by rw [L.dual_modulus]; exact h5
  have h3' := card_level_two_dual_eq hst h4 h5 hc hc'
  rcases level_two_cases_of_sq_mem_Ioo hst h4 h5 hc with h1 | ⟨h1, -⟩ | ⟨-, x, hx, hxw, hrest⟩ <;>
    try omega
  rcases level_two_cases_of_sq_mem_Ioo hst' h4' h5' hc' with
      h1 | ⟨h1, -⟩ | ⟨-, x', hx', -, hrest'⟩ <;>
    try omega
  have h01 := alg_zero_one_eq_bot_of_sq_mem_Ioo hst h4 h5
  have hc'1 : L.dual.wgraph.wt (c' 1) = L.modulus := by
    rw [wt_chain_one (alg_zero_one_eq_bot_of_sq_mem_Ioo hst' h4' h5') hc', L.dual_modulus]
  have key := branch_inequality L hst le_rfl hc hc' (P := x) (h.mem_level.1 hx)
    (adj_eq_one_and_wt_cases hst h4 h5 hc (h.mem_level.1 hx)).1
    ((L.dual.wgraph.level 2).erase x') fun r hr => by
      obtain ⟨hne, hr⟩ := Finset.mem_erase.1 hr
      exact ⟨h'.mem_level.1 hr, by rw [hrest' r hr hne, mul_one, show (2 : ℕ) - 1 = 1 from rfl,
        hc'1]⟩
  have hS := sum_level_two_eq hst h01 hc
  rw [← Finset.add_sum_erase _ _ hx, (adj_eq_one_and_wt_cases hst h4 h5 hc (h.mem_level.1 hx)).1,
    Finset.sum_congr rfl fun v hv => by
      rw [(adj_eq_one_and_wt_cases hst h4 h5 hc (h.mem_level.1 (Finset.mem_erase.1 hv).2)).1,
        hrest v (Finset.mem_erase.1 hv).2 (Finset.mem_erase.1 hv).1],
    Finset.sum_const, Finset.card_erase_of_mem hx, h3, nsmul_eq_mul] at hS
  rw [Finset.card_erase_of_mem hx', h3', h3, show (2 : ℕ) - 1 = 1 from rfl,
    show (2 : ℕ) - 2 = 0 from rfl, wt_chain_one h01 hc, h.eq_base _ (hc.1 0 (by omega)).1,
    h.wt_base, div_self L.modulus_pos.ne'] at key
  norm_num at key hS
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]

end SmallIndexSubfactors
