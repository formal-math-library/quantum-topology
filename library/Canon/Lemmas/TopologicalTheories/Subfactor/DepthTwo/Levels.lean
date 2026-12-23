import Canon.Lemmas.SmallIndexSubfactors.Obstructions.DepthTwo.BelowFiveLevel
import Canon.Lemmas.SmallIndexSubfactors.Duality.DoubleDual

/-!
# Depth two between five and five and a quarter

Let a standard λ-lattice with scalar `A 0 1` have squared modulus in `(5, 21 / 4]`. Depth `2` of
its principal graph has a single vertex, or exactly one vertex of weight `1`, which puts the
squared modulus at `3 + √5`, or two vertices of weight at least the golden ratio. Two vertices of
weight `1` beside a third contradict the branch inequality. Outside the first case the lattice or
its dual has a single vertex of weight `1`, or both have two heavy branches.

## Main definitions

* `FarTopology.Subfactor.HasSingleInvertible`: exactly one vertex of depth two has weight `1`.
* `FarTopology.Subfactor.HasHeavyPair`: depth two has two vertices, both of weight at least the
  golden ratio.

## Main results

* `FarTopology.Subfactor.exists_dual_wt_eq_of_single`: the dual of the first has a vertex of
  weight `d ^ 2 / 2 - 1`.
* `FarTopology.Subfactor.card_one_or_single_or_heavyPair`: the cases.
-/

open LambdaLattice SmallIndexSubfactors

namespace FarTopology.Subfactor

open _root_.Subfactor.Gap

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄} {c : ℕ → L.PrincipalVertex}

/-- Exactly one vertex of depth `2` has weight `1`. -/
def HasSingleInvertible (L : LambdaLattice 𝔄) : Prop :=
  ∃ P : L.PrincipalVertex, P.1 = 2 ∧ L.wgraph.wt P = 1 ∧
    ∀ Q : L.PrincipalVertex, Q.1 = 2 → L.wgraph.wt Q = 1 → Q = P

/-- Depth `2` consists of two vertices of weight at least the golden ratio. -/
def HasHeavyPair (L : LambdaLattice 𝔄) : Prop :=
  (L.wgraph.level 2).card = 2 ∧ ∀ v ∈ L.wgraph.level 2, (1 + √5) / 2 ≤ L.wgraph.wt v

/-- Bounds on a modulus whose square lies in `(5, 21 / 4]`. -/
theorem modulus_bounds (h5 : 5 < L.modulus ^ 2) (h21 : L.modulus ^ 2 ≤ 21 / 4) :
    2236 / 1000 < L.modulus ∧ L.modulus < 2292 / 1000 ∧ L.modulus < 1 + √2 := by
  have hd := L.modulus_pos
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have b2 : 7 / 5 < √2 := by nlinarith [Real.sqrt_nonneg 2]
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- Every edge to depth `2` is simple. -/
theorem adj_level_two_eq_one (hst : L.IsStandard) (h01 : L.alg 0 1 = ⊥)
    (h5 : 5 < L.modulus ^ 2) (h21 : L.modulus ^ 2 ≤ 21 / 4) (hc : L.wgraph.IsChainOf 2 c)
    {v : L.PrincipalVertex} (hv : v.1 = 2) : L.wgraph.adj (c 1) v = 1 :=
  (adj_eq_one_and_wt_cases_of_le hst h01 (by linarith) h21 h5.ne' hc hv).1

/-- The weights of depth `2` add up to `d ^ 2 - 1`. -/
theorem sum_wt_level_two (hst : L.IsStandard) (h01 : L.alg 0 1 = ⊥) (h5 : 5 < L.modulus ^ 2)
    (h21 : L.modulus ^ 2 ≤ 21 / 4) (hc : L.wgraph.IsChainOf 2 c) :
    ∑ w ∈ L.wgraph.level 2, L.wgraph.wt w = L.modulus ^ 2 - 1 := by
  rw [← sum_level_two_eq hst h01 hc]
  exact Finset.sum_congr rfl fun w hw => by
    rw [adj_level_two_eq_one hst h01 h5 h21 hc ((L.isGraded_wgraph hst).mem_level.1 hw),
      Nat.cast_one, one_mul]

/-- The dual has as many vertices of depth `2`. -/
theorem card_dual_level_two_eq (hst : L.IsStandard) (h01 : L.alg 0 1 = ⊥)
    (h5 : 5 < L.modulus ^ 2) (h21 : L.modulus ^ 2 ≤ 21 / 4) (hc : L.wgraph.IsChainOf 2 c)
    {c' : ℕ → L.dual.PrincipalVertex} (hc' : L.dual.wgraph.IsChainOf 2 c') :
    (L.dual.wgraph.level 2).card = (L.wgraph.level 2).card := by
  have hst' := L.dual_isStandard hst
  have hlink := L.dimLink_wgraph_dual 2 c c' (by omega) hc hc' (L.wgraph.level 2)
    (L.dual.wgraph.level 2) (fun _ => (L.isGraded_wgraph hst).mem_level)
    (fun _ => (L.dual.isGraded_wgraph hst').mem_level)
  have h1 : ∀ v ∈ L.wgraph.level 2, L.wgraph.adj (c 1) v ^ 2 = 1 := fun v hv => by
    rw [adj_level_two_eq_one hst h01 h5 h21 hc ((L.isGraded_wgraph hst).mem_level.1 hv), one_pow]
  have h2 : ∀ v ∈ L.dual.wgraph.level 2, L.dual.wgraph.adj (c' 1) v ^ 2 = 1 := fun v hv => by
    rw [adj_level_two_eq_one hst' (alg_zero_one_dual_eq_bot h01) (by rwa [L.dual_modulus])
      (by rwa [L.dual_modulus]) hc' ((L.dual.isGraded_wgraph hst').mem_level.1 hv), one_pow]
  rw [show (2 : ℕ) - 1 = 1 from rfl, Finset.sum_congr rfl h1, Finset.sum_congr rfl h2,
    Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hlink
  exact hlink.symm

/-- A projection of `A 0 2` whose weight lies strictly between `1` and `2` is that of a vertex of
depth `2` of this weight. -/
theorem exists_vertex_wt_eq_of_projection (hst : L.IsStandard) {g : 𝔄} (hg : g ∈ L.alg 0 2)
    (hgp : IsStarProjection g) {w : ℝ} (hw : L.modulus ^ 2 * (L.tr g).re = w) (h1 : 1 < w)
    (h2 : w < 2) : ∃ v : L.PrincipalVertex, v.1 = 2 ∧ L.wgraph.wt v = w := by
  have hg0 : g ≠ 0 := fun h => by
    rw [h, map_zero, Complex.zero_re, mul_zero] at hw
    linarith
  have := L.alg_finite 0 2
  obtain ⟨r, hr, hgr⟩ := L.exists_isMinimalProjection_mul_eq _ hg hgp hg0
  have hgeq : g = r := by
    by_contra hne
    have e1 := hst.one_le_modulus_pow_mul_tr hr.1 hr.2.1 hr.2.2.1
    have e2 := hst.one_le_modulus_pow_mul_tr (k := 2) (sub_mem hg hr.1)
      (hr.2.1.sub_of_mul_eq_right hgp hgr) (sub_ne_zero.2 hne)
    rw [map_sub, Complex.sub_re, mul_sub, hw] at e2
    linarith
  subst hgeq
  by_cases hI : g ∈ L.basicIdeal 2
  · obtain ⟨r₀, hr₀, hv⟩ := L.exists_projectionEquiv_mul_e 0 hr hI
    rw [L.eq_one_of_isMinimalProjection_alg_zero_zero hr₀, one_mul] at hv
    rw [hv.tr_eq L, L.tr_e le_rfl, L.inv_modulus_sq_eq_ofReal, Complex.ofReal_re, inv_pow,
      mul_inv_cancel₀ (pow_ne_zero 2 L.modulus_pos.ne')] at hw
    linarith
  · obtain ⟨v, hv, hgv⟩ := L.exists_vertex_projectionEquiv hr hI
    refine ⟨v, hv, ?_⟩
    change L.modulus ^ v.1 * (L.tr v.2.out.1).re = _
    rw [← hw, hgv.tr_eq L]
    exact congrArg (fun k => L.modulus ^ k * _) hv

/-- With a single vertex of weight `1` at depth `2` the dual has a vertex of weight
`d ^ 2 / 2 - 1` there. -/
theorem exists_dual_wt_eq_of_single (hst : L.IsStandard) (h01 : L.alg 0 1 = ⊥)
    (h5 : 5 < L.modulus ^ 2) (h21 : L.modulus ^ 2 ≤ 21 / 4) (hc : L.wgraph.IsChainOf 2 c)
    (h : HasSingleInvertible L) :
    ∃ w : L.dual.PrincipalVertex, w.1 = 2 ∧
      L.dual.wgraph.wt w = L.modulus ^ 2 / 2 - 1 := by
  obtain ⟨P, hP, hwP, huniq⟩ := h
  obtain ⟨g, hg, hgp, -, htg⟩ := exists_dual_projection_of_single_weight_one hst (by linarith)
    h01 hc hP hwP (adj_level_two_eq_one hst h01 h5 h21 hc hP) huniq
  refine exists_vertex_wt_eq_of_projection (L.dual_isStandard hst) hg hgp ?_ (by linarith)
    (by linarith)
  rw [htg, Complex.ofReal_re, L.dual_modulus, mul_sub, inv_pow,
    mul_inv_cancel₀ (pow_ne_zero 2 L.modulus_pos.ne')]
  ring

/-- The squared modulus of a lattice with a single vertex of weight `1` at depth `2`. -/
theorem modulus_sq_eq_of_hasSingleInvertible (hst : L.IsStandard) (h01 : L.alg 0 1 = ⊥)
    (h5 : 5 < L.modulus ^ 2) (h21 : L.modulus ^ 2 ≤ 21 / 4) (hc : L.wgraph.IsChainOf 2 c)
    (h : HasSingleInvertible L) : L.modulus ^ 2 = 3 + √5 := by
  obtain ⟨P, hP, hwP, huniq⟩ := h
  exact modulus_sq_eq_of_single_weight_one hst h01 (by linarith) h21 h5.ne' hc hP hwP huniq

/-- Depth `2` has one vertex, a single one of weight `1`, two heavy ones, or two of weight `1`
beside a third of weight `d ^ 2 - 3`. -/
theorem level_two_cases (hst : L.IsStandard) (h01 : L.alg 0 1 = ⊥)
    (h5 : 5 < L.modulus ^ 2) (h21 : L.modulus ^ 2 ≤ 21 / 4) (hc : L.wgraph.IsChainOf 2 c) :
    (L.wgraph.level 2).card = 1 ∨ HasSingleInvertible L ∨ HasHeavyPair L ∨
      ((L.wgraph.level 2).card = 3 ∧ ∃ x ∈ L.wgraph.level 2,
        L.wgraph.wt x = L.modulus ^ 2 - 3 ∧ ∀ v ∈ L.wgraph.level 2, v ≠ x → L.wgraph.wt v = 1) := by
  classical
  set G := L.wgraph with hG
  have h := L.isGraded_wgraph hst
  have hS := sum_wt_level_two hst h01 h5 h21 hc
  set T := (G.level 2).filter fun w => G.wt w ≠ 1 with hT
  set U := (G.level 2).filter fun w => ¬G.wt w ≠ 1 with hU
  have hcard : T.card + U.card = (G.level 2).card := Finset.card_filter_add_card_filter_not _
  have hbig : ∀ w ∈ T, (1 + √5) / 2 ≤ G.wt w := fun w hw => by
    rw [hT, Finset.mem_filter] at hw
    exact (adj_eq_one_and_wt_cases_of_le hst h01 (by linarith) h21 h5.ne' hc
      (h.mem_level.1 hw.1)).2.resolve_left hw.2
  have hsplit : ∑ w ∈ T, G.wt w + (U.card : ℝ) = L.modulus ^ 2 - 1 := by
    have e : ∑ w ∈ U, G.wt w = (U.card : ℝ) := by
      rw [Finset.sum_congr rfl fun w hw => not_not.1 (Finset.mem_filter.1 hw).2, Finset.sum_const,
        nsmul_eq_mul, mul_one]
    rw [← e, hT, hU, Finset.sum_filter_add_sum_filter_not, hG, hS]
  have hTle : (T.card : ℝ) * ((1 + √5) / 2) ≤ ∑ w ∈ T, G.wt w := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hbig
  have hg : 8 / 5 < (1 + √5) / 2 := by
    nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  have hTU' : T.card * 32 + U.card * 20 ≤ 85 := by
    have hTU : (T.card : ℝ) * 32 + (U.card : ℝ) * 20 ≤ 85 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) T.card]
    exact_mod_cast hTU
  have hTne : T.card ≠ 0 := fun h0 => by
    rw [Finset.card_eq_zero.1 h0, Finset.sum_empty, zero_add] at hsplit
    have : (U.card : ℝ) ≤ 4 := by exact_mod_cast (by omega : U.card ≤ 4)
    linarith
  by_cases hU1 : U.card = 1
  · obtain ⟨P, hP⟩ := Finset.card_eq_one.1 hU1
    have hPU : P ∈ U := hP ▸ Finset.mem_singleton_self P
    refine Or.inr (Or.inl ⟨P, h.mem_level.1 (Finset.mem_filter.1 hPU).1,
      not_not.1 (Finset.mem_filter.1 hPU).2, fun Q hQ hQ1 => ?_⟩)
    have : Q ∈ U := Finset.mem_filter.2 ⟨h.mem_level.2 hQ, not_not.2 hQ1⟩
    rwa [hP, Finset.mem_singleton] at this
  rcases (by omega : T.card = 1 ∧ U.card = 0 ∨ T.card = 2 ∧ U.card = 0 ∨
      T.card = 1 ∧ U.card = 2) with ⟨ht, hu⟩ | ⟨ht, hu⟩ | ⟨ht, hu⟩
  · exact Or.inl (by omega)
  · refine Or.inr (Or.inr (Or.inl
      ⟨(by omega : (G.level 2).card = 2), fun v hv =>
        hbig v (Finset.mem_filter.2 ⟨hv, fun h1 => ?_⟩)⟩))
    exact Finset.eq_empty_iff_forall_notMem.1 (Finset.card_eq_zero.1 hu) v
      (Finset.mem_filter.2 ⟨hv, not_not.2 h1⟩)
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.1 ht
    have hxT : x ∈ T := hx ▸ Finset.mem_singleton_self x
    refine Or.inr (Or.inr (Or.inr
      ⟨by omega, x, (Finset.mem_filter.1 hxT).1, ?_, fun v hv hvx => ?_⟩))
    · rw [hx, Finset.sum_singleton, hu] at hsplit
      push_cast at hsplit
      linarith
    · by_contra hne
      have : v ∈ T := Finset.mem_filter.2 ⟨hv, hne⟩
      rw [hx, Finset.mem_singleton] at this
      exact hvx this

/-- Depth `2` has one vertex, a single one of weight `1`, or two heavy ones. -/
theorem card_one_or_single_or_heavy (hst : L.IsStandard) (h01 : L.alg 0 1 = ⊥)
    (h5 : 5 < L.modulus ^ 2) (h21 : L.modulus ^ 2 ≤ 21 / 4) (hc : L.wgraph.IsChainOf 2 c) :
    (L.wgraph.level 2).card = 1 ∨ HasSingleInvertible L ∨ HasHeavyPair L := by
  classical
  rcases level_two_cases hst h01 h5 h21 hc with h1 | h1 | h1 | ⟨h3, x, hx, hxw, hrest⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h1)
  exfalso
  have h := L.isGraded_wgraph hst
  have hst' := L.dual_isStandard hst
  have h' := L.dual.isGraded_wgraph hst'
  have h01' := alg_zero_one_dual_eq_bot h01
  have h5' : 5 < L.dual.modulus ^ 2 := by rwa [L.dual_modulus]
  have h21' : L.dual.modulus ^ 2 ≤ 21 / 4 := by rwa [L.dual_modulus]
  obtain ⟨c', hc'⟩ := isChain_two_wgraph_of_alg_eq_bot hst' h01'
  have hcard := card_dual_level_two_eq hst h01 h5 h21 hc hc'
  rcases level_two_cases hst' h01' h5' h21' hc' with h1 | h1 | ⟨h1, -⟩ | ⟨h3', x', hx', -, hrest'⟩
  · omega
  · -- a single weight `1` of the dual forces a weight `d² / 2 - 1` here
    obtain ⟨w, hw, hwt⟩ := exists_dual_wt_eq_of_single hst' h01' h5' h21' hc' h1
    obtain ⟨σ, -, hσ⟩ := exists_wgraph_dual_dual_equiv L
    obtain ⟨v, rfl⟩ := σ.surjective w
    obtain ⟨hdep, hwv, -⟩ := hσ v
    rw [L.dual_modulus, hwv] at hwt
    have hv : v ∈ L.wgraph.level 2 := h.mem_level.2 (hdep.symm.trans hw)
    by_cases hvx : v = x
    · rw [hvx, hxw] at hwt
      linarith
    · rw [hrest v hv hvx] at hwt
      linarith
  · omega
  · -- two univalent branches on the other side against the weight `d² - 3`
    have hc'1 : L.dual.wgraph.wt (c' 1) = L.modulus := by
      rw [wt_chain_one h01' hc', L.dual_modulus]
    have key := branch_inequality L hst le_rfl hc hc' (P := x) (h.mem_level.1 hx)
      (adj_level_two_eq_one hst h01 h5 h21 hc (h.mem_level.1 hx))
      ((L.dual.wgraph.level 2).erase x') fun r hr => by
        obtain ⟨hne, hr⟩ := Finset.mem_erase.1 hr
        exact ⟨h'.mem_level.1 hr, by rw [hrest' r hr hne, mul_one, show (2 : ℕ) - 1 = 1 from rfl,
          hc'1]⟩
    rw [Finset.card_erase_of_mem hx', h3', hxw, show (2 : ℕ) - 1 = 1 from rfl,
      show (2 : ℕ) - 2 = 0 from rfl, wt_chain_one h01 hc, h.eq_base _ (hc.1 0 (by omega)).1,
      h.wt_base, div_self L.modulus_pos.ne'] at key
    norm_num at key
    linarith

/-- **Depth two.** The lattice reaches depth `2` with one vertex, or it or its dual has a single
vertex of weight `1` there and squared modulus `3 + √5`, or both have two heavy branches. -/
theorem card_one_or_single_or_heavyPair (hst : L.IsStandard) (h01 : L.alg 0 1 = ⊥)
    (h5 : 5 < L.modulus ^ 2) (h21 : L.modulus ^ 2 ≤ 21 / 4) (hc : L.wgraph.IsChainOf 2 c) :
    (L.wgraph.level 2).card = 1 ∨
      (L.modulus ^ 2 = 3 + √5 ∧ (HasSingleInvertible L ∨ HasSingleInvertible L.dual)) ∨
      (HasHeavyPair L ∧ HasHeavyPair L.dual) := by
  rcases card_one_or_single_or_heavy hst h01 h5 h21 hc with h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl ⟨modulus_sq_eq_of_hasSingleInvertible hst h01 h5 h21 hc h1, Or.inl h1⟩)
  have hst' := L.dual_isStandard hst
  have h01' := alg_zero_one_dual_eq_bot h01
  have h5' : 5 < L.dual.modulus ^ 2 := by rwa [L.dual_modulus]
  have h21' : L.dual.modulus ^ 2 ≤ 21 / 4 := by rwa [L.dual_modulus]
  obtain ⟨c', hc'⟩ := isChain_two_wgraph_of_alg_eq_bot hst' h01'
  rcases card_one_or_single_or_heavy hst' h01' h5' h21' hc' with h2 | h2 | h2
  · exact absurd (card_dual_level_two_eq hst h01 h5 h21 hc hc') (by rw [h2, h1.1]; omega)
  · refine Or.inr (Or.inl ⟨?_, Or.inr h2⟩)
    rw [← L.dual_modulus]
    exact modulus_sq_eq_of_hasSingleInvertible hst' h01' h5' h21' hc' h2
  · exact Or.inr (Or.inr ⟨h1, h2⟩)

end FarTopology.Subfactor
