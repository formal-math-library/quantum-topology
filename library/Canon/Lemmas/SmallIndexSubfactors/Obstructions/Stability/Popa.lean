import Canon.Lemmas.Subfactor.Gap.ChainSucc
import Canon.Lemmas.Subfactor.Gap.ChainWeight
import Canon.Lemmas.Subfactor.Gap.DimLink
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.StableGraph

/-!
# Principal graph stability

Let a standard λ-lattice of modulus `d > 2` have principal graph a chain up to depth `n` and not
one further. If both principal graphs are stable at a depth `k ≥ n`, then both are stable at
every depth above `k`, their weights drop there by the factor `q` at least (`q + q⁻¹ = d`,
`q > 1`), and both are finite. In particular an edge from depth `k` to depth `k + 1` along which
the weight drops by less rules the pair out.

## Main results

* `SmallIndexSubfactors.popa_stability`: the theorem.
-/

open Module

namespace SmallIndexSubfactors

open LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- At the first depth where the principal graph stops being a chain, `A 0 n` is more than the
scalars and the basic ideal. -/
theorem not_forall_exists_of_not_isChain (hst : L.IsStandard) (hd : 2 ≤ L.modulus)
    {n : ℕ} {c : ℕ → L.PrincipalVertex} (hc : L.wgraph.IsChainOf n c) (hn : 2 ≤ n)
    (hnot : ¬ L.wgraph.IsChain (n + 1)) :
    ¬ ∀ x ∈ L.alg 0 n, ∃ a : ℂ, x - a • 1 ∈ L.basicIdeal n := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  intro hdec
  have hg := L.isGraded_wgraph hst
  have := L.alg_finite 0 (m + 2)
  have hcm : (c (m + 1)).1 = m + 1 := (hc.1 (m + 1) (by omega)).1
  have hu : ∀ w : L.PrincipalVertex, w ∈ L.wgraph.level (m + 2) ↔ w.1 = m + 1 + 1 :=
    fun w => hg.mem_level
  have hcount := L.finrank_alg_zero_succ_eq
    (fun x hx => L.exists_sub_smul_mem_basicIdeal_of_isChainOf hc (by omega) hx) hcm
    (L.wgraph.level (m + 2)) hu
  have hle : (L.alg 0 (m + 2)).toSubalgebra.toSubmodule ≤
      Submodule.span ℂ {(1 : 𝔄)} ⊔ L.basicIdeal (m + 2) := fun x hx => by
    obtain ⟨a, ha⟩ := hdec x hx
    rw [← add_sub_cancel (a • (1 : 𝔄)) x]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self 1)) ha
  have hI : L.basicIdeal (m + 2) ≤ (L.alg 0 (m + 2)).toSubalgebra.toSubmodule :=
    span_mul_mul_le rfl (L.e_pred_mem_alg_zero (m + 2))
  have : FiniteDimensional ℂ (L.basicIdeal (m + 2)) := Submodule.finiteDimensional_of_le hI
  have h1 : finrank ℂ (L.alg 0 (m + 2)) ≤ 1 + finrank ℂ (L.basicIdeal (m + 2)) := by
    refine le_trans (Submodule.finrank_mono hle) ?_
    refine le_trans (Submodule.finrank_add_le_finrank_add_finrank _ _) ?_
    gcongr
    exact (finrank_span_le_card _).trans (by simp)
  have hsum : ∑ w ∈ L.wgraph.level (m + 2), L.wgraph.adj (c (m + 1)) w ^ 2 ≠ 1 := fun h =>
    hnot ((hg.isChain_succ_iff (n := m + 1) hc).2 h)
  have hzero : ∑ w ∈ L.wgraph.level (m + 2), L.wgraph.adj (c (m + 1)) w ^ 2 = 0 := by
    have e : ∑ w ∈ L.wgraph.level (m + 2), L.wgraph.adj (c (m + 1)) w ^ 2 =
        ∑ w ∈ L.wgraph.level (m + 2), L.principalGraph.adj (c (m + 1)) w ^ 2 := rfl
    rw [show m + 1 + 1 = m + 2 from rfl] at hcount
    omega
  have hup : L.wgraph.up (c (m + 1)) = 0 := by
    refine (hg.up_eq_zero_iff _).2 fun y hy => ?_
    have hy' : y ∈ L.wgraph.level (m + 2) := hg.mem_level.2 (by
      rw [hy, (hc.1 (m + 1) (by omega)).1])
    exact pow_eq_zero_iff two_ne_zero |>.1 (Finset.sum_eq_zero_iff.1 hzero y hy')
  have htop := hg.up_chain_top hc
  have hmono := hg.wt_chain_le_succ hd hc (k := m) (by omega)
  have h1' := hg.one_le_wt (c (m + 1))
  nlinarith

/-- A λ-lattice stable at depth `k` has a dual stable at depth `k`. -/
theorem IsStableAt.dual {k : ℕ} (hk : 1 ≤ k) (hs : IsStableAt L k) : IsStableAt L.dual k := by
  intro i _ x hx
  have hx' : (x : 𝔄) ∈ L.alg (i + 1) (i + 1 + k + 1) := by
    rw [show i + 1 + k + 1 = i + k + 1 + 1 by omega]
    exact hx
  have h := hs.alg_le_adjoin hk (i + 1) hx'
  have key : ∀ y ∈ StarAlgebra.adjoin ℂ ((L.alg (i + 1) (i + 1 + k) : Set 𝔄) ∪
      {L.e (i + 1 + k)}), ∃ z ∈ StarAlgebra.adjoin ℂ ((L.dual.alg i (i + k) : Set L.dualCarrier) ∪
        {L.dual.e (i + k)}), (z : 𝔄) = y := by
    intro y hy
    induction hy using StarAlgebra.adjoin_induction with
    | mem z hz =>
      rcases hz with hz | hz
      · rw [show i + 1 + k = i + k + 1 by omega] at hz
        obtain ⟨z', hz', rfl⟩ := L.exists_dualCarrier_eq (i := i) hz
        exact ⟨z', StarAlgebra.subset_adjoin ℂ _ (Or.inl hz'), rfl⟩
      · refine ⟨L.dual.e (i + k), StarAlgebra.subset_adjoin ℂ _ (Or.inr rfl), ?_⟩
        rw [Set.mem_singleton_iff.1 hz, L.dual_e (by omega),
          show i + k + 1 = i + 1 + k by omega]
    | algebraMap c => exact ⟨algebraMap ℂ _ c, algebraMap_mem _ c, rfl⟩
    | add a b _ _ ha hb =>
      obtain ⟨a', ha', rfl⟩ := ha
      obtain ⟨b', hb', rfl⟩ := hb
      exact ⟨a' + b', add_mem ha' hb', rfl⟩
    | mul a b _ _ ha hb =>
      obtain ⟨a', ha', rfl⟩ := ha
      obtain ⟨b', hb', rfl⟩ := hb
      exact ⟨a' * b', mul_mem ha' hb', rfl⟩
    | star a _ ha =>
      obtain ⟨a', ha', rfl⟩ := ha
      exact ⟨star a', star_mem ha', rfl⟩
  obtain ⟨z, hz, hzx⟩ := key _ h
  rwa [← Subtype.ext hzx]

/-- A bound on the depths leaves finitely many vertices. -/
theorem hasFiniteDepth_of_bound {N : ℕ} (h : ∀ v, L.wgraph.depth v < N) : L.HasFiniteDepth := by
  refine Set.finite_univ_iff.1 (((Set.finite_lt_nat N).biUnion fun k _ =>
    L.finite_setOf_fst_eq k).subset fun v _ => ?_)
  exact Set.mem_biUnion (show v.1 ∈ {k | k < N} from h v) rfl

/-- **Popa's principal graph stability.** In a standard λ-lattice of modulus `d > 2` whose
principal graph is a chain up to depth `n ≥ 2` and not one further, let both principal graphs be
stable at a depth `k ≥ n`. Then, with `p < 1` the root of `p + p⁻¹ = d`, both graphs are stable
at every depth `l ≥ k` and the weights drop there by the factor `p`; both have finite depth. -/
theorem popa_stability (hst : L.IsStandard) (hd : 2 < L.modulus) {n k : ℕ}
    (hn : 2 ≤ n) (hnk : n ≤ k) (hchain : L.wgraph.IsChain n)
    (hnot : ¬ L.wgraph.IsChain (n + 1)) (h : IsStableDepth L.wgraph k)
    (h' : IsStableDepth L.dual.wgraph k) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧ p + p⁻¹ = L.modulus ∧
      (∀ l, k ≤ l → IsStableDepth L.wgraph l ∧ HasDropAt L.wgraph p l ∧
        IsStableDepth L.dual.wgraph l ∧ HasDropAt L.dual.wgraph p l) ∧
      L.HasFiniteDepth ∧ L.dual.HasFiniteDepth := by
  obtain ⟨r₁, r₂, h1, h12, hsum, hprod, -⟩ := exists_roots hd
  have hd0 := L.modulus_pos
  have hp0 : 0 < L.modulus * r₁ := mul_pos hd0 h1
  have hqq : (L.modulus * r₁) * (L.modulus * r₂) = 1 := by
    calc (L.modulus * r₁) * (L.modulus * r₂) = L.modulus ^ 2 * (r₁ * r₂) := by ring
      _ = 1 := by rw [hprod, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hd0.ne')]
  have hinv : (L.modulus * r₁)⁻¹ = L.modulus * r₂ := inv_eq_of_mul_eq_one_right hqq
  have hp1 : L.modulus * r₁ < 1 := by
    nlinarith [mul_lt_mul_of_pos_left h12 hd0]
  have hpd : L.modulus * r₁ + (L.modulus * r₁)⁻¹ = L.modulus := by
    rw [hinv, ← mul_add, hsum, mul_one]
  have hg := L.isGraded_wgraph hst
  have hst' := L.dual_isStandard hst
  have hg' : L.dual.wgraph.IsGraded L.modulus := L.dual.isGraded_wgraph hst'
  have hchain' : L.dual.wgraph.IsChain n := L.dimLink_wgraph_dual.isChain hg hg' hchain
  obtain ⟨c, hc⟩ := hchain
  obtain ⟨c', hc'⟩ := hchain'
  have hnot' : ¬ L.dual.wgraph.IsChain (n + 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact fun h0 => hnot ((L.dimLink_wgraph_dual.isChain_succ_iff hg hg' hc hc').2 h0)
  have hs := isStableAt_of_isStableDepth L (by omega) h h'
  have hb := hasDropAt_of_isStableAt L hst hn hnk hc
    (not_forall_exists_of_not_isChain hst hd.le hc hn hnot) hs h1 h12 hsum hprod
  have hb' : HasDropAt L.dual.wgraph (L.modulus * r₁) k :=
    hasDropAt_of_isStableAt L.dual hst' hn hnk hc'
      (not_forall_exists_of_not_isChain hst' hd.le hc' hn hnot') (hs.dual (by omega)) h1 h12 hsum
      hprod
  refine ⟨_, hp0, hp1, hpd, fun l hl => ?_, ?_, ?_⟩
  · exact ⟨(stable_and_drop_of_le hg hp0 hp1 hpd h hb hl).1,
      (stable_and_drop_of_le hg hp0 hp1 hpd h hb hl).2,
      (stable_and_drop_of_le hg' hp0 hp1 hpd h' hb' hl).1,
      (stable_and_drop_of_le hg' hp0 hp1 hpd h' hb' hl).2⟩
  · obtain ⟨N, hN⟩ := exists_bound_depth hg hp0 hp1 hpd h hb
    exact hasFiniteDepth_of_bound hN
  · obtain ⟨N, hN⟩ := exists_bound_depth hg' hp0 hp1 hpd h' hb'
    exact hasFiniteDepth_of_bound hN

end SmallIndexSubfactors
