import Canon.Lemmas.Subfactor.Gap.ChainTwo
import Canon.Lemmas.Subfactor.Gap.Graded
import Canon.Lemmas.Subfactor.Gap.Level
import Canon.Lemmas.Subfactor.Gap.Branch

/-!
# The first two levels of an irreducible λ-lattice

When `A 0 1` is the scalars, the principal graph is a chain up to depth `2` with weights `1` and
`d`, the Jones projection `e 1` spans a one-dimensional ideal of `A 0 2`, and a vertex of depth `2`
has trace `d⁻²` times its weight.

## Main results

* `SmallIndexSubfactors.isChain_two_wgraph_of_alg_eq_bot`: the chain up to depth `2`.
* `SmallIndexSubfactors.wt_chain_one`: the weight at depth `1` is `d`.
* `SmallIndexSubfactors.exists_mul_e_one_eq_smul`: `x * e 1` is a multiple of `e 1` on `A 0 2`.
* `SmallIndexSubfactors.eq_e_one_of_tr_eq`: a projection with the trace of `e 1` that is not
  orthogonal to it is `e 1`.
-/

open Subfactor.Gap LambdaLattice

namespace SmallIndexSubfactors

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄}

/-- With `A 0 1` the scalars, a vertex of depth `1` is represented by `1`. -/
theorem out_eq_one_of_depth_one (h01 : L.alg 0 1 = ⊥) {v : L.PrincipalVertex} (hv : v.1 = 1) :
    v.2.out.1 = 1 :=
  eq_one_of_isMinimalProjection_bot h01 (L.isMinimalProjection_out v hv).1

/-- With `A 0 1` the scalars, a vertex of depth `1` has weight `d`. -/
theorem wt_of_depth_one (h01 : L.alg 0 1 = ⊥) {v : L.PrincipalVertex} (hv : v.1 = 1) :
    L.wgraph.wt v = L.modulus := by
  change L.traceWeight v = _
  unfold traceWeight
  rw [out_eq_one_of_depth_one h01 hv, L.tr_one, hv, Complex.one_re, pow_one, mul_one]

/-- The principal graph of a standard λ-lattice whose `A 0 1` is the scalars is a chain up to
depth `2`. -/
theorem isChain_two_wgraph_of_alg_eq_bot (hst : L.IsStandard) (h01 : L.alg 0 1 = ⊥) :
    L.wgraph.IsChain 2 := by
  have hG := L.isGraded_wgraph hst
  have hd := L.modulus_pos
  have huniq : ∀ v w : L.PrincipalVertex, v.1 = 1 → w.1 = 1 → v = w := fun v w hv hw => by
    refine L.eq_of_projectionEquiv_out hv hw ?_
    rw [out_eq_one_of_depth_one h01 hv, out_eq_one_of_depth_one h01 hw]
    exact ProjectionEquiv.refl _ (one_mem _) (IsStarProjection.one 𝔄)
  have hbase := hG.eigen L.wgraph.base (L.wgraph.level 1) fun w hw => by
    rw [hG.mem_level]
    rcases hw with hw | hw <;> rw [hG.depth_base] at hw <;> omega
  rw [hG.wt_base, mul_one] at hbase
  obtain ⟨v, hv⟩ : (L.wgraph.level 1).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty] at hbase
    exact hd.ne hbase
  have hv' : v.1 = 1 := hG.mem_level.1 hv
  rw [Finset.sum_eq_single_of_mem v hv fun w hw hne =>
    absurd (huniq w v (hG.mem_level.1 hw) hv') hne, wt_of_depth_one h01 hv'] at hbase
  refine ⟨fun k => if k = 0 then L.wgraph.base else v, fun k hk => ?_, fun k hk => ?_⟩
  · interval_cases k
    · exact ⟨hG.depth_base, hG.eq_base⟩
    · exact ⟨hv', fun w hw => huniq w v hw hv'⟩
  · obtain rfl : k = 0 := by omega
    have h : (L.wgraph.adj L.wgraph.base v : ℝ) * L.modulus = 1 * L.modulus := by
      rw [hbase, one_mul]
    exact_mod_cast mul_right_cancel₀ hd.ne' h

/-- The weight at the end of a chain up to depth `2` is `d`, when `A 0 1` is the scalars. -/
theorem wt_chain_one (h01 : L.alg 0 1 = ⊥) {c : ℕ → L.PrincipalVertex}
    (hc : L.wgraph.IsChainOf 2 c) : L.wgraph.wt (c 1) = L.modulus :=
  wt_of_depth_one h01 (hc.1 1 (by omega)).1

/-- The trace of the representative of a vertex of depth `2`. -/
theorem tr_out_depth_two {P : L.PrincipalVertex} (hP : P.1 = 2) :
    L.tr P.2.out.1 = ((L.modulus⁻¹ ^ 2 * L.wgraph.wt P : ℝ) : ℂ) := by
  obtain ⟨t, -, ht⟩ := L.exists_tr_eq_pos P.2.out.2.1.2.1 P.2.out.2.1.2.2.1
  have hd := L.modulus_pos.ne'
  rw [ht]
  congr 1
  change t = _ * L.traceWeight P
  unfold traceWeight
  rw [ht, Complex.ofReal_re, hP]
  field_simp

variable (L) in
/-- `e 1` lies in `A 0 2`. -/
theorem e_one_mem : L.e 1 ∈ L.alg 0 2 := L.e_succ_mem_alg_zero 0

variable (L) in
/-- `e 1` lies in the ideal of `A 0 2` it generates. -/
theorem e_one_mem_basicIdeal : L.e 1 ∈ L.basicIdeal 2 :=
  Submodule.subset_span ⟨1, one_mem _, 1, one_mem _, by rw [one_mul, mul_one]⟩

/-- With `A 0 1` the scalars, `x * e 1` is a multiple of `e 1` for `x` in `A 0 2`. -/
theorem exists_mul_e_one_eq_smul (h01 : L.alg 0 1 = ⊥) {x : 𝔄} (hx : x ∈ L.alg 0 2) :
    ∃ c : ℂ, x * L.e 1 = c • L.e 1 := by
  obtain ⟨a, ha, hax⟩ := L.exists_mem_mul_e_eq (i := 0) (j := 1) le_rfl hx
  rw [h01, StarSubalgebra.mem_bot] at ha
  obtain ⟨c, rfl⟩ := ha
  exact ⟨c, by rw [← hax, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]⟩

/-- A projection of `A 0 2` with the trace of `e 1` that is not orthogonal to it is `e 1`, when
`A 0 1` is the scalars. -/
theorem eq_e_one_of_tr_eq (h01 : L.alg 0 1 = ⊥) {q : 𝔄} (hq : q ∈ L.alg 0 2)
    (hqq : IsStarProjection q) (hne : q * L.e 1 ≠ 0)
    (htr : L.tr q = (L.modulus : ℂ)⁻¹ ^ 2) : q = L.e 1 := by
  obtain ⟨c, hc⟩ := exists_mul_e_one_eq_smul h01 hq
  have he := L.e_isStarProjection 1 le_rfl
  have hc0 : c ≠ 0 := fun h => hne (by rw [hc, h, zero_smul])
  have h1 : c * c = c := by
    have h : (c * c - c) • L.e 1 = 0 := by
      rw [sub_smul, sub_eq_zero, ← smul_smul, ← hc, ← mul_smul_comm, ← hc, ← mul_assoc,
        hqq.isIdempotentElem.eq]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_right (L.e_ne_zero le_rfl))
  have hqe : q * L.e 1 = L.e 1 := by
    rw [hc, mul_right_eq_self₀.1 h1 |>.resolve_right hc0, one_smul]
  by_contra hqe1
  obtain ⟨s, hs, hs'⟩ := L.exists_tr_eq_pos (he.sub_of_mul_eq_right hqq hqe)
    (sub_ne_zero.2 hqe1)
  rw [map_sub, htr, L.tr_e le_rfl, sub_self] at hs'
  exact hs.ne (by exact_mod_cast hs')

end SmallIndexSubfactors
