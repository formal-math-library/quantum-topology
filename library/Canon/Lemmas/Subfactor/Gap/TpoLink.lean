import Canon.Lemmas.Subfactor.Gap.ChainTrace
import Canon.Lemmas.Subfactor.Gap.CommonVertex
import Canon.Lemmas.Subfactor.Gap.ForkCount
import Canon.Lemmas.Subfactor.Gap.ForkOfChain
import Canon.Lemmas.Subfactor.Gap.Graded
import Canon.Lemmas.Subfactor.Gap.TpoAlgebra

/-!
# The triple point obstruction for a standard λ-lattice and its dual

The principal graphs of a standard λ-lattice `L` with `2 < d` and of its dual, with their trace
weights, satisfy the triple point obstruction `Subfactor.Gap.TpoLink`. At a common first branch
point with two branches `P`, `Q` and `P'`, `Q'`, the multiplicities on a vertex `y` of the next
level of the first graph are the dimensions of the corners `p' * A 0 (n + 1) * q_y` and
`q' * A 0 (n + 1) * q_y`, where `p'`, `q'` are the projections of `P'`, `Q'` read in the ambient
algebra.

## Main results

* `LambdaLattice.tpoLink_wgraph_dual`: the triple point obstruction.
-/

open Module Subfactor.Gap

namespace LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄)

/-- The trace weight of a vertex of depth `k`. -/
private theorem traceWeight_of_fst_eq (v : L.PrincipalVertex) {k : ℕ} (hv : v.1 = k) :
    L.traceWeight v = L.modulus ^ k * (L.tr v.2.out.1).re :=
  congrArg (fun j => L.modulus ^ j * (L.tr v.2.out.1).re) hv

/-- The trace weight of a vertex of depth `k` of the dual lattice. -/
private theorem dual_traceWeight_of_fst_eq (w : L.dual.PrincipalVertex) {k : ℕ} (hw : w.1 = k) :
    L.dual.traceWeight w = L.modulus ^ k * (L.tr ((w.2.out.1 : L.dualCarrier) : 𝔄)).re := by
  have hd : L.modulus ^ w.1 ≠ 0 := pow_ne_zero _ L.modulus_pos.ne'
  rw [L.tr_coe_out_eq_traceWeight w, Complex.ofReal_re, ← hw, mul_div_cancel₀ _ hd]

omit [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] in
/-- The difference of a projection and a projection below it is a projection. -/
private theorem isStarProjection_sub_of_mul_eq {s π : 𝔄} (hs : IsStarProjection s)
    (hπ : IsStarProjection π) (h1 : s * π = π) (h2 : π * s = π) : IsStarProjection (s - π) := by
  refine ⟨?_, ?_⟩
  · show (s - π) * (s - π) = s - π
    rw [sub_mul, mul_sub, mul_sub, hs.isIdempotentElem.eq, h1, h2, hπ.isIdempotentElem.eq]
    abel
  · show star (s - π) = s - π
    rw [star_sub, hs.isSelfAdjoint.star_eq, hπ.isSelfAdjoint.star_eq]

/-- The ends of the chains of the two principal graphs have the same trace. -/
private theorem tr_coe_chain_eq (h₁ : L.wgraph.IsGraded L.modulus)
    (h₂ : L.dual.wgraph.IsGraded L.modulus) {n k : ℕ} {c₁ : ℕ → L.PrincipalVertex}
    {c₂ : ℕ → L.dual.PrincipalVertex} (hc₁ : L.wgraph.IsChainOf n c₁)
    (hc₂ : L.dual.wgraph.IsChainOf n c₂) (hk : k < n) :
    L.tr (((c₂ k).2.out.1 : L.dualCarrier) : 𝔄) = L.tr (c₁ k).2.out.1 :=
  (L.tr_coe_out_of_isChainOf h₂ hc₂ hk).trans (L.tr_out_of_isChainOf h₁ hc₁ hk).symm

section Clauses

variable {L} {n : ℕ} {ν p q F s t : 𝔄}

/-- The two branches of a fork may be exchanged. -/
private theorem IsForkData.swap (h : L.IsForkData n ν p q) : L.IsForkData n ν q p where
  top := h.top
  p_mem := h.q_mem
  q_mem := h.p_mem
  p_proj := h.q_proj
  q_proj := h.p_proj
  p_ne := h.q_ne
  q_ne := h.p_ne
  p_mul_q := by
    have := congrArg star h.p_mul_q
    rwa [star_mul, h.p_proj.isSelfAdjoint.star_eq, h.q_proj.isSelfAdjoint.star_eq,
      star_zero] at this
  mul_p := h.mul_q
  mul_q := h.mul_p
  p_mul := h.q_mul
  q_mul := h.p_mul
  mul_p' := h.mul_q'
  mul_q' := h.mul_p'
  one_sub_mem := by
    rw [add_comm]
    exact h.one_sub_mem

/-- Without a common vertex on the next level, the parts of `p` and of `s` outside the basic
ideal of `A 0 (n + 1)` are orthogonal. -/
private theorem IsForkData.sub_wenzl_mul_sub_wenzl (hn : 2 ≤ n) (h : L.IsForkData n ν p q)
    (h' : L.IsDualForkData n F s t)
    (hno : ∀ y : L.PrincipalVertex, y.1 = n + 1 →
      finrank ℂ (L.corner (n + 1) p y.2.out.1) * finrank ℂ (L.corner (n + 1) s y.2.out.1) = 0) :
    (p - L.wenzl n ν p) * (s - L.wenzl 1 ν s) = 0 := by
  by_contra hne
  have hJ : ∀ j ∈ L.basicIdeal (n - 1), p * j = 0 := fun j hj => by
    refine h.p_mul j ?_
    have := L.basicIdeal_le_succ (n - 1) hj
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at this
  have hW := h.top.isWenzlCorner (by omega : 1 ≤ n) h.p_mem h.p_proj h.p_ne hJ
  have hW' := h.top.isWenzlCorner_left hn h'.p_mem h'.p_proj h'.p_ne h'.p_mul
  have hkill := h.top.sub_wenzl_left_mul hn h'.p_mem h'.p_proj h'.p_ne h'.p_mul h'.mul_p
  have hp1 : p ∈ L.alg 0 (n + 1) := L.alg_mono 0 n 0 (n + 1) le_rfl (Nat.le_succ n) h.p_mem
  have hs1 : s ∈ L.alg 0 (n + 1) :=
    L.alg_mono 1 (n + 1) 0 (n + 1) (Nat.zero_le 1) le_rfl h'.p_mem
  obtain ⟨y, hy, hy1, hy2⟩ := L.exists_vertex_of_mul_ne_zero hp1 hs1
    (sub_mem hp1 hW.minimal.1) (sub_mem hs1 hW'.minimal.1)
    (isStarProjection_sub_of_mul_eq h'.p_proj hW'.minimal.2.1 hW'.mul_left hW'.mul_right)
    (by rw [mul_sub, h.p_proj.isIdempotentElem.eq, hW.mul_left])
    (by rw [mul_sub, h'.p_proj.isIdempotentElem.eq, hW'.mul_left]) hkill hne
  exact Nat.mul_ne_zero hy1 hy2 (hno y hy)

/-- The weight of a branch of the second fork: `d` times its trace weight is the trace weight of
the end of the chain of the first graph plus the trace weights of the vertices of the next level
of the first graph, counted with the dimensions of their corners with the branch. -/
private theorem IsForkData.modulus_mul_wt (hn : 2 ≤ n) (h : L.IsForkData n ν p q)
    (h' : L.IsDualForkData n F s t) (u : Finset L.PrincipalVertex)
    (hu : ∀ y, y ∈ u ↔ y.1 = n + 1) :
    L.modulus * (L.modulus ^ n * (L.tr s).re) = L.modulus ^ (n - 1) * (L.tr ν).re +
      ∑ y ∈ u, (finrank ℂ (L.corner (n + 1) s y.2.out.1) : ℝ) * L.traceWeight y := by
  have hW' := h.top.isWenzlCorner_left hn h'.p_mem h'.p_proj h'.p_ne h'.p_mul
  have hkill := h.top.sub_wenzl_left_mul hn h'.p_mem h'.p_proj h'.p_ne h'.p_mul h'.mul_p
  have hs1 : s ∈ L.alg 0 (n + 1) :=
    L.alg_mono 1 (n + 1) 0 (n + 1) (Nat.zero_le 1) le_rfl h'.p_mem
  have key := L.tr_eq_add_sum_finrank_corner hs1 h'.p_proj hW'.minimal.1 hW'.minimal.2.1
    hW'.mul_left hW'.mul_right hW'.mem_ideal hkill u hu
  have hπ : (L.tr (L.wenzl 1 ν s)).re = L.modulus⁻¹ ^ 2 * (L.tr ν).re := by
    rw [hW'.tr_eq, L.inv_modulus_sq_eq_ofReal, Complex.re_ofReal_mul]
  rw [hπ] at key
  have hsum : ∑ y ∈ u, (finrank ℂ (L.corner (n + 1) s y.2.out.1) : ℝ) * L.traceWeight y =
      L.modulus ^ (n + 1) *
        ∑ y ∈ u, (finrank ℂ (L.corner (n + 1) s y.2.out.1) : ℝ) * (L.tr y.2.out.1).re := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [L.traceWeight_of_fst_eq y ((hu y).1 hy)]
    ring
  have hd := L.modulus_pos
  have hpow : L.modulus ^ (n + 1) = L.modulus ^ (n - 1) * L.modulus ^ 2 := by
    rw [← pow_add]
    congr 1
    omega
  rw [hsum, key, hpow]
  have hd2 : L.modulus ^ 2 * L.modulus⁻¹ ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hd.ne', one_pow]
  have hn' : L.modulus * L.modulus ^ n = L.modulus ^ (n - 1) * L.modulus ^ 2 := by
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  calc L.modulus * (L.modulus ^ n * (L.modulus⁻¹ ^ 2 * (L.tr ν).re +
          ∑ y ∈ u, (finrank ℂ (L.corner (n + 1) s y.2.out.1) : ℝ) * (L.tr y.2.out.1).re))
      = L.modulus * L.modulus ^ n * (L.modulus⁻¹ ^ 2 * (L.tr ν).re +
          ∑ y ∈ u, (finrank ℂ (L.corner (n + 1) s y.2.out.1) : ℝ) * (L.tr y.2.out.1).re) := by
        ring
    _ = L.modulus ^ (n - 1) * (L.modulus ^ 2 * L.modulus⁻¹ ^ 2) * (L.tr ν).re +
          L.modulus ^ (n - 1) * L.modulus ^ 2 *
            ∑ y ∈ u, (finrank ℂ (L.corner (n + 1) s y.2.out.1) : ℝ) * (L.tr y.2.out.1).re := by
        rw [hn']
        ring
    _ = _ := by rw [hd2, mul_one]

end Clauses

/-- **The triple point obstruction for a standard λ-lattice and its dual.** The principal graphs
of a standard λ-lattice with `2 < d` and of its dual, weighted by the traces of their vertices,
satisfy the triple point obstruction: at a common first branch point the multiplicities on a
vertex of the next level of the first graph are the dimensions of its corners with the two
branches of the second graph. -/
theorem tpoLink_wgraph_dual (hst : L.IsStandard) (hd : 2 < L.modulus) :
    TpoLink L.wgraph L.dual.wgraph L.modulus := by
  have h₁ := L.isGraded_wgraph hst
  have h₂ : L.dual.wgraph.IsGraded L.modulus := by
    have := L.dual.isGraded_wgraph (L.dual_isStandard hst)
    rwa [L.dual_modulus] at this
  intro n c₁ c₂ hn hc₁ hc₂ P Q hPQ hlev hP hQ P' Q' hPQ' hlev' hP' hQ'
  -- the fork of `L` and the fork of the dual, read in the ambient algebra
  have h₀ : L.IsChainTop (n - 2) (c₁ (n - 2)).2.out.1 :=
    L.isChainTop_of_isChainOf hc₁ (by omega)
  have h := L.isForkData_of_isChainOf hn hc₁ hPQ hlev hP hQ
  have h₀' : L.dual.IsChainTop (n - 2) (c₂ (n - 2)).2.out.1 :=
    L.dual.isChainTop_of_isChainOf hc₂ (by omega)
  have hd' := L.dual.isForkData_of_isChainOf hn hc₂ hPQ' hlev' hP' hQ'
  have h' := IsForkData.isDualForkData L hd'
  have hdw := IsForkData.coe_add_eq L hn h₀' hd'
  have hF := L.tr_coe_chain_eq h₁ h₂ hc₁ hc₂ (by omega : n - 1 < n)
  have hF₀ := L.tr_coe_chain_eq h₁ h₂ hc₁ hc₂ (by omega : n - 2 < n)
  have hPn : P.1 = n := (hlev P).2 (Or.inl rfl)
  have hQn : Q.1 = n := (hlev Q).2 (Or.inr rfl)
  have hP'n : P'.1 = n := (hlev' P').2 (Or.inl rfl)
  have hQ'n : Q'.1 = n := (hlev' Q').2 (Or.inr rfl)
  have hcn : (c₁ (n - 1)).1 = n - 1 := (hc₁.1 (n - 1) (by omega)).1
  set ν := (c₁ (n - 1)).2.out.1 with hνdef
  set p := P.2.out.1 with hpdef
  set q := Q.2.out.1 with hqdef
  set F := (((c₂ (n - 1)).2.out.1 : L.dualCarrier) : 𝔄) with hFdef
  set p' := ((P'.2.out.1 : L.dualCarrier) : 𝔄) with hp'def
  set q' := ((Q'.2.out.1 : L.dualCarrier) : 𝔄) with hq'def
  have hp1 : p ∈ L.alg 0 (n + 1) := L.alg_mono 0 n 0 (n + 1) le_rfl (Nat.le_succ n) h.p_mem
  have hq1 : q ∈ L.alg 0 (n + 1) := L.alg_mono 0 n 0 (n + 1) le_rfl (Nat.le_succ n) h.q_mem
  have hp'1 : p' ∈ L.alg 0 (n + 1) :=
    L.alg_mono 1 (n + 1) 0 (n + 1) (Nat.zero_le 1) le_rfl h'.p_mem
  have hq'1 : q' ∈ L.alg 0 (n + 1) :=
    L.alg_mono 1 (n + 1) 0 (n + 1) (Nat.zero_le 1) le_rfl h'.q_mem
  have hadjP : ∀ y : L.PrincipalVertex, y.1 = n + 1 →
      L.wgraph.adj P y = finrank ℂ (L.corner (n + 1) p y.2.out.1) := fun y hy =>
    L.adj_eq_finrank_corner hPn hy
  have hadjQ : ∀ y : L.PrincipalVertex, y.1 = n + 1 →
      L.wgraph.adj Q y = finrank ℂ (L.corner (n + 1) q y.2.out.1) := fun y hy =>
    L.adj_eq_finrank_corner hQn hy
  refine ⟨fun y => finrank ℂ (L.corner (n + 1) p' y.2.out.1),
    fun y => finrank ℂ (L.corner (n + 1) q' y.2.out.1), ?_, ?_, ?_, ?_⟩
  · -- the two pairs of corners have the same total dimension
    intro y hy
    rw [hadjP y hy, hadjQ y hy]
    exact L.finrank_corner_add_eq hp1 hq1 hp'1 hq'1 h.p_proj h.q_proj h'.p_proj h'.q_proj
      h.p_mul_q h'.p_mul_q (L.basicIdeal_le_succ n h.one_sub_mem)
      (L.dualIdeal_le_basicIdeal_succ n h'.one_sub_mem) y hy
  · -- the weights of the two branches of the second fork
    intro u hu
    have hwν : L.wgraph.wt (c₁ (n - 1)) = L.modulus ^ (n - 1) * (L.tr ν).re :=
      L.traceWeight_of_fst_eq (c₁ (n - 1)) hcn
    have hwP : L.dual.wgraph.wt P' = L.modulus ^ n * (L.tr p').re :=
      L.dual_traceWeight_of_fst_eq P' hP'n
    have hwQ : L.dual.wgraph.wt Q' = L.modulus ^ n * (L.tr q').re :=
      L.dual_traceWeight_of_fst_eq Q' hQ'n
    rw [hwP, hwQ, hwν]
    exact ⟨h.modulus_mul_wt hn h' u hu, h.modulus_mul_wt hn (IsDualForkData.symm L h') u hu⟩
  · -- the first pair of opposite corners does not vanish
    by_contra hcon
    rw [not_or, not_exists, not_exists] at hcon
    obtain ⟨hc1, hc2⟩ := hcon
    refine IsForkData.false_of_mul_eq_zero L hn hd h₀ h h' hdw hF hF₀ ?_ ?_
    · refine h.sub_wenzl_mul_sub_wenzl hn h' fun y hy => ?_
      have := hc1 y
      rw [not_and, not_not, hadjP y hy] at this
      exact this hy
    · refine h.swap.sub_wenzl_mul_sub_wenzl hn (IsDualForkData.symm L h') fun y hy => ?_
      have := hc2 y
      rw [not_and, not_not, hadjQ y hy] at this
      exact this hy
  · -- the second pair of opposite corners does not vanish
    by_contra hcon
    rw [not_or, not_exists, not_exists] at hcon
    obtain ⟨hc1, hc2⟩ := hcon
    refine IsForkData.false_of_mul_eq_zero L hn hd h₀ h (IsDualForkData.symm L h')
      (by rw [add_comm]; exact hdw) hF hF₀ ?_ ?_
    · refine h.sub_wenzl_mul_sub_wenzl hn (IsDualForkData.symm L h') fun y hy => ?_
      have := hc1 y
      rw [not_and, not_not, hadjP y hy] at this
      exact this hy
    · refine h.swap.sub_wenzl_mul_sub_wenzl hn h' fun y hy => ?_
      have := hc2 y
      rw [not_and, not_not, hadjQ y hy] at this
      exact this hy

end LambdaLattice
