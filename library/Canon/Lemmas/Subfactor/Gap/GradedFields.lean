import Canon.Lemmas.Subfactor.Gap.Lattice

/-!
# The principal graph of a λ-lattice is graded

The principal graph of a λ-lattice with its trace weights satisfies the laws of a weighted graded
graph, once each depth is known to have finitely many vertices and every trace weight is known to
be at least `1`: the trace weights form an eigenvector for the modulus, the class of the unit is
the only vertex of depth `0`, and every other vertex has a neighbour one level below.
-/

open Module

namespace LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄)

/-- The unit is the only minimal projection of `A 0 0`. -/
theorem eq_one_of_isMinimalProjection_alg_zero_zero {p : 𝔄}
    (hp : IsMinimalProjection (L.alg 0 0) p) : p = 1 := by
  obtain ⟨hpB, hpp, hp0, -⟩ := hp
  rw [L.alg_eq_bot 0 0 le_rfl, StarSubalgebra.mem_bot] at hpB
  obtain ⟨c, rfl⟩ := hpB
  have h := hpp.isIdempotentElem.eq
  rw [Algebra.algebraMap_eq_smul_one] at h hp0 ⊢
  rw [smul_mul_assoc, one_mul] at h
  have h2 : (c - 1) • (c • (1 : 𝔄)) = 0 := by rw [sub_smul, h, one_smul, sub_self]
  rcases smul_eq_zero.1 h2 with h3 | h3
  · rw [sub_eq_zero.1 h3, one_smul]
  · exact absurd h3 hp0

/-- The chosen representative of the base vertex of the principal graph is the unit. -/
theorem out_base_eq_one : L.principalGraph.base.2.out.1 = 1 :=
  L.eq_one_of_isMinimalProjection_alg_zero_zero
    (L.isMinimalProjection_out L.principalGraph.base rfl).1

/-- Every nonzero element `q` has a minimal projection `r` of `A 0 k` with `r * q ≠ 0`, provided
the conditional expectation of `q` in `A 0 k` does not vanish. -/
theorem exists_isMinimalProjection_mul_ne_zero (k : ℕ) {q : 𝔄} (hq : L.cond 0 k q ≠ 0) :
    ∃ r, IsMinimalProjection (L.alg 0 k) r ∧ r * q ≠ 0 := by
  have := L.alg_finite 0 k
  set E := L.cond 0 k q with hE
  have hEB : E ∈ L.alg 0 k := L.cond_mem 0 k q
  have hcB : E * star E ∈ L.alg 0 k := mul_mem hEB (star_mem hEB)
  have hcsa : star (E * star E) = E * star E := by rw [star_mul, star_star]
  have hc0 : E * star E ≠ 0 := by
    intro h
    have h1 : star (star E) * star E = 0 := by rwa [star_star]
    exact hq (star_eq_zero.1 (L.star_mul_self_eq_zero_iff.1 h1))
  obtain ⟨b, hb, hu, hucu⟩ := L.exists_isStarProjection_mul (L.alg 0 k) hcB hcsa
  have huB : E * star E * b ∈ L.alg 0 k := mul_mem hcB hb
  have hu0 : E * star E * b ≠ 0 := fun h => hc0 (by rw [← hucu, h, zero_mul])
  obtain ⟨r, hr, hur⟩ := L.exists_isMinimalProjection_mul_eq (L.alg 0 k) huB hu hu0
  refine ⟨r, hr, fun h => hr.2.2.1 ?_⟩
  have hrE : r * E = 0 := by rw [hE, ← L.cond_mul_of_mem_left hr.1, h, map_zero]
  have hru : r * (E * star E * b) = 0 := by rw [← mul_assoc, ← mul_assoc, hrE, zero_mul, zero_mul]
  have h1 := congrArg star hur
  rw [star_mul, hr.2.1.isSelfAdjoint.star_eq, hu.isSelfAdjoint.star_eq, hru] at h1
  exact h1.symm

/-- Every vertex of the principal graph of positive depth has a neighbour one level below. -/
theorem exists_adj_ne_zero_of_fst_ne_zero (v : L.PrincipalVertex) (hv : v.1 ≠ 0) :
    ∃ u : L.PrincipalVertex, u.1 + 1 = v.1 ∧ L.principalGraph.adj u v ≠ 0 := by
  obtain ⟨m, cv⟩ := v
  rcases m with _ | k
  · exact absurd rfl hv
  obtain ⟨hq, hqn⟩ := cv.out.2
  have hqq := hq.2.1
  have hcq : L.cond 0 k cv.out.1 ≠ 0 := by
    intro h
    obtain ⟨t, ht, ht'⟩ := L.exists_tr_eq_pos hqq hq.2.2.1
    rw [← L.tr_cond 0 k, h, map_zero] at ht'
    exact ht.ne' (Complex.ofReal_eq_zero.1 ht'.symm)
  obtain ⟨r, hr, hrq⟩ := L.exists_isMinimalProjection_mul_ne_zero k hcq
  have hrn : r ∉ L.basicIdeal k := by
    intro hrJ
    have := L.mul_mul_eq_zero_of_mem_basicIdeal k hrJ hr.1 hq hqn (one_mem _)
    rw [mul_one] at this
    exact hrq this
  obtain ⟨u, hu, w, hw, h1, h2⟩ := L.exists_vertex_projectionEquiv hr hrn
  refine ⟨u, by rw [hu], ?_⟩
  have hadj : L.principalGraph.adj u ⟨k + 1, cv⟩ =
      finrank ℂ (L.corner (k + 1) u.2.out.1 cv.out.1) := by
    show (if k + 1 = u.1 + 1 then _ else _) = _
    rw [if_pos (by rw [hu])]
  rw [hadj]
  have hwr : w * r = w := L.mul_eq_self_of_star_mul_self hr.2.1 h1
  have hmem : w * cv.out.1 ∈ L.corner (k + 1) u.2.out.1 cv.out.1 := by
    refine (L.mem_corner (k + 1)).2 ⟨w, L.mem_alg_zero_of_le (Nat.le_succ k) hw, ?_⟩
    rw [← h2, mul_assoc w, h1, hwr]
  have hne : w * cv.out.1 ≠ 0 := by
    intro h
    apply hrq
    rw [← h1, mul_assoc, h, mul_zero]
  have := L.finiteDimensional_corner (k + 1) u.2.out.1 cv.out.1
  exact (Module.finrank_pos_iff_exists_ne_zero.2
    ⟨⟨w * cv.out.1, hmem⟩, fun h => hne (congrArg Subtype.val h)⟩).ne'

/-- The principal graph of a λ-lattice with its trace weights is a weighted graded graph, as
soon as each depth has finitely many vertices and every trace weight is at least `1`. -/
theorem isGraded_wgraph_of_one_le (hfin : ∀ k, {v : L.PrincipalVertex | v.1 = k}.Finite)
    (h1 : ∀ v, 1 ≤ L.traceWeight v) : L.wgraph.IsGraded L.modulus where
  adj_comm := L.principalGraph.adj_comm
  finite_depth := hfin
  eigen v u h := (L.sum_adj_mul_traceWeight v u).2 h
  one_le_wt := h1
  depth_base := rfl
  eq_base v hv := by
    have hv' := (L.isMinimalProjection_out v hv).1
    refine L.eq_of_projectionEquiv_out hv rfl ?_
    show ProjectionEquiv (L.alg 0 0) v.2.out.1 L.principalGraph.base.2.out.1
    rw [L.eq_one_of_isMinimalProjection_alg_zero_zero hv', L.out_base_eq_one]
    exact ProjectionEquiv.refl _ (one_mem _) ⟨IsIdempotentElem.one, star_one 𝔄⟩
  wt_base := by
    show L.modulus ^ 0 * (L.tr L.principalGraph.base.2.out.1).re = 1
    rw [L.out_base_eq_one, L.tr_one, pow_zero, one_mul, Complex.one_re]
  exists_parent := L.exists_adj_ne_zero_of_fst_ne_zero

end LambdaLattice
