import Canon.Lemmas.SmallIndexSubfactors.Enumeration.CornerComposition
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.TwistedEdges
import Canon.Lemmas.Subfactor.Gap.ChainTrace
import Canon.Lemmas.Subfactor.Gap.CommonVertex

/-!
# The trace weights along the twisted edges

On the four-partite graph of a λ-lattice the trace weights form an eigenvector for the modulus
along the twisted edges too: the weights of the neighbours in the graph of a vertex of the dual
graph add up to `d` times its weight, and so do the weights of the neighbours in the dual graph of
a vertex of the graph. The second equation reads the representative of a vertex of depth `j` in
`A 1 (j + 2)` through the shift by two levels.

## Main results

* `SmallIndexSubfactors.sum_twistedAdj_mul_traceWeight`: the equation at a vertex of the dual graph.
* `SmallIndexSubfactors.projectionEquiv_mul_e_shift`: the shift of a projection one step up.
* `SmallIndexSubfactors.finrank_dual_corner_shift`: a corner of `A 1 (j + 2)` at a shifted
  projection.
-/

open Module

namespace SmallIndexSubfactors

open LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄)

/-- The trace of the projection that stands for a vertex one level above or below `k` is its
trace weight divided by `d ^ (k + 1)`. -/
theorem traceWeight_eq_pow_mul_tr_neighbourProjection {k : ℕ} {x : L.PrincipalVertex}
    (hx : x.1 = k + 1 ∨ k = x.1 + 1) :
    L.traceWeight x = L.modulus ^ (k + 1) * (L.tr (neighbourProjection L k x)).re := by
  rcases hx with h | h
  · rw [neighbourProjection_of_succ L h, traceWeight, ← h]
  · rw [neighbourProjection_of_pred L h, traceWeight, h,
      L.tr_mul_e (j := x.1 + 1) (by omega)
        (L.mem_alg_zero_of_le (by omega) (L.isMinimalProjection_out x rfl).1.1),
      L.inv_modulus_sq_eq_ofReal, Complex.re_ofReal_mul]
    have hd := L.modulus_pos.ne'
    field_simp
    ring

/-- **The eigenvector equation at a vertex of the dual graph.** The trace weights of the vertices
of the graph, counted with the twisted edges to `v`, add up to `d` times the trace weight of
`v`. -/
theorem sum_twistedAdj_mul_traceWeight (v : L.dual.PrincipalVertex) (u : Finset L.PrincipalVertex)
    (hu : ∀ x : L.PrincipalVertex, x.1 = v.1 + 1 ∨ v.1 = x.1 + 1 → x ∈ u) :
    ∑ x ∈ u, (twistedAdj L v x : ℝ) * L.traceWeight x =
      L.modulus * L.dual.traceWeight v := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, v.1 = k := ⟨v.1, rfl⟩
  rw [hk] at hu
  obtain ⟨hpB, hp⟩ := coe_out_mem_and_isStarProjection L v hk
  set F := u.filter fun x : L.PrincipalVertex => x.1 = k + 1 ∨ k = x.1 + 1
  have hmem : ∀ x, x ∈ F ↔ x ∈ u ∧ (x.1 = k + 1 ∨ k = x.1 + 1) := fun x => Finset.mem_filter
  have hsum := (L.sum_finrank_corner_mul_tr (k + 1) F (neighbourProjection L k)
    (fun x hx => isMinimalProjection_neighbourProjection L ((hmem x).1 hx).2)
    (fun x hx y hy => eq_of_projectionEquiv_neighbourProjection L ((hmem x).1 hx).2
      ((hmem y).1 hy).2)
    (L.alg_mono 1 (k + 1) 0 (k + 1) (Nat.zero_le 1) le_rfl hpB) hp).2 fun r hr hpr => by
      rcases exists_vertex_of_coe_mul_eq L v hk hr hpr with ⟨w, hw, he⟩ | ⟨w, hw, he⟩
      · exact ⟨w, (hmem w).2 ⟨hu w (Or.inl hw), Or.inl hw⟩,
          by rwa [neighbourProjection_of_succ L hw]⟩
      · exact ⟨w, (hmem w).2 ⟨hu w (Or.inr hw), Or.inr hw⟩,
          by rwa [neighbourProjection_of_pred L hw]⟩
  have hfilter : ∑ x ∈ F, (twistedAdj L v x : ℝ) * L.traceWeight x =
      ∑ x ∈ u, (twistedAdj L v x : ℝ) * L.traceWeight x :=
    Finset.sum_filter_of_ne fun x _ hne => by
      rw [← hk]
      exact fst_eq_of_twistedAdj_ne_zero L (Nat.cast_ne_zero.1 (left_ne_zero_of_mul hne))
  have hterm : ∀ x ∈ F, (twistedAdj L v x : ℝ) * L.traceWeight x = L.modulus ^ (k + 1) *
      ((finrank ℂ (L.corner (k + 1) ((v.2.out.1 : L.dualCarrier) : 𝔄)
        (neighbourProjection L k x)) : ℝ) * (L.tr (neighbourProjection L k x)).re) := by
    intro x hx
    have hadj : twistedAdj L v x = finrank ℂ (L.corner (k + 1)
        ((v.2.out.1 : L.dualCarrier) : 𝔄) (neighbourProjection L k x)) := by
      rcases ((hmem x).1 hx).2 with h | h
      · rw [neighbourProjection_of_succ L h, twistedAdj_eq_of_succ L hk h]
      · subst h
        rw [neighbourProjection_of_pred L rfl, twistedAdj_eq_of_pred L hk rfl]
    rw [traceWeight_eq_pow_mul_tr_neighbourProjection L ((hmem x).1 hx).2, hadj]
    ring
  have hpow : L.dual.modulus ^ v.1 = L.modulus ^ k := congrArg (fun l => L.modulus ^ l) hk
  rw [← hfilter, Finset.sum_congr rfl hterm, ← Finset.mul_sum, hsum, traceWeight, hpow]
  have htr : L.dual.tr v.2.out.1 = L.tr ((v.2.out.1 : L.dualCarrier) : 𝔄) := rfl
  rw [htr]
  ring

/-- For a projection `q` of `A 0 j` the word `e 1 ⋯ e (j + 1)` makes `q * e (j + 1)` and
`shift q * e 1` equivalent in `A 0 (j + 2)`. -/
theorem projectionEquiv_mul_e_shift (j : ℕ) {q : 𝔄} (hq : q ∈ L.alg 0 j)
    (hqq : IsStarProjection q) :
    ProjectionEquiv (L.alg 0 (j + 2)) (q * L.e (j + 1)) (L.shift q * L.e 1) := by
  have hd : (L.modulus : ℂ) ^ j * (L.modulus : ℂ) ^ j *
      ((L.modulus : ℂ)⁻¹ ^ 2) ^ j = 1 := by
    rw [← mul_pow, ← mul_pow, ← sq, ← mul_pow,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 L.modulus_pos.ne'), one_pow, one_pow]
  have hcs : star ((L.modulus : ℂ) ^ j) = (L.modulus : ℂ) ^ j := by simp
  have hu : L.asc 0 (j + 1) ∈ L.alg 0 (j + 2) := by
    have := L.asc_mem 0 (j + 1)
    rwa [Nat.zero_add] at this
  have hw1 : star (L.asc 0 (j + 1)) * L.asc 0 (j + 1) =
      ((L.modulus : ℂ)⁻¹ ^ 2) ^ j • L.e (j + 1) := by
    rw [L.star_asc_mul_asc 0 j, Nat.zero_add]
  have hw2 := (isShift_shift hq).smul_mul_e
  rw [Nat.zero_add] at hw2
  refine ⟨((L.modulus : ℂ) ^ j) • (L.asc 0 (j + 1) * q),
    (L.alg 0 (j + 2)).smul_mem (mul_mem hu (L.mem_alg_zero_of_le (by omega) hq)) _, ?_, ?_⟩
  · calc star (((L.modulus : ℂ) ^ j) • (L.asc 0 (j + 1) * q)) *
          (((L.modulus : ℂ) ^ j) • (L.asc 0 (j + 1) * q))
        = ((L.modulus : ℂ) ^ j * (L.modulus : ℂ) ^ j) •
            (q * (star (L.asc 0 (j + 1)) * L.asc 0 (j + 1)) * q) := by
          rw [star_smul, hcs, smul_mul_smul_comm, star_mul, hqq.isSelfAdjoint.star_eq]
          simp only [mul_assoc]
      _ = q * L.e (j + 1) := by
          rw [hw1, mul_smul_comm, smul_mul_assoc, smul_smul, hd, one_smul, mul_assoc,
            L.e_succ_mul_comm j hq, ← mul_assoc, hqq.isIdempotentElem.eq]
  · calc ((L.modulus : ℂ) ^ j) • (L.asc 0 (j + 1) * q) *
          star (((L.modulus : ℂ) ^ j) • (L.asc 0 (j + 1) * q))
        = ((L.modulus : ℂ) ^ j * (L.modulus : ℂ) ^ j) •
            (L.asc 0 (j + 1) * q * star (L.asc 0 (j + 1))) := by
          rw [star_smul, hcs, smul_mul_smul_comm, star_mul, hqq.isSelfAdjoint.star_eq,
            mul_assoc, ← mul_assoc q q, hqq.isIdempotentElem.eq]
          simp only [mul_assoc]
      _ = L.shift q * L.e 1 := by rw [← hw2, smul_smul, hd, one_smul]

/-- For a projection `q` of `A 0 j` and a self-adjoint element `P` of `A 1 (j + 2)`, the corner of
`A 1 (j + 2)` at `P` and the 2-shift of `q` has the dimension of the corner of `A 0 (j + 2)` at
`P` and `q * e (j + 1)`. -/
theorem finrank_dual_corner_shift (j : ℕ) {P : L.dualCarrier}
    (hP : P ∈ L.dual.alg 0 (j + 1)) {q : 𝔄} (hq : q ∈ L.alg 0 j) (hqq : IsStarProjection q)
    {Q : L.dualCarrier} (hQ : (Q : 𝔄) = L.shift q) :
    finrank ℂ (L.dual.corner (j + 1) P Q) =
      finrank ℂ (L.corner (j + 2) (P : 𝔄) (q * L.e (j + 1))) := by
  have hsh : L.shift q ∈ L.alg 2 (j + 2) := shift_mem hq
  have hsh1 : L.shift q ∈ L.alg 1 (j + 2) := L.alg_mono 2 _ 1 _ one_le_two le_rfl hsh
  have he1 := L.e_isStarProjection 1 le_rfl
  have hc := L.e_mul_comm_of_mem' le_rfl le_rfl hsh
  have hshp : IsStarProjection (L.shift q) := hqq.map (shiftHom (L := L))
  have hQe : IsStarProjection (L.shift q * L.e 1) := by
    refine ⟨?_, ?_⟩
    · change L.shift q * L.e 1 * (L.shift q * L.e 1) = L.shift q * L.e 1
      rw [mul_assoc, ← mul_assoc (L.e 1), hc, mul_assoc (L.shift q) (L.e 1),
        he1.isIdempotentElem.eq, ← mul_assoc, hshp.isIdempotentElem.eq]
    · change star (L.shift q * L.e 1) = L.shift q * L.e 1
      rw [star_mul, he1.isSelfAdjoint.star_eq, hshp.isSelfAdjoint.star_eq, hc]
  rw [L.finrank_corner_eq_of_projectionEquiv_right (j + 2) (P : 𝔄)
    (L.isStarProjection_mul_e j hq hqq) hQe (projectionEquiv_mul_e_shift L j hq hqq)]
  let f : L.dual.corner (j + 1) P Q →ₗ[ℂ] 𝔄 :=
    (LinearMap.mulRight ℂ (L.e 1)).comp
      (L.dualCarrier.subtype.toAlgHom.toLinearMap.comp (L.dual.corner (j + 1) P Q).subtype)
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun a h => Subtype.ext (Subtype.ext ?_)
    obtain ⟨x, hx, hax⟩ := (L.dual.mem_corner (j + 1)).1 a.2
    refine L.eq_zero_of_mul_e_eq_zero' (i := 1) (j := j + 2) le_rfl ?_ h
    show ((a : L.dualCarrier) : 𝔄) ∈ _
    rw [hax]
    change (P : 𝔄) * (x : 𝔄) * (Q : 𝔄) ∈ _
    rw [hQ]
    exact mul_mem (mul_mem hP hx) hsh1
  have hr : LinearMap.range f = L.corner (j + 2) (P : 𝔄) (L.shift q * L.e 1) := by
    refine le_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨a, rfl⟩
      obtain ⟨x, hx, hax⟩ := (L.dual.mem_corner (j + 1)).1 a.2
      refine (L.mem_corner (j + 2)).2
        ⟨(x : 𝔄), L.alg_mono 1 (j + 2) 0 (j + 2) (Nat.zero_le 1) le_rfl hx, ?_⟩
      change ((a : L.dualCarrier) : 𝔄) * L.e 1 = _
      rw [hax, ← mul_assoc]
      change (P : 𝔄) * (x : 𝔄) * (Q : 𝔄) * L.e 1 = _
      rw [hQ]
    · obtain ⟨a, ha, rfl⟩ := (L.mem_corner (j + 2)).1 hy
      obtain ⟨a', ha', hae⟩ := L.exists_mem_mul_e_eq' (i := 0) (m := j + 1) (by omega) ha
      obtain ⟨x, hx, hxa⟩ := L.exists_dualCarrier_eq (i := 0) (j := j + 1) ha'
      refine ⟨⟨P * x * Q, (L.dual.mem_corner (j + 1)).2 ⟨x, hx, rfl⟩⟩, ?_⟩
      change (P : 𝔄) * (x : 𝔄) * (Q : 𝔄) * L.e 1 = (P : 𝔄) * a * (L.shift q * L.e 1)
      rw [hxa, hQ, ← hc]
      simp only [mul_assoc]
      rw [← mul_assoc a (L.e 1), ← hae]
      simp only [mul_assoc, Nat.zero_add]
      rw [← hc]
  rw [← hr, LinearMap.finrank_range_of_inj hf]

/-- In the dual lattice the corner at the 2-shift of the representative of a vertex `w` of depth
`j` and a neighbouring vertex `x` has the dimension of the twisted edges between `x` and `w`. -/
theorem finrank_dual_corner_neighbour {j : ℕ} {w : L.PrincipalVertex} (hj : w.1 = j)
    {Q : L.dualCarrier} (hQp : IsStarProjection Q) (hQ : (Q : 𝔄) = L.shift w.2.out.1)
    {x : L.dual.PrincipalVertex} (hx : x.1 = j + 1 ∨ j = x.1 + 1) :
    finrank ℂ (L.dual.corner (j + 1) Q (neighbourProjection L.dual j x)) = twistedAdj L x w := by
  obtain ⟨hq, -⟩ := L.isMinimalProjection_out w hj
  have hN := isMinimalProjection_neighbourProjection L.dual hx
  rw [L.dual.finrank_corner_comm _ hQp.isSelfAdjoint.star_eq hN.2.1.isSelfAdjoint.star_eq,
    finrank_dual_corner_shift L j hN.1 hq.1 hq.2.1 hQ]
  rcases hx with h | h
  · rw [neighbourProjection_of_succ L.dual h]
    exact (twistedAdj_eq_of_pred L h hj).symm
  · subst h
    obtain ⟨hxB, -⟩ := coe_out_mem_and_isStarProjection L x (k := x.1) rfl
    rw [neighbourProjection_of_pred L.dual rfl]
    change finrank ℂ (L.corner _ (((x.2.out.1 : L.dualCarrier) : 𝔄) *
      ((L.dual.e (x.1 + 1) : L.dualCarrier) : 𝔄)) _) = _
    rw [L.dual_e (Nat.succ_le_succ (Nat.zero_le x.1)),
      finrank_corner_mul_e_mul_e L (x.1 + 1)
        (L.alg_mono 1 (x.1 + 1) 0 (x.1 + 1) (Nat.zero_le 1) le_rfl hxB) hq.1]
    exact (twistedAdj_eq_of_succ L rfl hj).symm

end SmallIndexSubfactors
