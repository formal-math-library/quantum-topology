import Canon.Lemmas.LambdaLattice.PrincipalGraph
import Mathlib.RingTheory.Noetherian.Basic

/-!
# The principal graph of a λ-lattice has finitely many vertices of each depth

The chosen representatives of the vertices of depth `k` are pairwise inequivalent minimal
projections of the finite-dimensional algebra `A 0 k`. Inequivalent minimal projections are
orthogonal, so the representatives are linearly independent, and there are finitely many of them.
-/

namespace LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- The chosen representatives of two distinct vertices of the same depth are orthogonal. -/
theorem out_mul_out_eq_zero (L : LambdaLattice 𝔄) {v w : L.PrincipalVertex} {k : ℕ}
    (hv : v.1 = k) (hw : w.1 = k) (hvw : v ≠ w) : v.2.out.1 * w.2.out.1 = 0 := by
  have hbot := L.corner_eq_bot_of_not_projectionEquiv k (L.isMinimalProjection_out v hv).1
    (L.isMinimalProjection_out w hw).1 fun he => hvw (L.eq_of_projectionEquiv_out hv hw he)
  have hmem : v.2.out.1 * 1 * w.2.out.1 ∈ L.corner k v.2.out.1 w.2.out.1 :=
    (L.mem_corner k).2 ⟨1, one_mem _, rfl⟩
  rwa [hbot, Submodule.mem_bot, mul_one] at hmem

/-- The chosen representatives of the vertices of depth `k` are linearly independent. -/
theorem linearIndependent_out (L : LambdaLattice 𝔄) (k : ℕ) :
    LinearIndependent ℂ fun v : {v : L.PrincipalVertex // v.1 = k} => v.1.2.out.1 := by
  classical
  rw [linearIndependent_iff']
  intro s g hg v hv
  have hp := (L.isMinimalProjection_out v.1 v.2).1
  have h1 : v.1.2.out.1 * ∑ w ∈ s, g w • w.1.2.out.1 = g v • v.1.2.out.1 := by
    rw [Finset.mul_sum, Finset.sum_eq_single_of_mem v hv]
    · rw [mul_smul_comm, hp.2.1.isIdempotentElem.eq]
    · intro w _ hwv
      rw [mul_smul_comm, L.out_mul_out_eq_zero v.2 w.2 fun h => hwv (Subtype.ext h.symm),
        smul_zero]
  rw [hg, mul_zero] at h1
  exact (smul_eq_zero.1 h1.symm).resolve_right hp.2.2.1

/-- The principal graph of a λ-lattice has finitely many vertices of each depth. -/
theorem finite_setOf_fst_eq (L : LambdaLattice 𝔄) (k : ℕ) :
    {v : L.PrincipalVertex | v.1 = k}.Finite := by
  have := L.alg_finite 0 k
  have hli : LinearIndependent ℂ fun v : {v : L.PrincipalVertex // v.1 = k} =>
      (⟨v.1.2.out.1, (L.isMinimalProjection_out v.1 v.2).1.1⟩ : L.alg 0 k) :=
    LinearIndependent.of_comp (L.alg 0 k).subtype.toAlgHom.toLinearMap (L.linearIndependent_out k)
  exact hli.finite_of_isNoetherian

end LambdaLattice
