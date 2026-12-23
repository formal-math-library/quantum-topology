import Canon.Other.Proofs.Lemmas.LinearAlgebra.InertiaEigenvalues
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.RowDeterminant

/-!
# A basis of a symmetric matrix's kernel completed

A basis `x` of the kernel of a symmetric matrix `B` and a family `y` dual to it are completed by
vectors `w` so that the two determinants of `x, w` and of `-B w, y` have the sign of
`(-1) ^ (p + b ρ)`: `p` is the positive index of inertia, `b` the nullity, `ρ` the rank.
-/

noncomputable section

open Matrix Module Finset

namespace Canon

/-- Completing a basis of the kernel and one dual to it. -/
theorem exists_rowDet_kernel_complement {m b : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : B.IsHermitian) (x y : Fin b → Fin m → ℝ) (hx : ∀ i, B *ᵥ x i = 0)
    (hxy : ∀ i j, y i ⬝ᵥ x j = if i = j then 1 else 0)
    (hker : ∀ v, B *ᵥ v = 0 → v ∈ Submodule.span ℝ (Set.range x)) :
    ∃ (ρ : ℕ) (w : Fin ρ → Fin m → ℝ), b + ρ = m ∧
      0 < (-1) ^ (sigPos B.toQuadraticForm' + b * ρ) * rowDet (List.ofFn x ++ List.ofFn w) *
        rowDet (List.ofFn (fun i => -(B *ᵥ w i)) ++ List.ofFn y) := by
  classical
  set μ := hB.eigenvalues with hμ
  let ι := {i // μ i ≠ 0}
  obtain ⟨ρ, ⟨e⟩⟩ : ∃ ρ, Nonempty (Fin ρ ≃ ι) := ⟨_, ⟨(Fintype.equivFin ι).symm⟩⟩
  have hρ : Fintype.card ι = ρ := by rw [← Fintype.card_congr e, Fintype.card_fin]
  let w : Fin ρ → Fin m → ℝ := fun k => (hB.eigenvectorBasis (e k)).ofLp
  have hw : ∀ k, B *ᵥ w k = μ (e k) • w k := fun k => hB.mulVec_eigenvectorBasis _
  have hww : ∀ k l, w k ⬝ᵥ w l = if k = l then 1 else 0 := fun k l => by
    have h := (orthonormal_iff_ite.1 hB.eigenvectorBasis.orthonormal) (e l : Fin m) (e k)
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
    simpa [w, Subtype.val_inj, e.injective.eq_iff, eq_comm, dotProduct_comm] using h
  have hlin : LinearIndependent ℝ x := Fintype.linearIndependent_iff.2 fun c hc i => by
    have := congrArg (y i ⬝ᵥ ·) hc
    simpa [dotProduct_sum, hxy] using this
  have hdim : b + ρ = m := by
    have h := B.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    have hk : LinearMap.ker B.mulVecLin = Submodule.span ℝ (Set.range x) :=
      le_antisymm (fun v hv => hker v hv) (Submodule.span_le.2 (Set.range_subset_iff.2 hx))
    rw [hk, finrank_span_eq_card hlin, Fintype.card_fin] at h
    have hr : B.rank = Fintype.card ι := hB.rank_eq_card_non_zero_eigs
    rw [Matrix.rank] at hr
    omega
  refine ⟨_, w, hdim, ?_⟩
  subst hdim
  set v : Fin ρ → Fin (b + ρ) → ℝ := fun i => -(B *ᵥ w i) with hv
  have hswap := rowDet_swap [] (List.ofFn v) (List.ofFn y) []
  simp only [List.nil_append, List.append_nil, List.length_ofFn] at hswap
  rw [hswap, ← List.ofFn_fin_append, ← List.ofFn_fin_append, rowDet_ofFn _ rfl,
    rowDet_ofFn _ rfl]
  simp only [Fin.cast_eq_self]
  set X : Matrix (Fin (b + ρ)) (Fin (b + ρ)) ℝ := Matrix.of fun i => Fin.append x w i
  set Y : Matrix (Fin (b + ρ)) (Fin (b + ρ)) ℝ := Matrix.of fun i => Fin.append y v i
  have hYX : Y * Xᵀ = (fromBlocks 1 (Matrix.of fun i k => y i ⬝ᵥ w k) 0
      (diagonal fun k => -μ (e k))).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
    ext i j
    rw [Matrix.mul_apply, submatrix_apply]
    show Fin.append y v i ⬝ᵥ Fin.append x w j = _
    cases i using Fin.addCases with
    | left i => cases j using Fin.addCases <;> simp [hxy, Matrix.one_apply]
    | right k =>
      cases j using Fin.addCases with
      | left j =>
        simp [v, dotProduct_comm (B *ᵥ w k), Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          show Bᵀ = B by simpa using hB.eq, hx]
      | right l =>
        rcases eq_or_ne k l with rfl | h <;> simp [v, *]
  have hdet : X.det * Y.det = ∏ k, -μ (e k) := by
    rw [mul_comm, ← det_transpose X, ← det_mul, hYX, det_submatrix_equiv_self,
      det_fromBlocks_zero₂₁, det_one, one_mul, det_diagonal]
  have hp : sigPos B.toQuadraticForm' = #{k | 0 < μ (e k)} := by
    rw [(sigPos_sigNeg_eq_ncard_eigenvalues hB).1, ← hμ, Set.ncard_eq_toFinset_card',
      Set.toFinset_ofPred]
    refine (card_bij (fun k _ => (e k : Fin (b + ρ))) (by simp)
      (fun k _ l _ h => e.injective (Subtype.ext h)) fun i hi => ?_).symm
    obtain ⟨k, hk⟩ := e.surjective ⟨i, ((mem_filter.1 hi).2).ne'⟩
    exact ⟨k, by simpa [hk] using hi, by rw [hk]⟩
  have hsq : ((-1 : ℝ) ^ (b * ρ)) * (-1) ^ (ρ * b) = 1 := by
    rw [mul_comm ρ b, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩]
  calc (0 : ℝ) < ∏ k, (if 0 < μ (e k) then -1 else 1) * -μ (e k) := prod_pos fun k _ => by
        rcases lt_trichotomy 0 (μ (e k)) with h | h | h
        · simp [h]
        · exact absurd h.symm (e k).2
        · simp [h.not_gt, h]
    _ = _ := by
        rw [prod_mul_distrib, ← hdet, prod_ite, prod_const, prod_const_one, mul_one, ← hp,
          pow_add]
        linear_combination -((-1 : ℝ) ^ sigPos B.toQuadraticForm' * X.det * Y.det) * hsq

end Canon

end
