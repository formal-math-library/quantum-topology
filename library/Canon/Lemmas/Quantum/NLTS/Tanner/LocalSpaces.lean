import Canon.Lemmas.Quantum.NLTS.Tanner.ProductExpansion
import Canon.Lemmas.Quantum.NLTS.LocalCode.Expansion
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The local spaces of a pair of check matrices

Product expansion of the kernels of two check matrices in the form used on the square complex, and
generators of the product code of a dual pair.

## Main results

* `QuantumTanner.productExpanding_ker`: product expansion of the kernels.
* `QuantumTanner.exists_coeff_of_mem_inf`: the product code is spanned by products of rows.
-/

open Finset Matrix

namespace QuantumTanner

variable {F ι ρ ρ' σ σ' : Type*} [Field F] [Fintype ι]

/-- An array as a matrix. -/
def toMatrix (M : ι × ι → F) : Matrix ι ι F := Matrix.of fun i j => M (i, j)

/-- An array lies in the column space of a kernel exactly when the check matrix annihilates it. -/
theorem mem_colSpace_ker {H : Matrix ρ ι F} {M : ι × ι → F} :
    M ∈ colSpace (LinearMap.ker H.mulVecLin) ↔ H * toMatrix M = 0 := by
  simp only [mem_colSpace, LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff, ← Matrix.ext_iff,
    mulVec, dotProduct, Matrix.mul_apply, toMatrix, of_apply, Pi.zero_apply, Matrix.zero_apply]
  exact forall_comm

/-- An array lies in the row space of a kernel exactly when the transposed check matrix
annihilates it from the right. -/
theorem mem_rowSpace_ker {H : Matrix ρ ι F} {M : ι × ι → F} :
    M ∈ rowSpace (LinearMap.ker H.mulVecLin) ↔ toMatrix M * Hᵀ = 0 := by
  simp only [mem_rowSpace, LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff, ← Matrix.ext_iff,
    mulVec, dotProduct, Matrix.mul_apply, transpose_apply, toMatrix, of_apply, Pi.zero_apply,
    Matrix.zero_apply, mul_comm]

variable [DecidableEq F]

/-- Product expansion of two check matrices gives product expansion of their kernels. -/
theorem productExpanding_ker {HA : Matrix ρ ι F} {HB : Matrix ρ' ι F} {κ : ℝ}
    (h : Quantum.NLTS.IsProductExpanding κ HA HB) :
    ProductExpanding (LinearMap.ker HA.mulVecLin) (LinearMap.ker HB.mulVecLin)
      (κ * Fintype.card ι) := by
  intro c hc r hr
  have hsum : HA * toMatrix (c + r) * HBᵀ = 0 := by
    have : toMatrix (c + r) = toMatrix c + toMatrix r := rfl
    rw [this, Matrix.mul_add, mem_colSpace_ker.1 hc, zero_add, Matrix.mul_assoc,
      mem_rowSpace_ker.1 hr, Matrix.mul_zero]
  obtain ⟨X, Y, he, hX, hY, hle⟩ := h _ hsum
  refine ⟨fun p => X p.1 p.2, mem_colSpace_ker.2 hX, fun p => Y p.1 p.2,
    mem_rowSpace_ker.2 hY, ?_, le_trans (le_of_eq ?_) (hle.trans (le_of_eq ?_))⟩
  · funext p
    exact (congrFun (congrFun he p.1) p.2).symm
  · rw [Nat.cast_add]
    congr 3 <;> rw [← Set.ncard_coe_finset] <;> simp [colSupport, rowSupport]
  · rw [hammingNorm, ← Set.ncard_coe_finset]
    simp [toMatrix]

omit [DecidableEq F] in
/-- An array annihilated by `HA ⊗ HB` is a sum of a column and a row array of the kernels. -/
theorem mem_sup_of_mul_mul_eq_zero {HA : Matrix ρ ι F} {HB : Matrix ρ' ι F} {κ : ℝ}
    (h : Quantum.NLTS.IsProductExpanding κ HA HB) {M : ι × ι → F}
    (hM : HA * toMatrix M * HBᵀ = 0) :
    M ∈ colSpace (LinearMap.ker HA.mulVecLin) ⊔ rowSpace (LinearMap.ker HB.mulVecLin) := by
  obtain ⟨X, Y, he, hX, hY, -⟩ := h _ hM
  refine Submodule.mem_sup.2 ⟨fun p => X p.1 p.2, mem_colSpace_ker.2 hX, fun p => Y p.1 p.2,
    mem_rowSpace_ker.2 hY, ?_⟩
  funext p
  exact (congrFun (congrFun he p.1) p.2).symm

omit [DecidableEq F] in
/-- An array in both spaces is a combination of products of rows of the dual check matrices. -/
theorem exists_coeff_of_mem_inf [Fintype ρ] [Fintype ρ'] [Fintype σ] [Fintype σ']
    [DecidableEq ι]
    {HA : Matrix ρ ι F} {HA' : Matrix σ ι F} {HB : Matrix ρ' ι F} {HB' : Matrix σ' ι F}
    (hA : Quantum.NLTS.IsDualPair HA HA') (hB : Quantum.NLTS.IsDualPair HB HB') {t : ι × ι → F}
    (ht : t ∈ colSpace (LinearMap.ker HA.mulVecLin) ⊓ rowSpace (LinearMap.ker HB.mulVecLin)) :
    ∃ U : Matrix σ σ' F, toMatrix t = HA'ᵀ * U * HB' := by
  classical
  obtain ⟨htc, htr⟩ := ht
  let L : (σ → F) →ₗ[F] (ι → F) := HA'ᵀ.mulVecLin
  obtain ⟨s₀, hs₀⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  obtain ⟨s, hs⟩ := LinearMap.exists_extend s₀
  have hsec : ∀ v ∈ LinearMap.range L, HA'ᵀ *ᵥ (LinearMap.toMatrix' s *ᵥ v) = v := by
    intro v hv
    have h1 := LinearMap.congr_fun hs ⟨v, hv⟩
    have h2 := congrArg Subtype.val (LinearMap.congr_fun hs₀ ⟨v, hv⟩)
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h1
    simp only [LinearMap.comp_apply, LinearMap.id_coe, id_eq, LinearMap.codRestrict_apply,
      LinearMap.rangeRestrict, L, Matrix.mulVecLin_apply] at h2
    rw [LinearMap.toMatrix'_mulVec, h1]
    exact h2
  have hrange : ∀ b, (fun a => t (a, b)) ∈ LinearMap.range L := fun b => by
    obtain ⟨y, hy⟩ := hA.exists_of_mulVec_eq_zero _ (htc b)
    exact ⟨y, hy⟩
  choose z hz using fun a => hB.exists_of_mulVec_eq_zero _ (htr a)
  refine ⟨LinearMap.toMatrix' s * Matrix.of z, ?_⟩
  have h1 : Matrix.of z * HB' = toMatrix t := by
    ext a b
    have := congrFun (hz a) b
    simp only [mulVec, dotProduct, transpose_apply] at this
    simp [Matrix.mul_apply, toMatrix, ← this, mul_comm]
  have h2 : HA'ᵀ * LinearMap.toMatrix' s * toMatrix t = toMatrix t := by
    ext a b
    have := congrFun (hsec _ (hrange b)) a
    rw [mulVec_mulVec] at this
    exact this
  rw [Matrix.mul_assoc, Matrix.mul_assoc, h1, ← Matrix.mul_assoc]
  exact h2.symm

end QuantumTanner
