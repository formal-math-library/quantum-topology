/-
The dual of the complement of a smaller space of residual fields is acyclic.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Splitting

/-!
# The dual of the complement of a reduction

The `A`-fields of the complement of a smaller space of residual fields form an acyclic complex.  By
duality so do the `B`-fields that pair to zero with the smaller space.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {W W' : ResidualSpace P}
  {M : Bool → W'.Res → W.Res → ℝ}

/-- **The dual of the complement is acyclic.**  A cocycle that pairs to zero with the image of the
smaller space is the differential of a vector that pairs to zero with it. -/
theorem exists_primitive_of_pairing_eq_zero (hM : IsResidualReduction W W' M) {q : ℕ}
    {b : W.Res → ℝ} (hb : IsHomogeneous W q b) (hd : differentialB W b = 0)
    (hbM : ∀ t, ∑ r, M true t r * b r = 0) :
    ∃ c, IsHomogeneous W (q + 1) c ∧ (∀ t, ∑ r, M true t r * c r = 0) ∧
      differentialB W c = b := by
  obtain ⟨S⟩ := exists_splitting hM
  let φ : (W.Res → ℝ) →ₗ[ℝ] ℝ := ∑ r, b r • LinearMap.proj r
  have hφ : ∀ a, φ a = ∑ r, a r * b r := fun a => by simp [φ, mul_comm]
  have hφd : ∀ a, φ (differentialA W a) = 0 := fun a => by
    simp only [hφ, differentialA_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    simp only [mul_assoc, ← Finset.mul_sum, ← differentialB_apply, hd, Pi.zero_apply, mul_zero]
  let ψ : (W.Res → ℝ) →ₗ[ℝ] ℝ :=
    S.basis.constr ℝ (Sum.elim 0 (Sum.elim 0 fun u => φ (S.basis (Sum.inr (Sum.inl u)))))
  have hψM : ∀ t, ψ (M true t) = 0 := fun t => by
    rw [← S.basis_inl, Basis.constr_basis, Sum.elim_inl, Pi.zero_apply]
  have hψ : ψ ∘ₗ differentialA W = φ := S.basis.ext fun i => by
    rw [LinearMap.comp_apply]
    obtain t | u | u := i
    · rw [S.basis_inl, hφ, hbM, show differentialA W (M true t) =
        ∑ u, W'.differential t u • M true u from funext fun s => by
          simp [differentialA_apply, hM.2.2.1], map_sum]
      exact Finset.sum_eq_zero fun u _ => by rw [map_smul, hψM, smul_zero]
    · rw [S.differential_basis, Basis.constr_basis, Sum.elim_inr, Sum.elim_inr]
    · rw [← S.differential_basis, hφd, differentialA_differentialA, map_zero]
  have hψc : ∀ a, ψ a = ∑ r, a r * ψ (Pi.single r 1) := fun a => by
    conv_lhs => rw [pi_eq_sum_univ' a]
    simp
  refine ⟨degreePart W (q + 1) fun r => ψ (Pi.single r 1), isHomogeneous_degreePart _ _,
    fun t => ?_, funext fun r => ?_⟩
  · by_cases ht : W'.deg t = q + 1
    · rw [← hψM t, hψc]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [degreePart_apply]
      split_ifs with hr
      · rfl
      · rw [hM.1 _ t r fun e => hr (e.trans ht), zero_mul, zero_mul]
    · refine Finset.sum_eq_zero fun r _ => ?_
      rw [degreePart_apply]
      split_ifs with hr
      · rw [hM.1 _ t r fun e => ht (e.symm.trans hr), zero_mul]
      · rw [mul_zero]
  · rw [differentialB_apply]
    by_cases hr : W.deg r = q
    · have h := LinearMap.congr_fun hψ (Pi.single r 1)
      rw [LinearMap.comp_apply, hφ, hψc] at h
      simp only [differentialA_apply, Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
      rw [← h]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [degreePart_apply]
      split_ifs with hs
      · rfl
      · rw [W.differential_eq_zero r s fun e => hs (by omega), zero_mul, zero_mul]
    · rw [hb r hr]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [degreePart_apply]
      split_ifs with hs
      · rw [W.differential_eq_zero r s fun e => hr (by omega), zero_mul]
      · rw [mul_zero]

end QuantisationTheory.BVBFV
