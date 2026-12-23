import Canon.Models.QuantumSl2H.RibbonSum


noncomputable section

open PowerSeries

namespace UhSl2

namespace RibbonAlg

theorem expQ_zero : expQ 0 = 1 := by
  ext n
  rcases n with _ | n <;> simp [expQ, coeff_one]

theorem qFact_one : qFact 1 = 1 := by
  have hv : expQ (((1 : ℤ) : ℚ) / 8) - expQ (-((1 : ℤ) : ℚ) / 8) = vDiff := by
    norm_num [vDiff]
  rw [qFact, Finset.prod_range_one, Nat.cast_zero, zero_add, qInt, hv]
  exact PowerSeries.mul_inv_cancel _ (by
    rw [← coeff_zero_eq_constantCoeff_apply, Deform.coeff_zero_divX_vDiff]; norm_num)

theorem thetaCoeff_zero : thetaCoeff 0 = 1 := by
  simp [thetaCoeff, qFact, expQ_zero]

theorem thetaCoeff_one : thetaCoeff 1 = vDiff := by
  simp [thetaCoeff, qFact_one, expQ_zero]

theorem coeff_thetaCoeff_of_lt {k m : ℕ} (h : k < m) : coeff k (thetaCoeff m) = 0 :=
  (X_pow_dvd_iff.1 (X_pow_dvd_thetaCoeff m)) k h

theorem coeff_smul' (c : ℚ⟦X⟧) (y : UU) (k : ℕ) :
    coeff k (c • y) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, algebraMap ℚ U (coeff p.1 c) * coeff p.2 y := by
  rw [Topo.smul_eq, coeff_mul]
  simp [coeff_map]

theorem constantCoeff_expH (s : ℚ) : constantCoeff (expH s) = 1 := by
  simp [← coeff_zero_eq_constantCoeff_apply, expH]

theorem constantCoeff_gaussU : constantCoeff gaussU = 1 := by
  simp [← coeff_zero_eq_constantCoeff_apply, gaussU, evalU]

theorem constantCoeff_Fq : constantCoeff Fq = fU := by
  rw [Fq, map_mul, ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
    Deform.coeff_zero_Phi, mul_one]
  simp [Fc, gen]

theorem coeff_one_Kinv : coeff 1 Kinv = (-1 / 8 : ℚ) • hU := by
  simp [expH]

theorem coeff_one_gaussU : coeff 1 gaussU = (-1 / 16 : ℚ) • hU ^ 2 := by
  simp [gaussU, evalU, coeff_rescale, coeff_exp]

theorem constantCoeff_E : constantCoeff E = eU := by
  rw [E, gen, constantCoeff_C]

theorem coeff_ribbonSum_two {k : ℕ} (hk : k < 2) : coeff k (ribbonSum 2) = coeff k expCas := by
  have t2 : ∀ i < 2, coeff i (thetaCoeff 2) = 0 := fun i hi => coeff_thetaCoeff_of_lt hi
  rw [coeff_expCas]
  interval_cases k
  · simp only [ribbonSum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, map_add,
      coeff_smul', Finset.Nat.antidiagonal_zero, Finset.sum_singleton, t2 0 (by norm_num),
      thetaCoeff_zero, thetaCoeff_one]
    simp [coeff_zero_eq_constantCoeff_apply, constantCoeff_Fq, constantCoeff_expH,
      constantCoeff_gaussU, vDiff, expQ]
  · simp only [ribbonSum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, map_add,
      coeff_smul', Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, t2 0 (by norm_num),
      t2 1 (by norm_num), thetaCoeff_zero, thetaCoeff_one, coeff_mul]
    simp [coeff_zero_eq_constantCoeff_apply, constantCoeff_Fq, constantCoeff_expH,
      constantCoeff_gaussU, coeff_one_Kinv, coeff_one_gaussU, constantCoeff_E, vDiff, expQ,
      coeff_one, -UniversalEnvelopingAlgebra.ι_apply]
    rw [casU, ← map_sub, ← Algebra.smul_def, mul_add, ← sq, mul_two]
    module

theorem coeff_ribbonElement_lt_two {𝓗 : TopologicalHopfAlgebra ℚ UU} (hS : AntipodeHyp 𝓗)
    {k : ℕ} (hk : k < 2) : coeff k (𝓗.ribbonElement rMat balancedUnit) = coeff k expCas := by
  rw [coeff_ribbonElement_sum hS hk, coeff_ribbonSum_two hk]

theorem constantCoeff_H : constantCoeff H = hU := by
  rw [H, gen, constantCoeff_C]

theorem constantCoeff_expCas : constantCoeff expCas = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_expCas]
  simp

theorem coeff_drinfeldTrunc_two {k : ℕ} (hk : k < 2) :
    coeff k (drinfeldTrunc 2) = coeff k (Kinv * expCas) := by
  have t2 : ∀ i < 2, coeff i (thetaCoeff 2) = 0 := fun i hi => coeff_thetaCoeff_of_lt hi
  interval_cases k
  · simp only [drinfeldTrunc, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, map_add,
      coeff_smul', Finset.Nat.antidiagonal_zero, Finset.sum_singleton, coeff_mul]
    simp [coeff_zero_eq_constantCoeff_apply, constantCoeff_Fq, constantCoeff_expH,
      thetaCoeff_zero, thetaCoeff_one, t2 0 (by norm_num), vDiff, expQ, constantCoeff_expCas]
  · simp only [drinfeldTrunc, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, map_add,
      coeff_smul', Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_mul]
    simp [coeff_zero_eq_constantCoeff_apply, constantCoeff_Fq, constantCoeff_expH,
      thetaCoeff_zero, thetaCoeff_one, t2 0 (by norm_num), t2 1 (by norm_num), vDiff, expQ,
      coeff_one, coeff_one_Kinv, constantCoeff_E, constantCoeff_H, coeff_expCas,
      constantCoeff_expCas, -UniversalEnvelopingAlgebra.ι_apply]
    rw [casU, ← map_sub, ← Algebra.smul_def, ← Algebra.smul_def, sub_eq_iff_eq_add.1 eU_mul_fU,
      mul_add, mul_two]
    module

theorem coeff_drinfeldElement_lt_two {𝓗 : TopologicalHopfAlgebra ℚ UU} (hS : AntipodeHyp 𝓗)
    {k : ℕ} (hk : k < 2) : coeff k (𝓗.drinfeldElement rMat) = coeff k (Kinv * expCas) := by
  rw [coeff_drinfeldElement_eq hS hk, coeff_drinfeldTrunc_two hk]

theorem isUnit_of_constantCoeff_eq_one {x : UU} (hx : constantCoeff x = 1) : IsUnit x := by
  have h : constantCoeff x = ((1 : Uˣ) : U) := by rw [hx, Units.val_one]
  exact ⟨⟨x, invOfUnit x 1, mul_invOfUnit x 1 h, invOfUnit_mul x 1 h⟩, rfl⟩

theorem ribbonElement_isUnit {𝓗 : TopologicalHopfAlgebra ℚ UU} (hS : AntipodeHyp 𝓗) :
    IsUnit (𝓗.ribbonElement rMat balancedUnit) := by
  refine isUnit_of_constantCoeff_eq_one ?_
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_ribbonElement_lt_two hS (by norm_num),
    coeff_zero_eq_constantCoeff_apply, constantCoeff_expCas]

theorem drinfeldElement_isUnit {𝓗 : TopologicalHopfAlgebra ℚ UU} (hS : AntipodeHyp 𝓗) :
    IsUnit (𝓗.drinfeldElement rMat) := by
  refine isUnit_of_constantCoeff_eq_one ?_
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_drinfeldElement_lt_two hS (by norm_num),
    coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_expCas, constantCoeff_expH,
    mul_one]

end RibbonAlg

end UhSl2
