import Canon.Models.QuantumSl2H.RibbonAlg


noncomputable section

open TensorProduct PowerSeries CompletedTensorProduct

namespace UhSl2

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries ℚ)}

namespace RibbonAlg

def gaussU : UU := evalU (hU ^ 2) (rescale (-1 / 16 : ℚ) (exp ℚ))

def ribbonSum (N : ℕ) : UU :=
  ∑ m ∈ Finset.range (N + 1), thetaCoeff m • ((-(Fq * K)) ^ m * (gaussU * Kinv) * E ^ m)

def gaussTrunc (N : ℕ) : UU :=
  ∑ j ∈ Finset.range (N + 1), (X ^ j * C ((1 / 16 : ℚ) ^ j / j.factorial)) • ((-H) ^ j * H ^ j)

theorem commute_Kinv_H : Commute Kinv H :=
  commute_of_coeff fun i j => by
    simp only [expH, coeff_mk, H, gen, coeff_C]
    split_ifs
    · exact ((Commute.refl hU).pow_left i).smul_left _
    · exact Commute.zero_right _

theorem ribbonTrunc_eq (N : ℕ) : ribbonTrunc N = ∑ m ∈ Finset.range (N + 1),
    thetaCoeff m • ((-(Fq * K)) ^ m * (gaussTrunc N * Kinv) * E ^ m) := by
  rw [ribbonTrunc, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [gaussTrunc, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, mul_comm (thetaCoeff m)]
  congr 1
  rw [mul_assoc _ Kinv, ← mul_assoc Kinv, (commute_Kinv_H.pow_right j).eq]
  simp only [mul_assoc]

theorem coeff_smul_C (c : ℚ) (j k : ℕ) (u : U) :
    coeff k ((X ^ j * C c : ℚ⟦X⟧) • (C u : UU)) = if k = j then c • u else 0 := by
  rw [Topo.smul_eq, map_mul (PowerSeries.map (algebraMap ℚ U)),
    map_pow (PowerSeries.map (algebraMap ℚ U)), map_X, map_C, mul_assoc, ← map_mul,
    coeff_X_pow_mul', coeff_C, Algebra.smul_def]
  split_ifs <;> first | rfl | omega

theorem coeff_gaussTrunc {k N : ℕ} (hk : k < N + 1) : coeff k (gaussTrunc N) = coeff k gaussU := by
  have e : ∀ j, (-H) ^ j * H ^ j = C ((-hU) ^ j * hU ^ j) := fun j => by
    rw [map_mul, map_pow, map_pow, map_neg]
    rfl
  simp only [gaussTrunc, map_sum, e, coeff_smul_C]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 hk)]
  simp only [gaussU, evalU, coeff_mk, coeff_rescale, coeff_exp]
  rw [show -hU = (-1 : ℚ) • hU by rw [neg_one_smul], smul_pow, smul_mul_assoc, smul_smul,
    ← pow_add, ← pow_mul, Algebra.algebraMap_self, RingHom.id_apply, ← two_mul,
    show (-1 / 16 : ℚ) = (1 / 16) * (-1) by norm_num, mul_pow]
  congr 1
  ring

theorem coeff_ribbonElement_sum {𝓗 : TopologicalHopfAlgebra ℚ UU} (hS : AntipodeHyp 𝓗)
    {k N : ℕ} (hk : k < N) :
    coeff k (𝓗.ribbonElement rMat balancedUnit) = coeff k (ribbonSum N) := by
  rw [coeff_ribbonElement_eq hS hk, ribbonTrunc_eq, ribbonSum, ← sub_eq_zero, ← map_sub,
    ← Finset.sum_sub_distrib]
  have hg : gaussTrunc N - gaussU ∈ (𝔥 ^ N • ⊤ : Submodule ℚ⟦X⟧ UU) :=
    (mem_pow_smul_top_iff N _).2 fun i hi => by
      rw [map_sub, coeff_gaussTrunc (by omega), sub_self]
  refine (mem_pow_smul_top_iff N _).1 (Submodule.sum_mem _ fun m _ => ?_) k hk
  rw [← smul_sub, ← sub_mul, ← mul_sub, ← sub_mul]
  exact Submodule.smul_mem _ _ (Completed.mul_mem_left
    (Completed.mul_mem_right _ (Completed.mul_mem_left hg _)) _)

theorem ribbonElement_eq_mk {𝓗 : TopologicalHopfAlgebra ℚ UU} (hS : AntipodeHyp 𝓗) :
    𝓗.ribbonElement rMat balancedUnit = mk fun k => coeff k (ribbonSum (k + 1)) := by
  ext k
  rw [coeff_mk, coeff_ribbonElement_sum hS (Nat.lt_succ_self k)]


variable (𝓗 : TopologicalHopfAlgebra ℚ UU)

def drinfeldMap : UU ⊗[ℚ⟦X⟧] UU →ₗ[ℚ⟦X⟧] UU :=
  LinearMap.mul' ℚ⟦X⟧ UU ∘ₗ TensorProduct.map 𝓗.antipode LinearMap.id ∘ₗ
    (TensorProduct.comm _ UU UU).toLinearMap

def drinfeldMapC : UU ⊗̂[ℚ] UU →ₗ[ℚ⟦X⟧] UU :=
  𝓗.mul ∘ₗ tensorMap (AdicCompletion.of 𝔥 UU ∘ₗ 𝓗.antipode) (AdicCompletion.of 𝔥 UU) ∘ₗ
    CompletedTensorProduct.map (TensorProduct.comm _ UU UU).toLinearMap

theorem drinfeldMapC_of (t : UU ⊗[ℚ⟦X⟧] UU) :
    drinfeldMapC 𝓗 (AdicCompletion.of 𝔥 _ t) = drinfeldMap 𝓗 t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | tmul a b =>
    rw [drinfeldMapC, LinearMap.comp_apply, LinearMap.comp_apply, cmap_of, LinearEquiv.coe_coe,
      TensorProduct.comm_tmul, tensorMap, extend_of, LinearMap.comp_apply,
      TensorProduct.map_tmul, LinearMap.comp_apply, Completed.tensor_of_tmul_of, mul_of]
    rfl

def drinfeldTrunc (N : ℕ) : UU :=
  ∑ j ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1),
    (X ^ j * C ((1 / 16 : ℚ) ^ j / j.factorial) * thetaCoeff m) •
      ((-(Kinv * E)) ^ m * (-H) ^ j * (H ^ j * Fq ^ m))

theorem drinfeldMap_rTrunc {𝓗 : TopologicalHopfAlgebra ℚ UU} (hS : AntipodeHyp 𝓗) (N : ℕ) :
    drinfeldMap 𝓗 (rTrunc Fq N) = drinfeldTrunc N := by
  simp only [rTrunc, drinfeldTrunc, map_sum, map_smul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
  congr 1
  simp only [drinfeldMap, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.comm_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.id_apply,
    hS.mul, hS.map_pow, hS.gen.1, hS.gen.2.1]

theorem coeff_drinfeldElement_eq {𝓗 : TopologicalHopfAlgebra ℚ UU} (hS : AntipodeHyp 𝓗)
    {k N : ℕ} (hk : k < N) :
    coeff k (𝓗.drinfeldElement rMat) = coeff k (drinfeldTrunc N) := by
  have e : 𝓗.drinfeldElement rMat = drinfeldMapC 𝓗 rMat := rfl
  rw [e, ← drinfeldMap_rTrunc hS, ← drinfeldMapC_of, ← sub_eq_zero, ← map_sub, ← map_sub]
  exact (mem_pow_smul_top_iff N _).1
    (Completed.map_mem_pow_smul_top (drinfeldMapC 𝓗) (rMat_sub_mem N)) k hk

end RibbonAlg

end UhSl2
