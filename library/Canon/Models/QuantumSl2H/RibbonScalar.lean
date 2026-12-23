import Canon.Models.QuantumSl2H.RibbonScalarRefl


noncomputable section

open PowerSeries

namespace UhSl2

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries ℚ)}

namespace RibbonScalar

theorem ev_mem_of_dvd {N : ℕ} {p : PR⟦X⟧} (hp : (X : PR⟦X⟧) ^ N ∣ p) :
    ev p ∈ (𝔥 ^ N • ⊤ : Submodule ℚ⟦X⟧ UU) := by
  obtain ⟨q, rfl⟩ := hp
  refine (mem_pow_smul_top_iff _ _).2 fun k hk => ?_
  rw [ev_X_pow_mul, coeff_X_pow_mul', if_neg (by omega)]

theorem ribbonR_sub_dvd (N : ℕ) : (X : PR⟦X⟧) ^ N ∣ ribbonR N - expR :=
  ribbonR_sub_dvd_of (teleStep_of psiDiff) N

theorem drinfeldR_sub_dvd (N : ℕ) :
    (X : PR⟦X⟧) ^ N ∣ drinfeldR N - expX (-1 / 8) * expR := by
  have h := map_dvd reflS (ribbonR_sub_dvd N)
  rw [map_pow, reflS, map_X, ← reflS, map_sub, reflS_ribbonR, reflS_expR] at h
  have h2 := h.mul_left (expX (-1 / 8))
  rwa [mul_sub, ← mul_assoc, expX_mul_expX, one_mul] at h2

end RibbonScalar

namespace RibbonAlg

open RibbonScalar

theorem ribbonSum_sub_expCas_mem (N : ℕ) :
    ribbonSum N - expCas ∈ (𝔥 ^ N • ⊤ : Submodule ℚ⟦X⟧ UU) := by
  rw [ribbonSum_eq, ← ev_expR, ← map_sub]
  exact ev_mem_of_dvd (ribbonR_sub_dvd N)

theorem drinfeldTrunc_sub_mem (N : ℕ) :
    drinfeldTrunc N - Kinv * expCas ∈ (𝔥 ^ N • ⊤ : Submodule ℚ⟦X⟧ UU) := by
  have h1 := drinfeldTrunc_sub_ev_mem N
  have h2 := ev_mem_of_dvd (drinfeldR_sub_dvd N)
  rw [map_sub, map_mul, ev_expX, ev_expR] at h2
  refine (mem_pow_smul_top_iff _ _).2 fun k hk => ?_
  have e1 := (mem_pow_smul_top_iff _ _).1 h1 k (by omega)
  have e2 := (mem_pow_smul_top_iff _ _).1 h2 k hk
  rw [map_sub] at e1 e2 ⊢
  rw [sub_eq_zero] at e1 e2 ⊢
  rw [e1, e2]

theorem ribbonElement_eq_expCas {𝓗 : TopologicalHopfAlgebra ℚ UU} (hS : AntipodeHyp 𝓗) :
    𝓗.ribbonElement rMat balancedUnit = expCas := by
  ext k
  rw [coeff_ribbonElement_sum hS (Nat.lt_succ_self k), ← sub_eq_zero, ← map_sub]
  exact (mem_pow_smul_top_iff _ _).1 (ribbonSum_sub_expCas_mem (k + 1)) k (Nat.lt_succ_self k)

theorem ribbonElement_ne_one {𝓗 : TopologicalHopfAlgebra ℚ UU} (hS : AntipodeHyp 𝓗) :
    𝓗.ribbonElement rMat balancedUnit ≠ 1 := by
  rw [ribbonElement_eq_expCas hS]
  exact expCas_ne_one

theorem drinfeldElement_eq {𝓗 : TopologicalHopfAlgebra ℚ UU} (hS : AntipodeHyp 𝓗) :
    𝓗.drinfeldElement rMat = Kinv * expCas := by
  ext k
  rw [coeff_drinfeldElement_eq hS (Nat.lt_succ_self k), ← sub_eq_zero, ← map_sub]
  exact (mem_pow_smul_top_iff _ _).1 (drinfeldTrunc_sub_mem (k + 1)) k (Nat.lt_succ_self k)

end RibbonAlg

end UhSl2
