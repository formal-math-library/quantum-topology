import Canon.Models.QuantumSl2H.HopfAntipode
import Canon.Models.QuantumSl2H.Topological

noncomputable section

open TensorProduct PowerSeries MulOpposite

namespace UhSl2

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries ℚ)}

namespace HopfAux

open Completed Scalar Deform

section Rigid

attribute [local instance] Completed.psAlgebra Completed.isAdicComplete

theorem antipodeU_comp_aH :
    antipodeU.comp aH = Polynomial.aeval (C (op (-hU)) : UUo) :=
  Polynomial.algHom_ext (by
    rw [AlgHom.comp_apply, Polynomial.aeval_X, Polynomial.aeval_X, antipodeU, Triple.toAlg_h]; rfl)

theorem antipodeAlg_mapH (P : (Polynomial ℚ)⟦X⟧) :
    antipodeAlg (PowerSeries.map (aH : Polynomial ℚ →+* U) P) = substP P (C (op (-hU))) := by
  change evR antipodeU.toRingHom (PowerSeries.map (aH : Polynomial ℚ →+* U) P) = _
  rw [evR_map, ← evR_aeval]
  congr 1
  exact RingHom.ext fun p => by
    rw [← antipodeU_comp_aH]; rfl

end Rigid

/-- `S` on a series in `H`: `H ↦ -H` coefficientwise. -/
theorem antipode_mapH (P : (Polynomial ℚ)⟦X⟧) :
    antipode (PowerSeries.map (aH : Polynomial ℚ →+* U) P) =
      PowerSeries.map ((Polynomial.aeval (-hU) : Polynomial ℚ →ₐ[ℚ] U) : Polynomial ℚ →+* U)
        P := by
  rw [antipode_apply, antipodeAlg_mapH, unopS_substP, unopS_Cneg, H_eq, ← map_neg,
    substP_C_right]

end HopfAux

open HopfAux

/-- `S(exp(s h H)) = exp(-s h H)`. -/
theorem antipode_expH (s : ℚ) : antipode (expH s) = expH (-s) := by
  rw [← map_ex_eq_expH, antipode_mapH, ← map_ex_eq_expH]
  have e : (Polynomial.aeval (-hU) : Polynomial ℚ →ₐ[ℚ] U) =
      aH.comp (Polynomial.aeval (-Polynomial.X)) :=
    Polynomial.algHom_ext (by simp)
  rw [e, show ((aH.comp (Polynomial.aeval (-Polynomial.X)) : Polynomial ℚ →ₐ[ℚ] U) :
      Polynomial ℚ →+* U) = (aH : Polynomial ℚ →+* U).comp
        ((Polynomial.aeval (-Polynomial.X) : Polynomial ℚ →ₐ[ℚ] Polynomial ℚ) :
          Polynomial ℚ →+* Polynomial ℚ) from rfl, ← map_map', map_ex]
  congr 2
  simp

/-- `S(K) = K⁻¹`. -/
theorem antipode_K : antipode K = Kinv := by
  rw [antipode_expH]; congr 1; norm_num

/-- `S(K⁻¹) = K`. -/
theorem antipode_Kinv : antipode Kinv = K := by
  rw [antipode_expH]; congr 1; norm_num

namespace HopfAux

/-- `S²` as an algebra map. -/
def antipodeSq : UU →ₐ[ℚ⟦X⟧] UU :=
  AlgHom.ofLinearMap (antipode ∘ₗ antipode) (by simp [antipode_one])
    (fun x y => by simp [antipode_mul])

/-- `Ad K⁻¹ : x ↦ K⁻¹ x K`. -/
def adKinv : UU →ₐ[ℚ⟦X⟧] UU :=
  AlgHom.ofLinearMap (LinearMap.mulLeft ℚ⟦X⟧ Kinv ∘ₗ LinearMap.mulRight ℚ⟦X⟧ K)
    (by simp [Kinv_mul_K])
    (fun x y => by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulRight_apply,
        LinearMap.mulLeft_apply]
      calc Kinv * (x * y * K) = Kinv * (x * (K * Kinv) * y * K) := by rw [K_mul_Kinv, mul_one]
        _ = Kinv * (x * K) * (Kinv * (y * K)) := by noncomm_ring)

theorem antipodeSq_eq : antipodeSq = adKinv := by
  obtain ⟨hH, hE, hF⟩ := antipode_gen
  refine algHom_ext _ _ ?_ ?_ ?_
  · change antipode (antipode E) = Kinv * (E * K)
    rw [hE, map_neg, antipode_mul, hE, antipode_Kinv]; noncomm_ring
  · change antipode (antipode Fq) = Kinv * (Fq * K)
    rw [hF, map_neg, antipode_mul, hF, antipode_K]; noncomm_ring
  · change antipode (antipode H) = Kinv * (H * K)
    rw [hH, map_neg, hH, neg_neg, (commute_H_expH (1 / 8)).eq, ← mul_assoc, Kinv_mul_K,
      one_mul]

end HopfAux

/-- `S² = Ad K⁻¹`: `S(S(x)) = K⁻¹ x K`. -/
theorem antipode_antipode (x : UU) : antipode (antipode x) = Kinv * x * K := by
  have h := congrArg (fun φ : UU →ₐ[ℚ⟦X⟧] UU => φ x) antipodeSq_eq
  simp only [antipodeSq, adKinv, AlgHom.ofLinearMap_apply, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply] at h
  rw [h, mul_assoc]

/-- The antipode is bijective, with inverse `x ↦ S(K x K⁻¹)`. -/
theorem antipode_bijective : Function.Bijective antipode := by
  refine ⟨fun x y hxy => ?_, fun y => ⟨antipode (K * y * Kinv), ?_⟩⟩
  · have h := congrArg antipode hxy
    rw [antipode_antipode, antipode_antipode] at h
    have h' := congrArg (fun z => K * z * Kinv) h
    simp only [← mul_assoc, K_mul_Kinv, one_mul] at h'
    simpa [mul_assoc, K_mul_Kinv] using h'
  · rw [antipode_antipode]
    simp only [← mul_assoc, Kinv_mul_K, one_mul]
    rw [mul_assoc, Kinv_mul_K, mul_one]

end UhSl2
