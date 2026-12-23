import Canon.Models.QuantumSl2H.HopfCoassocMaps

noncomputable section

open TensorProduct PowerSeries CompletedTensorProduct UniversalEnvelopingAlgebra

namespace UhSl2

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries ℚ)}
local notation "ιc" => AdicCompletion.of 𝔥

namespace HopfCoassoc

open Completed HopfAux

theorem mapL_conv (a b : UU) :
    Completed.mapL (U ⊗[ℚ] U) U (conv U U a b) = ι1 a * ι2 b := by
  rw [conv_apply, map_mul, mapL_mapL, mapL_mapR]

theorem m23_conv (a b : UU) : PowerSeries.map m23.toRingHom (conv U U a b) = ι2 a * ι3 b := by
  rw [conv_apply, map_mul, m23_mapL, m23_mapR]

/-- `(Δ ⊗ id) Δ = (id ⊗ Δ) Δ` as algebra maps `𝕌 → ((U ⊗ U) ⊗ U)⟦h⟧`. -/
theorem coassoc_alg : comulLeft3.comp (liftU2 comulU) = comulRight3.comp (liftU2 comulU) := by
  apply algHom_ext
  · simp only [AlgHom.comp_apply, liftU2_E, liftU2_expH, map_add, comulLeft3_conv,
      comulRight3_conv, map_one, mapL_conv, m23_conv, mul_one, mul_add, mul_assoc, add_assoc]
  · simp only [AlgHom.comp_apply, liftU2_Fq, liftU2_expH, map_add, comulLeft3_conv,
      comulRight3_conv, map_one, mapL_conv, m23_conv, one_mul, mul_add, add_mul, mul_assoc,
      add_assoc]
  · simp only [AlgHom.comp_apply, liftU2_H, map_add, comulLeft3_conv, comulRight3_conv, map_one,
      mapL_conv, m23_conv, mul_one, one_mul, mul_add, add_assoc]

end HopfCoassoc

open HopfCoassoc in
/-- Coassociativity, `(Δ ⊗ id) Δ = (id ⊗ Δ) Δ` up to the associator. -/
theorem coassoc (x : UU) : map (TensorProduct.assoc _ UU UU UU).toLinearMap
    (tensorMap comul (ιc UU) (comul x)) = tensorMap (ιc UU) comul (comul x) := by
  have h : tensorMap comul (ιc UU) (comul x) =
      CompletedTensorProduct.map (TensorProduct.assoc _ UU UU UU).symm.toLinearMap
        (tensorMap (ιc UU) comul (comul x)) := by
    apply tensorEquiv3.injective
    rw [tensorEquiv3_comulLeft, tensorEquiv3_comulRight, HopfAux.tensorEquiv_comul]
    exact AlgHom.congr_fun coassoc_alg x
  have e : (TensorProduct.assoc ℚ⟦X⟧ UU UU UU).toLinearMap ∘ₗ
      (TensorProduct.assoc ℚ⟦X⟧ UU UU UU).symm.toLinearMap = LinearMap.id :=
    LinearMap.ext fun _ => by simp
  rw [h]
  change AdicCompletion.map 𝔥 _ (AdicCompletion.map 𝔥 _ _) = _
  rw [AdicCompletion.map_comp_apply, e, AdicCompletion.map_id, LinearMap.id_apply]

end UhSl2
