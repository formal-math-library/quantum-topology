import Canon.Lemmas.Quantization.TwistQUE

/-!
# The R-matrix of a twist for the zero tensor is triangular

When the symmetric invariant tensor `t` is zero, the series `R = G₂₁ exp(h t / 2) G⁻¹` is
`G₂₁ G⁻¹`, so its flip is its inverse. This is read both as an identity of series over `U ⊗ U`
and, for a QUE algebra with undeformed multiplication and unit, in coefficients.

## Main results

* `StandardForms.LieQuantization.comm_twistRSeries_zero_mul`: `R₂₁ R = 1` as series.
* `StandardForms.LieQuantization.seriesProd_comm_twistRSeries_zero`: `R₂₁ R = 1` in coefficients.
-/

open scoped TensorProduct
open TensorProduct (lid tensorTensorTensorComm)
open FormalLinearMap (seriesComp seriesTensor seriesConst seriesPairMul seriesProd seriesElement)
open UniversalEnvelopingAlgebra (twistRSeries)
open PowerSeries (coeff)

noncomputable section

namespace StandardForms.LieQuantization

universe u v

variable {k : Type u} [CommRing k] [Algebra ℚ k] {g : Type v} [LieRing g] [LieAlgebra k g]

/-- For `t = 0` the flip of `G₂₁ exp(h t / 2) G⁻¹` is its left inverse. -/
theorem comm_twistRSeries_zero_mul
    (G : (PowerSeries
      (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g))ˣ) :
    PowerSeries.map (Algebra.TensorProduct.comm k (UniversalEnvelopingAlgebra k g)
        (UniversalEnvelopingAlgebra k g)).toAlgHom.toRingHom (twistRSeries G 0) *
      twistRSeries G 0 = 1 := by
  set σ := (Algebra.TensorProduct.comm k (UniversalEnvelopingAlgebra k g)
    (UniversalEnvelopingAlgebra k g)).toAlgHom.toRingHom with hσ
  have hinvol : ∀ X, PowerSeries.map σ (PowerSeries.map σ X) = X := fun X => by
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map]
    change TensorProduct.comm k _ _ (TensorProduct.comm k _ _ (coeff n X)) = coeff n X
    simp
  rw [twistRSeries, map_zero, PowerSeries.halfExp_zero, mul_one, map_mul, hinvol, mul_assoc,
    ← mul_assoc (PowerSeries.map σ _) (PowerSeries.map σ _), ← map_mul, Units.inv_mul, map_one,
    one_mul, Units.mul_inv]

/-- In a QUE algebra with undeformed multiplication and unit, the R-matrix of a twist for `t = 0`
satisfies `R₂₁ R = 1`, coefficient by coefficient. -/
theorem seriesProd_comm_twistRSeries_zero
    (G : (PowerSeries
      (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g))ˣ)
    (A : QUEAlgebra k g)
    (hA1 : A.mul = seriesConst (LinearMap.mul' k (UniversalEnvelopingAlgebra k g)))
    (hA2 : A.unit = seriesConst (Algebra.linearMap k (UniversalEnvelopingAlgebra k g))) :
    seriesProd (seriesPairMul A.mul A.mul)
        (seriesElement fun n => TensorProduct.comm k (UniversalEnvelopingAlgebra k g)
          (UniversalEnvelopingAlgebra k g) (coeff n (twistRSeries G 0)))
        (seriesElement fun n => coeff n (twistRSeries G 0)) =
      seriesComp (seriesTensor A.unit A.unit) (seriesConst (lid k k).symm.toLinearMap) := by
  set U := UniversalEnvelopingAlgebra k g
  have hm₂ : seriesPairMul A.mul A.mul =
      seriesConst (TensorProduct.map (LinearMap.mul' k U) (LinearMap.mul' k U) ∘ₗ
        (tensorTensorTensorComm k U U U U).toLinearMap) := by
    rw [FormalLinearMap.seriesPairMul, hA1, FormalLinearMap.seriesTensor_seriesConst,
      FormalLinearMap.seriesConst_seriesComp_seriesConst]
  have hM₂ : ∀ x y : U ⊗[k] U, (TensorProduct.map (LinearMap.mul' k U) (LinearMap.mul' k U) ∘ₗ
      (tensorTensorTensorComm k U U U U).toLinearMap) (x ⊗ₜ y) = x * y := fun x y => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [TensorProduct.add_tmul, map_add, hp, hq, add_mul]
    | tmul a b =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [TensorProduct.tmul_add, map_add, hp, hq, mul_add]
      | tmul c d => simp
  have hr : (seriesElement fun n => TensorProduct.comm k U U (coeff n (twistRSeries G 0))) =
      seriesElement fun n => coeff n (PowerSeries.map
        (Algebra.TensorProduct.comm k U U).toAlgHom.toRingHom (twistRSeries G 0)) :=
    congrArg (seriesElement (k := k)) (funext fun n => by rw [PowerSeries.coeff_map]; rfl)
  rw [FormalLinearMap.seriesProd, hm₂, hA2, FormalLinearMap.seriesTensor_seriesConst,
    FormalLinearMap.seriesConst_seriesComp_seriesConst, hr]
  refine (FormalLinearMap.seriesConst_seriesComp_tensor_seriesElement _ hM₂ _ _).trans ?_
  rw [comm_twistRSeries_zero_mul]
  funext n
  refine LinearMap.ext_ring ?_
  simp only [seriesElement, LinearMap.toSpanSingleton_apply, one_smul, PowerSeries.coeff_one]
  rcases n with _ | n <;> simp [seriesConst, Algebra.TensorProduct.one_def]

end StandardForms.LieQuantization

end
