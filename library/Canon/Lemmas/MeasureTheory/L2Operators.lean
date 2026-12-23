import Mathlib.Analysis.Complex.Circle
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Unitary operators of composition and multiplication on `L²`

## Main results

* `MeasureTheory.Lp.compMeasurableEquiv`: composition with a measure preserving equivalence.
* `MeasureTheory.Lp.circleMul`: multiplication by a function of modulus one.
* `MeasureTheory.Lp.continuous_circleMul`: its strong continuity in a parameter.
-/

noncomputable section

open MeasureTheory

namespace MeasureTheory.Lp

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

/-- Composition with a measure preserving equivalence, as a unitary between `L²` spaces. -/
def compMeasurableEquiv (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν) :
    Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  { compMeasurePreservingₗᵢ ℂ e he with
    invFun := compMeasurePreserving e.symm he.symm
    left_inv := fun g => by
      change compMeasurePreserving e.symm he.symm (compMeasurePreserving e he g) = g
      rw [← compMeasurePreserving_comp_apply]
      simp only [MeasurableEquiv.self_comp_symm, compMeasurePreserving_id, AddMonoidHom.id_apply]
    right_inv := fun g => by
      change compMeasurePreserving e he (compMeasurePreserving e.symm he.symm g) = g
      rw [← compMeasurePreserving_comp_apply]
      simp only [MeasurableEquiv.symm_comp_self, compMeasurePreserving_id, AddMonoidHom.id_apply] }

variable [TopologicalSpace α] [OpensMeasurableSpace α]

/-- Multiplication by a continuous function of modulus one, as a unitary on `L²`. -/
def circleMul (h : C(α, Circle)) : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  have hL : ∀ h : C(α, Circle), MemLp (fun x => (h x : ℂ)) ⊤ μ := fun h =>
    memLp_top_of_bound (continuous_subtype_val.comp h.continuous).aestronglyMeasurable 1
      (.of_forall fun x => (Circle.norm_coe (h x)).le)
  let M : C(α, Circle) → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := fun h =>
    (ContinuousLinearMap.mul ℂ ℂ).holderL μ ⊤ 2 2 ((hL h).toLp _)
  have hM : ∀ h f, (M h f : α → ℂ) =ᵐ[μ] fun x => (h x : ℂ) * f x := fun h f => by
    filter_upwards [ContinuousLinearMap.coeFn_holder (r := 2) (ContinuousLinearMap.mul ℂ ℂ)
      ((hL h).toLp _) f, (hL h).coeFn_toLp] with x h1 h2
    simp only [M, ContinuousLinearMap.holderL_apply_apply, h1, h2, ContinuousLinearMap.mul_apply']
  { (M h).toLinearMap with
    invFun := M h⁻¹
    left_inv := fun f => by
      refine Lp.ext (?_ : (M h⁻¹ (M h f) : α → ℂ) =ᵐ[μ] f)
      filter_upwards [hM h⁻¹ (M h f), hM h f] with x h1 h2
      rw [h1, h2, ← mul_assoc, ContinuousMap.inv_apply, Circle.coe_inv,
        inv_mul_cancel₀ (Circle.coe_ne_zero _), one_mul]
    right_inv := fun f => by
      refine Lp.ext (?_ : (M h (M h⁻¹ f) : α → ℂ) =ᵐ[μ] f)
      filter_upwards [hM h (M h⁻¹ f), hM h⁻¹ f] with x h1 h2
      rw [h1, h2, ← mul_assoc, ContinuousMap.inv_apply, Circle.coe_inv,
        mul_inv_cancel₀ (Circle.coe_ne_zero _), one_mul]
    norm_map' := fun f => by
      change ‖M h f‖ = ‖f‖
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hM h f),
        eLpNorm_congr_norm_ae (g := fun x => f x)
          (.of_forall fun x => by simp only [Complex.norm_mul, Circle.norm_coe, one_mul])] }

/-- `circleMul h` is multiplication by `h`. -/
theorem coeFn_circleMul_apply (h : C(α, Circle)) (f : Lp ℂ 2 μ) :
    (circleMul h f : α → ℂ) =ᵐ[μ] fun x => (h x : ℂ) * f x := by
  have hL : MemLp (fun x => (h x : ℂ)) ⊤ μ :=
    memLp_top_of_bound (continuous_subtype_val.comp h.continuous).aestronglyMeasurable 1
      (.of_forall fun x => (Circle.norm_coe (h x)).le)
  change ((ContinuousLinearMap.mul ℂ ℂ).holderL μ ⊤ 2 2 (hL.toLp _) f : α → ℂ) =ᵐ[μ] _
  filter_upwards [ContinuousLinearMap.coeFn_holder (r := 2) (ContinuousLinearMap.mul ℂ ℂ)
    (hL.toLp _) f, hL.coeFn_toLp] with x h1 h2
  simp only [ContinuousLinearMap.holderL_apply_apply, h1, h2, ContinuousLinearMap.mul_apply']

/-- Multiplications by a family of functions of modulus one that depends continuously on a
parameter at every point depend strongly continuously on it. -/
theorem continuous_circleMul {T : Type*} [TopologicalSpace T] [FirstCountableTopology T]
    {h : T → C(α, Circle)} (hc : ∀ x, Continuous fun t => h t x) (f : Lp ℂ 2 μ) :
    Continuous fun t => circleMul (h t) f := by
  refine continuous_iff_continuousAt.2 fun t₀ => ?_
  rw [ContinuousAt, Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (p := 2) (by norm_num) (by norm_num)]
  have key : ∀ t, ∫⁻ x, ‖((circleMul (h t) f : α → ℂ) - (circleMul (h t₀) f : α → ℂ)) x‖ₑ ^
      (2 : ENNReal).toReal ∂μ = ∫⁻ x, ‖((h t x : ℂ) - h t₀ x) * f x‖ₑ ^ (2 : ENNReal).toReal ∂μ := by
    intro t
    refine lintegral_congr_ae ?_
    filter_upwards [coeFn_circleMul_apply (h t) f, coeFn_circleMul_apply (h t₀) f] with x e1 e2
    rw [Pi.sub_apply, e1, e2, sub_mul]
  simp_rw [key]
  have hlim : Filter.Tendsto
      (fun t => ∫⁻ x, ‖((h t x : ℂ) - h t₀ x) * f x‖ₑ ^ (2 : ENNReal).toReal ∂μ) (nhds t₀)
      (nhds (∫⁻ _, 0 ∂μ)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence'
      (fun x => (2 * ‖f x‖ₑ) ^ (2 : ENNReal).toReal) (.of_forall fun t => ?_)
      (.of_forall fun t => .of_forall fun x => ?_) ?_ (.of_forall fun x => ?_)
    · exact (((continuous_subtype_val.comp (h t).continuous).sub (continuous_subtype_val.comp
        (h t₀).continuous)).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable f)).enorm.pow_const _
    · refine ENNReal.rpow_le_rpow ?_ h2.le
      rw [enorm_mul]
      refine mul_le_mul' ((enorm_sub_le).trans ?_) le_rfl
      simp [← ofReal_norm, Circle.norm_coe, one_add_one_eq_two]
    · have hf := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (p := 2) (μ := μ)
        (f := (f : α → ℂ)) (by norm_num) (by norm_num) (Lp.eLpNorm_lt_top f)
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ h2.le]
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg h2.le (by norm_num))]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg h2.le (by norm_num)) hf.ne
    · have hc' : Continuous fun t => ‖((h t x : ℂ) - h t₀ x) * f x‖ₑ ^ (2 : ENNReal).toReal :=
        (ENNReal.continuous_rpow_const (y := (2 : ENNReal).toReal)).comp
          (((continuous_subtype_val.comp (hc x)).sub continuous_const).mul continuous_const).enorm
      have h0 := hc'.tendsto t₀
      simp only [sub_self, zero_mul, enorm_zero, ENNReal.zero_rpow_of_pos h2] at h0
      exact h0
  rw [lintegral_zero] at hlim
  have := ((ENNReal.continuous_rpow_const (y := 1 / (2 : ENNReal).toReal)).tendsto 0).comp hlim
  rwa [ENNReal.zero_rpow_of_pos (by positivity)] at this

end MeasureTheory.Lp
