import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Multiplication by continuous functions on `L²`

For a finite measure on a compact space, continuous functions act on `L²` by multiplication. This
is a homomorphism of star algebras, isometric when the measure is positive on open sets.

## Main results

* `MeasureTheory.Lp.continuousMul`: the homomorphism.
* `MeasureTheory.Lp.norm_continuousMul`: it is isometric.
-/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace MeasureTheory.Lp

variable {α : Type*} [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α]
  [BorelSpace α] {μ : Measure α} [IsFiniteMeasure μ]

/-- Multiplication by a continuous function on `L²`, linear in the function. -/
def continuousMulL : C(α, ℂ) →L[ℂ] Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  ((ContinuousLinearMap.mul ℂ ℂ).holderL μ ∞ 2 2).comp (ContinuousMap.toLp ∞ μ ℂ)

/-- It multiplies almost everywhere. -/
theorem coeFn_continuousMulL (f : C(α, ℂ)) (g : Lp ℂ 2 μ) :
    (continuousMulL f g : α → ℂ) =ᵐ[μ] fun x => f x * g x := by
  filter_upwards [ContinuousLinearMap.coeFn_holder (r := 2) (ContinuousLinearMap.mul ℂ ℂ)
    (ContinuousMap.toLp ∞ μ ℂ f) g, ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μ f]
    with x h1 h2
  simp only [continuousMulL, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.holderL_apply_apply, h1, h2, ContinuousLinearMap.mul_apply']

/-- The product of two functions acts as the composite. -/
theorem continuousMulL_mul (f g : C(α, ℂ)) :
    (continuousMulL (f * g) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) = continuousMulL f * continuousMulL g := by
  refine ContinuousLinearMap.ext fun h => Lp.ext ?_
  filter_upwards [coeFn_continuousMulL (f * g) h, coeFn_continuousMulL f (continuousMulL g h),
    coeFn_continuousMulL g h] with x h1 h2 h3
  rw [h1, mul_apply_eq_comp, h2, h3, ContinuousMap.mul_apply, mul_assoc]

/-- The constant function `1` acts as the identity. -/
theorem continuousMulL_one : (continuousMulL 1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) = 1 := by
  refine ContinuousLinearMap.ext fun h => Lp.ext ?_
  filter_upwards [coeFn_continuousMulL (μ := μ) 1 h] with x h1
  rw [h1, ContinuousMap.one_apply, one_mul, one_apply_eq_self]

/-- The conjugate function acts as the adjoint. -/
theorem continuousMulL_star (f : C(α, ℂ)) :
    (continuousMulL (star f) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) = star (continuousMulL f) := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
  intro g h
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_continuousMulL (star f) g, coeFn_continuousMulL f h] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, map_mul, ContinuousMap.star_apply,
    RCLike.star_def, Complex.conj_conj]
  ring

/-- Continuous functions acting by multiplication on `L²`, as a homomorphism of star algebras. -/
def continuousMul : C(α, ℂ) →⋆ₐ[ℂ] Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ where
  toFun := continuousMulL
  map_one' := continuousMulL_one
  map_mul' := continuousMulL_mul
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul,
      continuousMulL_one]
  map_star' := continuousMulL_star

/-- It multiplies almost everywhere. -/
theorem coeFn_continuousMul (f : C(α, ℂ)) (g : Lp ℂ 2 μ) :
    (continuousMul f g : α → ℂ) =ᵐ[μ] fun x => f x * g x :=
  coeFn_continuousMulL f g

/-- Multiplication sends the class of a continuous function to that of the product. -/
theorem continuousMul_toLp (f g : C(α, ℂ)) :
    continuousMul f (ContinuousMap.toLp 2 μ ℂ g) = ContinuousMap.toLp 2 μ ℂ (f * g) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_continuousMul f (ContinuousMap.toLp 2 μ ℂ g),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ g,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (f * g)] with x h1 h2 h3
  rw [h1, h2, h3, ContinuousMap.mul_apply]

/-- When the measure is positive on open sets, distinct functions act differently. -/
theorem continuousMul_injective [μ.IsOpenPosMeasure] :
    Function.Injective (continuousMul : C(α, ℂ) →⋆ₐ[ℂ] Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := by
  intro f g h
  have h1 := congrArg (fun T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ => T (ContinuousMap.toLp 2 μ ℂ 1)) h
  simp only [continuousMul_toLp, mul_one] at h1
  exact ContinuousMap.toLp_injective μ h1

/-- When the measure is positive on open sets, the action is isometric. -/
theorem norm_continuousMul [μ.IsOpenPosMeasure] (f : C(α, ℂ)) :
    ‖(continuousMul f : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)‖ = ‖f‖ :=
  letI : CStarAlgebra (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := {}
  NonUnitalStarAlgHom.norm_map (continuousMul : C(α, ℂ) →⋆ₐ[ℂ] Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    continuousMul_injective f

end MeasureTheory.Lp

end
