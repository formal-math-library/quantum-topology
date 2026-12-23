import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-!
# Products of two fields of class `L⁴`

* `SeibergWitten.holderTriple_four`: the exponents `4, 4, 2` form a Hölder triple.
* `SeibergWitten.fact_one_le_four`: the exponent `4` is at least one.
* `SeibergWitten.fieldMulAux`: the bilinear map of a continuous field with values in a space `T`
  acting by `app`.
* `SeibergWitten.coeFn_fieldMulAux`: `fieldMulAux` is pointwise application.
* `SeibergWitten.fieldMul`: the bilinear map `L⁴(E) × L⁴(V) → L²(W)` of a continuous field `B` of
  bilinear maps.
* `SeibergWitten.coeFn_fieldMul`: `fieldMul` is pointwise application of the field.
-/

open Filter MeasureTheory Topology
open scoped ENNReal

noncomputable section

namespace SeibergWitten

/-- The exponents `4, 4, 2` form a Hölder triple. -/
theorem holderTriple_four : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 where
  inv_add_inv_eq_inv := by
    have h : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
    rw [h, ENNReal.mul_inv (by simp) (by simp), ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]

/-- The exponent `4` is at least one. -/
theorem fact_one_le_four : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

attribute [local instance] holderTriple_four fact_one_le_four

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  {E V W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- The bilinear map of a continuous field with values in a space `T` acting by `app`. -/
def fieldMulAux (app : T →L[ℝ] E →L[ℝ] (V →L[ℝ] W)) (B : C(X, T)) :
    Lp E 4 μ →L[ℝ] Lp V 4 μ →L[ℝ] Lp W 2 μ :=
  ((ContinuousLinearMap.id ℝ (V →L[ℝ] W)).holderL μ 4 4 2).comp
    (app.holderL μ ∞ 4 4 (ContinuousMap.toLp ∞ μ ℝ B))

/-- `fieldMulAux` is pointwise application. -/
theorem coeFn_fieldMulAux (app : T →L[ℝ] E →L[ℝ] (V →L[ℝ] W)) (B : C(X, T)) (f : Lp E 4 μ)
    (g : Lp V 4 μ) : fieldMulAux μ app B f g =ᵐ[μ] fun x => app (B x) (f x) (g x) := by
  have h₁ := app.coeFn_holder (r := 4) (ContinuousMap.toLp ∞ μ ℝ B) f
  have h₂ := (ContinuousLinearMap.id ℝ (V →L[ℝ] W)).coeFn_holder (r := 2)
    (app.holder 4 (ContinuousMap.toLp ∞ μ ℝ B) f) g
  filter_upwards [h₁, h₂, ContinuousMap.coeFn_toLp (p := ∞) μ (𝕜 := ℝ) B] with x hx₁ hx₂ hB
  simp only [ContinuousLinearMap.coe_id', id_eq, hB] at hx₁ hx₂
  rw [hx₁] at hx₂
  exact hx₂

/-- The bilinear map `L⁴(E) × L⁴(V) → L²(W)` of a continuous field `B` of bilinear maps. -/
def fieldMul (B : C(X, E →L[ℝ] V →L[ℝ] W)) :
    Lp E 4 μ →L[ℝ] Lp V 4 μ →L[ℝ] Lp W 2 μ :=
  fieldMulAux (T := E →L[ℝ] V →L[ℝ] W) μ (ContinuousLinearMap.id ℝ _) B

/-- `fieldMul` is pointwise application of the field. -/
theorem coeFn_fieldMul (B : C(X, E →L[ℝ] V →L[ℝ] W)) (f : Lp E 4 μ) (g : Lp V 4 μ) :
    fieldMul μ B f g =ᵐ[μ] fun x => B x (f x) (g x) := by
  have h := coeFn_fieldMulAux (T := E →L[ℝ] V →L[ℝ] W) μ
    (ContinuousLinearMap.id ℝ (E →L[ℝ] V →L[ℝ] W)) B f g
  simp only [ContinuousLinearMap.coe_id', id_eq] at h
  rw [fieldMul]
  exact h

end SeibergWitten
