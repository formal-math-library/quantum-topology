/-
The volume of a frame of vector fields does not depend on the basis of the model space.
-/
import Canon.Manifold.FrameVolume
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The volume of a frame and the basis of the model space

The density of `Manifold.chartVolume` is measured with the Lebesgue measure of a chosen basis of
the model space. Any other basis multiplies that measure by a constant, which cancels.

* `Manifold.chartVolume_eq_of_isAddHaarMeasure`: every translation invariant measure of the model
  space gives the same volume.
-/

open scoped Manifold ContDiff

open MeasureTheory Module

namespace Manifold

/-- The density of a measure with respect to the volume of a family of sets does not change when
the measure is multiplied by a constant. -/
private theorem withDensity_inv_smul {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {c : ENNReal} (hc : c ≠ 0) (hc' : c ≠ ⊤) (s : Set α) (P : α → Set α) :
    ((c • ν).restrict s).withDensity (fun y => ((c • ν) (P y))⁻¹) =
      (ν.restrict s).withDensity fun y => (ν (P y))⁻¹ := by
  have h : (fun y => ((c • ν) (P y))⁻¹) = c⁻¹ • fun y => (ν (P y))⁻¹ := by
    funext y
    simp [ENNReal.mul_inv (.inl hc) (.inl hc')]
  rw [h, Measure.restrict_smul, withDensity_smul_measure,
    withDensity_smul' _ _ (ENNReal.inv_ne_top.2 hc), smul_smul, ENNReal.mul_inv_cancel hc hc',
    one_smul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  {ι : Type*} [Fintype ι]

/-- **The volume of a frame does not depend on the basis of the model space**: every translation
invariant measure of the model space gives the same measure on the manifold. -/
theorem chartVolume_eq_of_isAddHaarMeasure [BorelSpace M] (μ : Measure E) [μ.IsAddHaarMeasure]
    (e : ι → (x : M) → TangentSpace I x) (x₀ : M) :
    chartVolume e x₀ = Measure.map (extChartAt I x₀).symm
      ((μ.restrict (extChartAt I x₀).target).withDensity fun y =>
        (μ (parallelepiped fun i =>
          tangentCoordChange I ((extChartAt I x₀).symm y) x₀ ((extChartAt I x₀).symm y)
            (e i ((extChartAt I x₀).symm y))))⁻¹) := by
  have hc := (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ (finBasis ℝ E).addHaar).ne'
  have h : μ = (Measure.addHaarScalarFactor μ (finBasis ℝ E).addHaar : ENNReal) •
      (finBasis ℝ E).addHaar :=
    Measure.isAddLeftInvariant_eq_smul μ _
  rw [h]
  exact congrArg _ (withDensity_inv_smul _ (by exact_mod_cast hc) ENNReal.coe_ne_top _ _).symm

end Manifold
