import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Weak limits of probability measures

On a compact space a weak limit of probability measures which a continuous map moves by densities
converging uniformly is moved by the limit density.

## Main results

* `Canon.tendsto_integral_of_tendsto`
* `Canon.map_eq_withDensity_of_tendsto`
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace Canon

variable {X ι : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Integrals of uniformly converging functions against weakly converging measures converge. -/
theorem tendsto_integral_of_tendsto {l : Filter ι} {μ : ι → ProbabilityMeasure X}
    {μ₀ : ProbabilityMeasure X} (hμ : Tendsto μ l (𝓝 μ₀)) {u : ι → C(X, ℝ)} {u₀ : C(X, ℝ)}
    (hu : Tendsto u l (𝓝 u₀)) :
    Tendsto (fun i => ∫ x, u i x ∂(μ i : Measure X)) l (𝓝 (∫ x, u₀ x ∂(μ₀ : Measure X))) := by
  have h0 : Tendsto (fun i => ∫ x, u₀ x ∂(μ i : Measure X)) l
      (𝓝 (∫ x, u₀ x ∂(μ₀ : Measure X))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hμ
      (BoundedContinuousFunction.mkOfCompact u₀)
  have hint : ∀ (v : C(X, ℝ)) i, Integrable v (μ i : Measure X) := fun v i =>
    (BoundedContinuousFunction.mkOfCompact v).integrable _
  have h1 : Tendsto (fun i => ∫ x, u i x ∂(μ i : Measure X) - ∫ x, u₀ x ∂(μ i : Measure X)) l
      (𝓝 0) := by
    refine squeeze_zero_norm (fun i => ?_) (tendsto_iff_norm_sub_tendsto_zero.1 hu)
    rw [← integral_sub (hint _ i) (hint _ i)]
    refine (norm_integral_le_of_norm_le_const (.of_forall fun x =>
      (show ‖u i x - u₀ x‖ ≤ ‖u i - u₀‖ from (u i - u₀).norm_coe_le_norm x))).trans ?_
    simp
  simpa using h1.add h0

variable [HasOuterApproxClosed X]

/-- A weak limit of measures which a map moves by densities is moved by the limit density. -/
theorem map_eq_withDensity_of_tendsto {l : Filter ι} [l.NeBot] {μ : ι → ProbabilityMeasure X}
    {μ₀ : ProbabilityMeasure X} (hμ : Tendsto μ l (𝓝 μ₀)) {T : X → X} (hT : Continuous T)
    {w : ι → C(X, ℝ)} {w₀ : C(X, ℝ)} (hw : Tendsto w l (𝓝 w₀)) (hw0 : ∀ i x, 0 ≤ w i x)
    (h : ∀ i, (μ i : Measure X).map T =
      (μ i : Measure X).withDensity fun x => ENNReal.ofReal (w i x)) :
    (μ₀ : Measure X).map T = (μ₀ : Measure X).withDensity fun x => ENNReal.ofReal (w₀ x) := by
  have hw₀ : ∀ x, 0 ≤ w₀ x := fun x =>
    ge_of_tendsto ((ContinuousEvalConst.continuous_eval_const x).tendsto w₀ |>.comp hw)
      (.of_forall fun i => hw0 i x)
  refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun g => ?_
  have hgm : Measurable fun x => (g x : ℝ≥0∞) :=
    (ENNReal.continuous_coe.comp g.continuous).measurable
  rw [lintegral_map hgm hT.measurable, lintegral_withDensity_eq_lintegral_mul _
    (by fun_prop) hgm]
  have hleft : Tendsto (fun i => ∫⁻ x, (g (T x) : ℝ≥0∞) ∂(μ i : Measure X)) l
      (𝓝 (∫⁻ x, (g (T x) : ℝ≥0∞) ∂(μ₀ : Measure X))) :=
    ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 hμ (g.compContinuous ⟨T, hT⟩)
  refine tendsto_nhds_unique hleft ?_
  let G : C(X, ℝ) := ⟨fun x => (g x : ℝ), by fun_prop⟩
  have key : ∀ (v : C(X, ℝ)) (ν : ProbabilityMeasure X), (∀ x, 0 ≤ v x) →
      ∫⁻ x, ((fun x => ENNReal.ofReal (v x)) * fun x => (g x : ℝ≥0∞)) x ∂(ν : Measure X) =
        ENNReal.ofReal (∫ x, (v * G) x ∂(ν : Measure X)) := fun v ν hv => by
    rw [ofReal_integral_eq_lintegral_ofReal
      (show Integrable (⇑(v * G)) (ν : Measure X) from
        (BoundedContinuousFunction.mkOfCompact (v * G)).integrable _)
      (.of_forall fun x => mul_nonneg (hv x) (g x).coe_nonneg)]
    refine lintegral_congr fun x => ?_
    simp [G, ENNReal.ofReal_mul (hv x)]
  rw [key w₀ μ₀ hw₀]
  refine (ENNReal.tendsto_ofReal (tendsto_integral_of_tendsto hμ (hw.mul_const G))).congr
    fun i => ?_
  rw [← key (w i) (μ i) (hw0 i), ← lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hgm,
    ← h i, lintegral_map hgm hT.measurable]

end Canon

end
