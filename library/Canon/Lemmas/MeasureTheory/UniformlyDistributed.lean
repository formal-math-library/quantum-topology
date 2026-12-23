/-
Uniformly distributed measures on metric spaces.
-/
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Uniformly distributed measures

A Borel measure on a metric space is *uniformly distributed* when the measure of an open ball
depends on its radius only. Two such measures with the same positive, finite ball measures
are equal (Christensen's lemma). As a consequence, a uniformly distributed measure is preserved
by every isometry of the space onto itself: no description of the isometry group is needed.

## Main results

* `MeasureTheory.Measure.measure_isOpen_le_of_forall_measure_ball_eq`: the inequality on open sets.
* `MeasureTheory.Measure.eq_of_forall_measure_ball_eq`: the two measures are equal.
* `IsometryEquiv.measurePreserving_of_forall_measure_ball_eq`: invariance under isometries.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

namespace MeasureTheory.Measure

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- Let `μ` and `ν` be s-finite Borel measures on a second countable metric space such that every
open ball of radius `r` has measure `V r` for both, where `V r` is finite, and positive for
`r > 0`. Then `μ U ≤ ν U` for every open set `U`. The proof averages `ν (U ∩ ball x r) / V r`
over `x ∈ U` with respect to `μ`, swaps the two integrations and lets `r` tend to `0`. -/
theorem measure_isOpen_le_of_forall_measure_ball_eq (μ ν : Measure X) [SFinite μ] [SFinite ν]
    (V : ℝ → ℝ≥0∞) (hV0 : ∀ r, 0 < r → V r ≠ 0) (hVtop : ∀ r, V r ≠ ⊤)
    (hμ : ∀ x r, μ (ball x r) = V r) (hν : ∀ x r, ν (ball x r) = V r)
    {U : Set X} (hU : IsOpen U) : μ U ≤ ν U := by
  set r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hr
  have hr_pos : ∀ n, 0 < r n := fun n => by positivity
  have hr_tendsto : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set K : ℕ → Set (X × X) := fun n => {p | dist p.1 p.2 < r n} with hKdef
  have hK : ∀ n, MeasurableSet (K n) := fun n =>
    (isOpen_lt continuous_dist continuous_const).measurableSet
  have hsec : ∀ n x, Prod.mk x ⁻¹' K n = ball x (r n) := by
    intro n x
    ext y
    simp [hKdef, dist_comm]
  have hsec' : ∀ n y, (fun x => (x, y)) ⁻¹' K n = ball y (r n) := by
    intro n y
    ext x
    simp [hKdef]
  set f : ℕ → X → ℝ≥0∞ := fun n x => (ν.restrict U) (Prod.mk x ⁻¹' K n) / V (r n) with hf
  have hf_meas : ∀ n, Measurable (f n) := fun n =>
    (measurable_measure_prodMk_left (hK n)).div_const _
  -- each integral is at most `ν U`
  have hint : ∀ n, ∫⁻ x in U, f n x ∂μ ≤ ν U := by
    intro n
    have h1 : ∫⁻ x in U, f n x ∂μ
        = (∫⁻ x, (ν.restrict U) (Prod.mk x ⁻¹' K n) ∂(μ.restrict U)) / V (r n) := by
      simp only [hf, div_eq_mul_inv]
      rw [lintegral_mul_const _ (measurable_measure_prodMk_left (hK n))]
    have h2 : ∫⁻ x, (ν.restrict U) (Prod.mk x ⁻¹' K n) ∂(μ.restrict U)
        = ∫⁻ y, (μ.restrict U) ((fun x => (x, y)) ⁻¹' K n) ∂(ν.restrict U) := by
      rw [← Measure.prod_apply (hK n), Measure.prod_apply_symm (hK n)]
    have h3 : ∫⁻ y, (μ.restrict U) ((fun x => (x, y)) ⁻¹' K n) ∂(ν.restrict U)
        ≤ ∫⁻ _y, V (r n) ∂(ν.restrict U) := by
      refine lintegral_mono fun y => ?_
      rw [hsec', ← hμ y (r n)]
      exact Measure.restrict_apply_le _ _
    rw [h1, h2]
    calc (∫⁻ y, (μ.restrict U) ((fun x => (x, y)) ⁻¹' K n) ∂(ν.restrict U)) / V (r n)
        ≤ (∫⁻ _y, V (r n) ∂(ν.restrict U)) / V (r n) := ENNReal.div_le_div_right h3 _
      _ = ν U := by
        rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]
        exact ENNReal.mul_div_cancel_right (hV0 _ (hr_pos n)) (hVtop _)
  -- pointwise, the integrands are eventually `1` on `U`
  have hpt : ∀ x ∈ U, (1 : ℝ≥0∞) ≤ liminf (fun n => f n x) atTop := by
    intro x hx
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x hx
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hr_tendsto.eventually (Iio_mem_nhds hε)] with n hn
    have hsub : ball x (r n) ⊆ U := (ball_subset_ball (le_of_lt hn)).trans hεU
    simp only [hf]
    rw [hsec, Measure.restrict_apply measurableSet_ball, inter_eq_left.2 hsub, hν,
      ENNReal.div_self (hV0 _ (hr_pos n)) (hVtop _)]
  calc μ U = ∫⁻ _x in U, 1 ∂μ := by simp
    _ ≤ ∫⁻ x in U, liminf (fun n => f n x) atTop ∂μ :=
        setLIntegral_mono' hU.measurableSet hpt
    _ ≤ liminf (fun n => ∫⁻ x in U, f n x ∂μ) atTop := lintegral_liminf_le hf_meas
    _ ≤ ν U := liminf_le_of_frequently_le' (Frequently.of_forall hint)

/-- **Christensen's lemma.** Two Borel measures on a second countable metric space for which
every open ball of radius `r` has the same measure `V r`, finite for all `r` and positive for
`r > 0`, are equal. -/
theorem eq_of_forall_measure_ball_eq (μ ν : Measure X)
    (V : ℝ → ℝ≥0∞) (hV0 : ∀ r, 0 < r → V r ≠ 0) (hVtop : ∀ r, V r ≠ ⊤)
    (hμ : ∀ x r, μ (ball x r) = V r) (hν : ∀ x r, ν (ball x r) = V r) : μ = ν := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact Measure.ext fun s _ => by simp [Set.eq_empty_of_isEmpty s]
  have : IsLocallyFiniteMeasure μ :=
    ⟨fun x => ⟨ball x 1, ball_mem_nhds x one_pos, by rw [hμ]; exact (hVtop 1).lt_top⟩⟩
  have : IsLocallyFiniteMeasure ν :=
    ⟨fun x => ⟨ball x 1, ball_mem_nhds x one_pos, by rw [hν]; exact (hVtop 1).lt_top⟩⟩
  refine Measure.ext_of_generateFrom_of_iUnion {s | IsOpen s} (fun n : ℕ => ball x₀ n)
    (BorelSpace.measurable_eq (α := X)) isPiSystem_isOpen ?_ (fun n => isOpen_ball) ?_ ?_
  · exact iUnion_ball_nat x₀
  · intro n
    rw [hμ]
    exact hVtop _
  · intro s hs
    exact le_antisymm (measure_isOpen_le_of_forall_measure_ball_eq μ ν V hV0 hVtop hμ hν hs)
      (measure_isOpen_le_of_forall_measure_ball_eq ν μ V hV0 hVtop hν hμ hs)

end MeasureTheory.Measure

/-- A Borel measure on a second countable metric space for which the measure `V r` of an open
ball depends on the radius `r` only (finite for all `r`, positive for `r > 0`) is preserved by
every isometry of the space onto itself. -/
theorem IsometryEquiv.measurePreserving_of_forall_measure_ball_eq
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure X) (V : ℝ → ℝ≥0∞) (hV0 : ∀ r, 0 < r → V r ≠ 0) (hVtop : ∀ r, V r ≠ ⊤)
    (hμ : ∀ x r, μ (ball x r) = V r) (φ : X ≃ᵢ X) : MeasurePreserving φ μ μ := by
  refine ⟨φ.continuous.measurable, ?_⟩
  refine Measure.eq_of_forall_measure_ball_eq _ _ V hV0 hVtop (fun x r => ?_) hμ
  rw [Measure.map_apply φ.continuous.measurable measurableSet_ball, IsometryEquiv.preimage_ball, hμ]
