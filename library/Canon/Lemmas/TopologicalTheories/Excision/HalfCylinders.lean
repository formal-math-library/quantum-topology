/-
Square integrable limits on the half cylinders of flat four-space.
-/
import Canon.TopologicalTheories.Excision.CylindricalEnd
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Half cylinders in flat four-space

The half cylinders on a ball have infinite volume.  So a section that stays away from zero far out
on one of them, with a weight, is no limit of sections with compact support in square mean with
that weight.

## Main results

* `FarTopology.Excision.measurePreserving_timeSpace`: the time and the place of a point.
* `FarTopology.Excision.false_of_tendsto_lintegral`: sections that do not decay.
-/

noncomputable section

namespace FarTopology.Excision

open scoped ContDiff Topology
open Set Filter MeasureTheory InstantonWeb

/-- The time and the place of a point, as a map that preserves the measure. -/
theorem measurePreserving_timeSpace :
    MeasurePreserving (fun z : Coord 4 => (z 0, spacePart z)) := by
  have h1 := PiLp.volume_preserving_ofLp (Fin 4)
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
  have h3 := (MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin 3))
  exact h3.comp (h2.comp h1)

/-- The half cylinders on a ball have infinite volume. -/
theorem volume_halfCylinder {T : Set ℝ} (hT : MeasurableSet T) (h : volume T = ⊤) :
    volume {z : Coord 4 | z 0 ∈ T ∧ spacePart z ∈ Metric.closedBall 0 1} = ⊤ := by
  have h1 := hT.prod (Metric.isClosed_closedBall (x := (0 : Coord 3)) (ε := 1)).measurableSet
  refine (measurePreserving_timeSpace.measure_preimage h1.nullMeasurableSet).trans ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod, h, ENNReal.top_mul]
  exact (Metric.measure_closedBall_pos volume _ one_pos).ne'

/-- A section that is bounded below far out on a half cylinder is no limit of sections with compact
support in square mean. -/
theorem false_of_tendsto_lintegral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T T' : Set ℝ} (hT' : T' ⊆ T) (hm : MeasurableSet T')
    (hv : ∀ R : ℝ, volume (T' ∩ {t | R < |t|}) = ⊤) {Ω : Set (Coord 4)}
    (hTΩ : ∀ z : Coord 4, z 0 ∈ T → z ∈ Ω) {φ : ℕ → Coord 4 → F} {u : Coord 4 → F}
    (hφ : ∀ n, ContinuousOn (φ n) Ω) (hs : ∀ n, ∃ K : Set (Coord 4), IsCompact K ∧
      ∀ z ∈ Ω, z ∉ K → φ n z = 0) (hu : ∀ z, Tendsto (fun n => φ n z) atTop (𝓝 (u z))) {ε : ℝ}
    (h : Tendsto (fun n : ℕ × ℕ =>
      ∫⁻ z in {z : Coord 4 | z 0 ∈ T ∧ spacePart z ∈ Metric.closedBall 0 1},
        ‖Real.exp (ε * z 0) • (φ n.1 - φ n.2) z‖ₑ ^ 2) atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) (hb : ∀ z : Coord 4, z 0 ∈ T' → c ≤ ‖Real.exp (ε * z 0) • u z‖) :
    False := by
  obtain ⟨N, hN⟩ := eventually_atTop_prod_self'.1 (h.eventually_lt_const one_pos)
  obtain ⟨K, hK, hK0⟩ := hs N
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn (f := fun z : Coord 4 => z 0)
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.continuousOn
  set H : Set (Coord 4) := {z | z 0 ∈ T ∧ spacePart z ∈ Metric.closedBall 0 1}
  set H' : Set (Coord 4) := {z | z 0 ∈ T' ∩ {t | R < |t|} ∧ spacePart z ∈ Metric.closedBall 0 1}
  have hHH : H' ⊆ H := fun z hz => ⟨hT' hz.1.1, hz.2⟩
  have hRm : MeasurableSet (T' ∩ {t : ℝ | R < |t|}) :=
    hm.inter (isOpen_lt continuous_const continuous_abs).measurableSet
  have hH' : MeasurableSet H' := measurePreserving_timeSpace.measurable
    (hRm.prod (Metric.isClosed_closedBall (x := (0 : Coord 3)) (ε := 1)).measurableSet)
  have h1 : ∀ m ≥ N, ∫⁻ z in H', ‖Real.exp (ε * z 0) • φ m z‖ₑ ^ 2 ≤ 1 := fun m hm => by
    refine (setLIntegral_mono' hH' fun z hz => ?_).trans
      ((lintegral_mono_set hHH).trans (hN N le_rfl m hm).le)
    have h3 : φ N z = 0 := hK0 z (hTΩ z (hT' hz.1.1)) fun hzK => hz.1.2.not_ge (hR z hzK)
    rw [Pi.sub_apply, h3, zero_sub, smul_neg, enorm_neg]
  have h2 : ∫⁻ z in H', ENNReal.ofReal c ^ 2 ≤ 1 := by
    refine (setLIntegral_mono' (g := fun z => liminf (fun m =>
      ‖Real.exp (ε * z 0) • φ m z‖ₑ ^ 2) atTop) hH' fun z hz => ?_).trans
        ((lintegral_liminf_le' fun m => ?_).trans ?_)
    · have h3 : Tendsto (fun m => ‖Real.exp (ε * z 0) • φ m z‖ₑ ^ 2) atTop
          (𝓝 (‖Real.exp (ε * z 0) • u z‖ₑ ^ 2)) := ((ENNReal.continuous_pow 2).tendsto _).comp
        ((continuous_enorm.tendsto _).comp ((hu z).const_smul _))
      rw [h3.liminf_eq]
      refine pow_le_pow_left' ?_ 2
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hb z hz.1.1)
    · have h0 : Continuous fun z : Coord 4 => Real.exp (ε * z 0) := by fun_prop
      have h3 : ContinuousOn (fun z : Coord 4 => Real.exp (ε * z 0) • φ m z) H' :=
        (h0.continuousOn.smul (hφ m)).mono fun z hz => hTΩ z (hT' hz.1.1)
      have h4 := h3.norm.aemeasurable hH' (μ := volume)
      simpa only [enorm_norm] using h4.enorm.pow_const 2
    · exact liminf_le_of_frequently_le' ((eventually_ge_atTop N).mono h1).frequently
  rw [setLIntegral_const, volume_halfCylinder hRm (hv R), ENNReal.mul_top] at h2
  · exact absurd h2 (by simp)
  · exact pow_ne_zero 2 (ENNReal.ofReal_pos.2 hc).ne'

end FarTopology.Excision

end
