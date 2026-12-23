/-
Limit masses of a rescaled concentrating sequence of measures.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.Concentration
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Limit masses after rescaling

Let centres `p n` and radii `δ n` of concentration of mass `t < m` at `z₀` be given.  The measures
seen in the coordinate `w ↦ p n + δ n • w` have limit masses at most `t` at admissible points and
at most `m - t` outside the closed unit ball.  So, if no mass is lost, they do not all concentrate
at one admissible point: this is the stability of a constant bubble.

## Main definition

* `Symplectic.GromovCompactness.rescale p δ μ`: the measure in the new coordinate.

## Main results

* `Symplectic.GromovCompactness.IsConcentrationScale.limitMass_le`: at admissible points.
* `Symplectic.GromovCompactness.IsConcentrationScale.eventually_real_rescale_closedBall_le`: the
  total is at most `m`.
-/

open Filter Set Metric MeasureTheory
open scoped Topology Pointwise

namespace Symplectic.GromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The measure `μ` in the coordinate `w` with `x = p + δ • w`. -/
noncomputable def rescale (p : E) (δ : ℝ) (μ : Measure E) : Measure E :=
  μ.map fun x => δ⁻¹ • (x - p)

instance isFiniteMeasure_rescale (p : E) (δ : ℝ) (μ : Measure E) [IsFiniteMeasure μ] :
    IsFiniteMeasure (rescale p δ μ) :=
  Measure.isFiniteMeasure_map _ _

/-- The mass of a set in the new coordinate. -/
theorem rescale_real_apply (p : E) {δ : ℝ} (μ : Measure E) {s : Set E} (hs : MeasurableSet s) :
    (rescale p δ μ).real s = μ.real ((fun x => δ⁻¹ • (x - p)) ⁻¹' s) := by
  simp [measureReal_def, rescale, Measure.map_apply (by fun_prop : Measurable
    fun x : E => δ⁻¹ • (x - p)) hs]

omit [MeasurableSpace E] [BorelSpace E] in
/-- A ball in the new coordinate is the ball with the rescaled centre and radius. -/
theorem preimage_rescale_closedBall (p c : E) {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    (fun x => δ⁻¹ • (x - p)) ⁻¹' closedBall c r = closedBall (p + δ • c) (δ * r) := by
  ext x
  simp only [mem_preimage, mem_closedBall, dist_eq_norm]
  have : δ⁻¹ • (x - p) - c = δ⁻¹ • (x - (p + δ • c)) := by
    rw [← sub_sub, smul_sub (δ⁻¹) (x - p), inv_smul_smul₀ hδ.ne']
  rw [this, norm_smul, norm_inv, Real.norm_of_nonneg hδ.le, inv_mul_le_iff₀ hδ]

/-- The mass of a ball in the new coordinate. -/
theorem rescale_real_closedBall (p c : E) {δ : ℝ} (hδ : 0 < δ) (μ : Measure E) (r : ℝ) :
    (rescale p δ μ).real (closedBall c r) = μ.real (closedBall (p + δ • c) (δ * r)) := by
  rw [rescale_real_apply p μ measurableSet_closedBall, preimage_rescale_closedBall p c hδ r]

variable {μ : ℕ → Measure E} [∀ n, IsFiniteMeasure (μ n)] {C : Set E} {z₀ : E} {m t : ℝ}
  {p : ℕ → E} {δ : ℕ → ℝ}

omit [BorelSpace E] [∀ n, IsFiniteMeasure (μ n)] in
/-- The rescaled centre of a bounded point tends to the point of concentration. -/
theorem IsConcentrationScale.tendsto_add_smul (h : IsConcentrationScale μ C z₀ m t p δ) (c : E) :
    Tendsto (fun n => p n + δ n • c) atTop (𝓝 z₀) := by
  simpa using h.tendsto_center.add (h.tendsto_radius.smul_const c)

/-- A ball in the new coordinate eventually carries at most nearly `m`. -/
theorem IsConcentrationScale.eventually_real_rescale_closedBall_le
    (h : IsConcentrationScale μ C z₀ m t p δ) (c : E) (r : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, (rescale (p n) (δ n) (μ n)).real (closedBall c r) ≤ m + η := by
  obtain ⟨ε, hε, hle⟩ := h.eventually_real_closedBall_le hη
  have hlim : Tendsto (fun n => δ n * (r + ‖c‖)) atTop (𝓝 0) := by
    simpa using h.tendsto_radius.mul_const (r + ‖c‖)
  filter_upwards [hle, hlim.eventually_le_const hε] with n hn hn'
  rw [rescale_real_closedBall _ _ (h.radius_pos n)]
  refine (measureReal_mono ?_).trans hn
  refine closedBall_subset_closedBall' ?_
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (h.radius_pos n).le]
  linarith

omit [∀ n, IsFiniteMeasure (μ n)] in
/-- **At admissible points** the limit masses of the rescaled measures are at most `t`. -/
theorem IsConcentrationScale.limitMass_le (h : IsConcentrationScale μ C z₀ m t p δ) {a : E}
    {m' : ℝ} (hm' : HasLimitMass (fun n => rescale (p n) (δ n) (μ n)) a m')
    (ha : ∀ n, p n + δ n • a ∈ C) : m' ≤ t := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨ε₀, hε₀, hball⟩ := hm' η hη
  have hε : 0 < min ε₀ (1 / 2) := lt_min hε₀ one_half_pos
  obtain ⟨n, h1, h2⟩ := ((hball _ ⟨hε, min_le_left _ _⟩).and
    (h.eventually_real_closedBall_lt (q := fun n => p n + δ n • a)
      (r := fun n => δ n * min ε₀ (1 / 2)) ha (h.tendsto_add_smul a)
      (Eventually.of_forall fun n => mul_lt_of_lt_one_right (h.radius_pos n)
        ((min_le_right _ _).trans_lt one_half_lt_one)))).exists
  rw [rescale_real_closedBall _ _ (h.radius_pos n)] at h1
  linarith [(abs_lt.1 h1).1]

end Symplectic.GromovCompactness
