/-
The volume of balls for the multiples of a Riemannian metric.
-/
import Canon.Lemmas.Published5.HalfVolume
import Canon.Lemmas.Riemannian.ScaleMetric

/-!
# The volume of balls for the multiples of a Riemannian metric

* `Published5.exists_forall_scaleMetric_le_volume`: up to a given radius the volume of a ball of
  radius `r` is at least a constant times `rⁿ`, with the same constant for all large multiples of a
  metric.
-/

open scoped Manifold ContDiff
open MeasureTheory Riemannian Set

namespace Published5

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M]
  [BorelSpace M]

/-- Up to the radius `ρ` the volume of a ball of radius `r` of a closed Riemannian manifold is at
least a constant times `rⁿ`, with the same constant for all large multiples of the metric. -/
theorem exists_forall_scaleMetric_le_volume
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ) :
    ∃ κ > 0, ∀ c, a ≤ c → ∀ (x : M), ∀ r ∈ Ioc 0 ρ, ENNReal.ofReal (κ * r ^ n) ≤
      Riemannian.volumeMeasure (scaleMetric g c) (Riemannian.ball (scaleMetric g c) x r) := by
  have hs := Real.sqrt_pos.2 ha
  obtain ⟨κ, hκ, h⟩ := exists_mul_pow_le_volume g (div_pos hρ hs)
  refine ⟨κ, hκ, fun c hc x r hr => ?_⟩
  have hc0 := ha.trans_le hc
  have hs' := Real.sqrt_pos.2 hc0
  have h1 := ball_scaleMetric (g := g) hc0 x (r / √c)
  rw [mul_div_cancel₀ _ hs'.ne'] at h1
  rw [h1, volumeMeasure_scaleMetric hc0, Measure.smul_apply, smul_eq_mul]
  refine le_trans ?_ (mul_le_mul_right (h x _ ⟨div_pos hr.1 hs',
    div_le_div₀ hρ.le hr.2 hs (Real.sqrt_le_sqrt hc)⟩) _)
  rw [← ENNReal.ofReal_mul (by positivity), div_pow, mul_left_comm,
    mul_div_cancel₀ _ (pow_pos hs' n).ne']

end Published5
