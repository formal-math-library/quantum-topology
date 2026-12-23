/-
The parametrisation of a surgery cap.
-/
import Canon.Lemmas.Riemannian.Elliptisation.Necks.Pullback
import Canon.Lemmas.Riemannian.Surgery.Existence.CapCurvature

/-!
# The parametrisation of a surgery cap

* `Riemannian.Surgery.IsSurgeryCap.pullsBackNear_chart`: the parametrisation in a chart.
* `Riemannian.Surgery.IsSurgeryCap.abs_sub_capCoord_le`: the rescaled pullback against the cap.
* `Riemannian.Surgery.IsSurgeryCap.norm_sq_div_le`, `le_norm_sq_div`: outside the unit ball the
  rescaled pullback lies between `|x|⁻²` and `3 |x|⁻²` times the Euclidean metric.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Bundle Set Filter
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

noncomputable section

set_option maxSynthPendingDepth 5

namespace Riemannian.Surgery

open Coord (Space)
open StandardCap (capCoord capCoord_of_one_le)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
  {δ Q : ℝ} {ψ : Space 3 → M} {x : Space 3}

/-- Read in a chart, the parametrisation of a cap is smooth and pulls the coordinate metric back
to the pullback. -/
theorem IsSurgeryCap.pullsBackNear_chart (h : IsSurgeryCap g δ Q ψ)
    (hx : x ∈ Metric.ball 0 (Real.exp δ⁻¹)) {e : OpenPartialHomeomorph M (Space 3)}
    (he : e ∈ atlas (Space 3) M) (hxe : ψ x ∈ e.source) :
    ContDiffAt ℝ ∞ (e ∘ ψ) x ∧
      PullsBackNear (pullback g ψ) (chartMetric g.inner e) (e ∘ ψ) x := by
  have hr : OpenPartialHomeomorph.refl (Space 3) ∈ atlas (Space 3) (Space 3) := by simp
  obtain ⟨h1, h2⟩ := pullsBackNear_chartMetric_comap (N := Space 3) (M := M)
    (fun z => pullback g ψ z) g.inner hr he (y := x) (mem_univ x) hxe
    Metric.isOpen_ball hx h.contMDiffOn (fun z _ v w => rfl)
  rw [chartMetric_refl] at h2
  exact ⟨h1, h2⟩

/-- The rescaled pullback is within `δ / (1 + |x|)²` of the standard cap. -/
theorem IsSurgeryCap.abs_sub_capCoord_le (h : IsSurgeryCap g δ Q ψ) (hδ : 0 < δ)
    (hx : x ∈ Metric.ball 0 (Real.exp δ⁻¹)) (u v : Space 3) :
    |Q * pullback g ψ x u v - capCoord x u v| ≤ δ / (1 + ‖x‖) ^ 2 * ‖u‖ * ‖v‖ := by
  have h0 := h.close 0 (by simpa using inv_nonneg.2 hδ.le) x hx
  rw [norm_iteratedFDeriv_zero, add_zero] at h0
  have h1 := (Q • pullback g ψ x - capCoord x).le_opNorm₂ u v
  have h2 : ‖Q • pullback g ψ x - capCoord x‖ ≤ δ / (1 + ‖x‖) ^ 2 :=
    (le_div_iff₀ (by positivity)).2 (by linarith)
  simp only [sub_apply, smul_apply, smul_eq_mul, Real.norm_eq_abs] at h1
  refine h1.trans ?_
  gcongr

/-- Outside the unit ball the rescaled pullback is at least `|x|⁻²` times the Euclidean metric. -/
theorem IsSurgeryCap.norm_sq_div_le (h : IsSurgeryCap g δ Q ψ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hx : x ∈ Metric.ball 0 (Real.exp δ⁻¹)) (hx1 : 1 ≤ ‖x‖) (u : Space 3) :
    ‖u‖ ^ 2 / ‖x‖ ^ 2 ≤ Q * pullback g ψ x u u := by
  have h1 := (abs_le.1 (h.abs_sub_capCoord_le hδ hx u u)).1
  rw [capCoord_of_one_le hx1, real_inner_self_eq_norm_sq] at h1
  have hx0 : 0 < ‖x‖ ^ 2 := by positivity
  have h2 : δ / (1 + ‖x‖) ^ 2 * ‖u‖ * ‖u‖ ≤ ‖u‖ ^ 2 / ‖x‖ ^ 2 := by
    rw [mul_assoc, ← pow_two, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hx0]
    nlinarith [mul_le_mul_of_nonneg_right hδ1 (mul_nonneg (sq_nonneg ‖u‖) hx0.le),
      mul_nonneg (sq_nonneg ‖u‖) (norm_nonneg x), sq_nonneg ‖u‖]
  have h3 : 2 / ‖x‖ ^ 2 * ‖u‖ ^ 2 = 2 * (‖u‖ ^ 2 / ‖x‖ ^ 2) := by ring
  linarith

/-- Outside the unit ball the rescaled pullback is at most `3 |x|⁻²` times the Euclidean
metric. -/
theorem IsSurgeryCap.le_norm_sq_div (h : IsSurgeryCap g δ Q ψ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hx : x ∈ Metric.ball 0 (Real.exp δ⁻¹)) (hx1 : 1 ≤ ‖x‖) (u : Space 3) :
    Q * pullback g ψ x u u ≤ 3 * ‖u‖ ^ 2 / ‖x‖ ^ 2 := by
  have h1 := (abs_le.1 (h.abs_sub_capCoord_le hδ hx u u)).2
  rw [capCoord_of_one_le hx1, real_inner_self_eq_norm_sq] at h1
  have hx0 : 0 < ‖x‖ ^ 2 := by positivity
  have h2 : δ / (1 + ‖x‖) ^ 2 * ‖u‖ * ‖u‖ ≤ ‖u‖ ^ 2 / ‖x‖ ^ 2 := by
    rw [mul_assoc, ← pow_two, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hx0]
    nlinarith [mul_le_mul_of_nonneg_right hδ1 (mul_nonneg (sq_nonneg ‖u‖) hx0.le),
      mul_nonneg (sq_nonneg ‖u‖) (norm_nonneg x), sq_nonneg ‖u‖]
  have h3 : 2 / ‖x‖ ^ 2 * ‖u‖ ^ 2 = 2 * (‖u‖ ^ 2 / ‖x‖ ^ 2) := by ring
  have h4 : 3 * ‖u‖ ^ 2 / ‖x‖ ^ 2 = 3 * (‖u‖ ^ 2 / ‖x‖ ^ 2) := by ring
  linarith

end Riemannian.Surgery

end
