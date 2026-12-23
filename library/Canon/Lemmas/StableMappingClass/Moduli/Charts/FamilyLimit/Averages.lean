/-
Limits of locally bounded holomorphic functions and their means on circles.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.BoundedLimit
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.CircleAverage

/-!
# Locally bounded families of holomorphic functions

Along an ultrafilter, holomorphic functions that are eventually bounded near each point of an
open set converge uniformly on its compact subsets to their pointwise limit.  The mean on a circle
about `0` of a function holomorphic on an annulus does not depend on the radius, and the
inversion `v ↦ t / v` carries the mean on one circle to the mean on the other.

## Main results

* `StableMappingClass.Moduli.differentiableOn_limUnder_of_bounded`
* `StableMappingClass.Moduli.circleAverage_eq_of_annulus`
* `StableMappingClass.Moduli.circleAverage_comp_div`
-/

open Set Filter Topology Metric Real Complex

noncomputable section

namespace StableMappingClass.Moduli

/-- **Locally bounded holomorphic functions converge along an ultrafilter** to their pointwise
limit, uniformly on compact sets, and the limit is holomorphic. -/
theorem differentiableOn_limUnder_of_bounded {α : Type*} (u : Ultrafilter α) {G : α → ℂ → ℂ}
    {D : Set ℂ} (hD : IsOpen D) (h : ∀ c ∈ D, ∃ r > 0, ∃ M, ∀ᶠ a in (u : Filter α),
      DifferentiableOn ℂ (G a) (ball c r) ∧ ∀ z ∈ ball c r, ‖G a z‖ ≤ M) :
    DifferentiableOn ℂ (fun z => limUnder (u : Filter α) (fun a => G a z)) D ∧
      ∀ K ⊆ D, IsCompact K → TendstoUniformlyOn G
        (fun z => limUnder (u : Filter α) (fun a => G a z)) (u : Filter α) K := by
  set g : ℂ → ℂ := fun z => limUnder (u : Filter α) (fun a => G a z)
  have hloc : ∀ c ∈ D, ∃ ρ > 0, DifferentiableOn ℂ g (ball c ρ) ∧
      TendstoUniformlyOn G g (u : Filter α) (ball c ρ) := by
    intro c hc
    obtain ⟨r, hr, M, hM⟩ := h c hc
    obtain ⟨H, hH, hlim⟩ := exists_limit_of_bounded u hM
    have hcl : TendstoUniformlyOn G H (u : Filter α) (closedBall c (r / 2)) :=
      hlim (r / 2) (half_lt_self hr) (fun _ => id) (Metric.tendstoUniformlyOn_iff.2 fun ε hε =>
        Eventually.of_forall fun a z _ => by simpa using hε)
    have he : EqOn H g (ball c (r / 2)) := fun z hz =>
      ((hcl.tendsto_at (ball_subset_closedBall hz)).limUnder_eq).symm
    exact ⟨r / 2, half_pos hr, (hH.mono (ball_subset_ball (by linarith))).congr he.symm,
      (hcl.mono ball_subset_closedBall).congr_right he⟩
  refine ⟨fun c hc => ?_, (tendstoLocallyUniformlyOn_iff_forall_isCompact hD).1 ?_⟩
  · obtain ⟨ρ, hρ, hd, -⟩ := hloc c hc
    exact (hd.differentiableAt (ball_mem_nhds c hρ)).differentiableWithinAt
  · intro s hs c hc
    obtain ⟨ρ, hρ, -, hu⟩ := hloc c hc
    exact ⟨ball c ρ, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds c hρ), hu s hs⟩

/-- The mean on circles about `0` of a function holomorphic on an annulus is constant. -/
theorem circleAverage_eq_of_annulus {f : ℂ → ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hf : DifferentiableOn ℂ f {z | r ≤ ‖z‖ ∧ ‖z‖ ≤ R}) :
    circleAverage f 0 R = circleAverage f 0 r := by
  have hne : ∀ z ∈ {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R}, z - 0 ≠ 0 := fun z hz h => by
    rw [sub_zero] at h
    rw [h, mem_ofPred_eq, norm_zero] at hz
    linarith
  have hsub : closedBall (0 : ℂ) R \ ball 0 r ⊆ {z | r ≤ ‖z‖ ∧ ‖z‖ ≤ R} := fun z hz => by
    simp only [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt] at hz
    exact ⟨hz.2, hz.1⟩
  have hg : DifferentiableOn ℂ (fun z => (z - 0)⁻¹ • f z) {z | r ≤ ‖z‖ ∧ ‖z‖ ≤ R} :=
    ((differentiableOn_id.sub_const _).inv hne).smul hf
  rw [circleAverage_eq_circleIntegral (hr.trans_le hrR).ne', circleAverage_eq_circleIntegral hr.ne',
    circleIntegral_eq_of_differentiable_on_annulus_off_countable hr hrR countable_empty
      (hg.continuousOn.mono hsub) fun z hz => ?_]
  refine hg.differentiableAt (mem_of_superset ((isOpen_ball.sdiff isClosed_closedBall).mem_nhds
    hz.1) fun x hx => hsub ⟨ball_subset_closedBall hx.1, fun h => hx.2 (ball_subset_closedBall h)⟩)

/-- The inversion `v ↦ t / v` carries the mean on the circle of radius `r` to the mean on the
circle of radius `‖t‖ / r`. -/
theorem circleAverage_comp_div (f : ℂ → ℂ) (t : ℂ) (r : ℝ) :
    circleAverage (fun v => f (t / v)) 0 r = circleAverage f 0 (‖t‖ / r) := by
  rw [circleAverage_eq_circleAverage_zero_one (f := fun v => f (t / v))]
  have hinv : (fun z : ℂ => f (t / (r * z + 0))) = fun z => (fun w => f (t / r * w)) z⁻¹ := by
    funext z
    rw [add_zero, ← div_div, div_eq_mul_inv]
  rw [hinv, circleAverage_zero_one_congr_inv (f := fun w => f (t / r * w))]
  conv_rhs => rw [circleAverage_eq_integral_add (arg t)]
  simp only [circleAverage, circleMap_zero]
  congr 2 with θ
  congr 1
  conv_lhs => rw [← norm_mul_exp_arg_mul_I t]
  rw [ofReal_one, one_mul, ofReal_div, ofReal_add, add_mul, Complex.exp_add]
  ring

/-- Uniform convergence on a circle gives convergence of the means. -/
theorem tendsto_circleAverage {α : Type*} {l : Filter α} {G : α → ℂ → ℂ} {g : ℂ → ℂ} {r : ℝ}
    (hr : 0 ≤ r) (h : TendstoUniformlyOn G g l (sphere 0 r))
    (hc : ∀ᶠ a in l, ContinuousOn (G a) (sphere 0 r)) (hg : ContinuousOn g (sphere 0 r)) :
    Tendsto (fun a => circleAverage (G a) 0 r) l (𝓝 (circleAverage g 0 r)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h (ε / 2) (half_pos hε), hc] with a ha hca
  rw [dist_eq_norm, circleAverage, circleAverage, ← smul_sub,
    ← intervalIntegral.integral_sub
      ((hca.circleIntegrable hr)) ((hg.circleIntegrable hr))]
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (2 * π)⁻¹ * ‖∫ θ in 0..2 * π, (G a (circleMap 0 r θ) - g (circleMap 0 r θ))‖
      ≤ (2 * π)⁻¹ * (ε / 2 * |2 * π - 0|) := by
        refine mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le_const
          fun θ _ => ?_) (by positivity)
        rw [← dist_eq_norm, dist_comm]
        exact (ha _ (circleMap_mem_sphere 0 hr θ)).le
    _ = ε / 2 := by
        rw [sub_zero, abs_of_pos two_pi_pos]
        field_simp
    _ < ε := half_lt_self hε

end StableMappingClass.Moduli
