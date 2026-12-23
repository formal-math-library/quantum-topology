/-
Limits of locally bounded sequences of functions holomorphic in a parameter.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.BoundedLimit
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Holomorphic dependence of limits

A sequence of holomorphic functions that is locally bounded, uniformly in the index, and converges
pointwise has a holomorphic limit. It is how solutions of the Beltrami equation inherit holomorphic
dependence on a parameter from their smooth approximations.

## Main results

* `MeasurableRiemann.differentiableOn_of_tendsto_of_locally_bounded`.
-/

open Filter Metric Set Topology

namespace MeasurableRiemann

/-- **Vitali's theorem, pointwise form**: if holomorphic functions on an open set converge
pointwise and are locally bounded uniformly in the index, the limit is holomorphic. -/
theorem differentiableOn_of_tendsto_of_locally_bounded {U : Set ℂ} (hU : IsOpen U)
    {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} (hF : ∀ n, DifferentiableOn ℂ (F n) U)
    (hb : ∀ t ∈ U, ∃ δ > 0, ∃ M : ℝ, ∀ n, ∀ s ∈ ball t δ ∩ U, ‖F n s‖ ≤ M)
    (hlim : ∀ t ∈ U, Tendsto (fun n => F n t) atTop (𝓝 (f t))) :
    DifferentiableOn ℂ f U := by
  intro t ht
  obtain ⟨δ, hδ, M, hM⟩ := hb t ht
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU t ht
  set r := min δ ε with hr_def
  have hr : 0 < r := lt_min hδ hε
  have hrU : ball t r ⊆ U := (ball_subset_ball (min_le_right _ _)).trans hball
  obtain ⟨H, hHd, hH⟩ := StableMappingClass.Moduli.exists_limit_of_bounded (hyperfilter ℕ)
    (G := F) (c := t) (R := r) (M := M) (Eventually.of_forall fun n => ⟨(hF n).mono hrU,
      fun w hw => hM n w ⟨ball_subset_ball (min_le_left _ _) hw, hrU hw⟩⟩)
  have heq : EqOn f H (ball t r) := by
    intro w hw
    obtain ⟨ρ, hwρ, hρr⟩ := exists_between (mem_ball.1 hw)
    have h1 := hH ρ hρr (fun _ => id) (Metric.tendstoUniformlyOn_iff.2 fun η hη =>
      Eventually.of_forall fun a z _ => by simpa using hη)
    exact tendsto_nhds_unique ((hlim w (hrU hw)).mono_left Nat.hyperfilter_le_atTop)
      (h1.tendsto_at (mem_closedBall.2 hwρ.le))
  exact (((hHd.congr heq).differentiableAt
    (isOpen_ball.mem_nhds (mem_ball_self hr)))).differentiableWithinAt

end MeasurableRiemann
