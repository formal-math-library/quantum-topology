/-
Holomorphic families of coefficients and their limits of normalised solutions.
-/
import Canon.Lemmas.MeasurableRiemannMapping.Distortion
import Canon.Lemmas.MeasurableRiemannMapping.ParameterLimit
import Canon.Lemmas.MeasurableRiemannMapping.Smoothing

/-!
# Holomorphic families in `L^∞`

For a family `m t` holomorphic in `L^∞` with `‖m t‖ < 1` the smoothed coefficients are holomorphic
at each point and have, near each parameter, one bound less than one.  Normalised maps of these
dilatations that are holomorphic in `t` have limits holomorphic in `t`.

## Main results

* `MeasurableRiemann.differentiableOn_mollifyCutoff`.
* `MeasurableRiemann.differentiableOn_of_tendsto_normalised`.
-/

open Complex Filter MeasureTheory Metric Set Topology

noncomputable section

namespace MeasurableRiemann

variable {Λ : Set ℂ} {m : ℂ → Lp ℂ ⊤ (volume : Measure ℂ)}

/-- The smoothed coefficient of a holomorphic family is holomorphic at each point of the plane. -/
theorem differentiableOn_mollifyCutoff (hm : DifferentiableOn ℂ m Λ) (n : ℕ) (z : ℂ) :
    DifferentiableOn ℂ (fun t => mollifyCutoff n (m t : ℂ → ℂ) z) Λ :=
  (mollifyEval n z).differentiable.comp_differentiableOn hm

/-- Near each parameter the norms have a common bound less than one. -/
theorem exists_ball_norm_le (hΛ : IsOpen Λ) (hm : ContinuousOn m Λ) (h1 : ∀ t ∈ Λ, ‖m t‖ < 1)
    {t : ℂ} (ht : t ∈ Λ) :
    ∃ δ > 0, ball t δ ⊆ Λ ∧ ∃ k, 0 ≤ k ∧ k < 1 ∧ ∀ s ∈ ball t δ, ‖m s‖ ≤ k := by
  have hk : ‖m t‖ < (‖m t‖ + 1) / 2 := by linarith [h1 t ht]
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1
    (inter_mem (hΛ.mem_nhds ht)
      ((hm.continuousAt (hΛ.mem_nhds ht)).norm.preimage_mem_nhds (Iio_mem_nhds hk)))
  refine ⟨δ, hδ, fun s hs => (hsub hs).1, (‖m t‖ + 1) / 2, ?_, by linarith [h1 t ht],
    fun s hs => le_of_lt (hsub hs).2⟩
  linarith [norm_nonneg (m t)]

/-- **Holomorphic dependence of the limit.** Let `e n t` be normalised maps of dilatation at most
`‖m t‖` whose values are holomorphic in `t`.  If they converge at `z` for each `t`, the limit is
holomorphic in `t`. -/
theorem differentiableOn_of_tendsto_normalised (hΛ : IsOpen Λ) (hm : ContinuousOn m Λ)
    (h1 : ∀ t ∈ Λ, ‖m t‖ < 1) {e : ℕ → ℂ → ℂ ≃ₜ ℂ} {z : ℂ} {f : ℂ → ℂ}
    (he : ∀ n, ∀ t ∈ Λ, IsNormalised ‖m t‖ (e n t))
    (hhol : ∀ n, DifferentiableOn ℂ (fun t => e n t z) Λ)
    (hlim : ∀ t ∈ Λ, Tendsto (fun n => e n t z) atTop (𝓝 (f t))) :
    DifferentiableOn ℂ f Λ := by
  refine differentiableOn_of_tendsto_of_locally_bounded hΛ hhol (fun t ht => ?_) hlim
  obtain ⟨δ, hδ, -, k, hk0, hk1, hk⟩ := exists_ball_norm_le hΛ hm h1 ht
  obtain ⟨M, -, hM⟩ := exists_forall_norm_le hk0 hk1 ‖z‖
  refine ⟨δ, hδ, M, fun n s hs => hM _ ?_ z le_rfl⟩
  exact { he n s hs.2 with
    norm_wirtingerBar_le := fun w => ((he n s hs.2).norm_wirtingerBar_le w).trans
      (mul_le_mul_of_nonneg_right (hk s hs.1) (norm_nonneg _)) }

end MeasurableRiemann
