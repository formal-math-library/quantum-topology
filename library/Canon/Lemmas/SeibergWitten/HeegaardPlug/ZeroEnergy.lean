/-
The energy of the connection zero for an exact field.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ZeroDilation
import Canon.Lemmas.SeibergWitten.LargeField.ZerosIntegral

/-!
# The energy of the connection zero

The curvature of the vacua of an exact field is smooth off the zeros of the field.  If these are
flat it is integrable, so the connection zero has an energy.

## Main result

* `SeibergWitten.HeegaardPlug.ExactField.exists_isZeroEnergy`: the energy.
-/

open Manifold MeasureTheory Metric Set
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug.ExactField

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
  {F : ExactField o} {J : Type*} [Finite J] {σ : J → ℝ} {ρ : ℝ}
  {f : J → OpenPartialHomeomorph (ℂ × ℝ) M} {n : M → Fin 3 → ℝ}

/-- The curvature of the vacua is integrable, if the zeros of the field are flat. -/
theorem integrable_of_isVacuumData [MeasurableSpace M] [BorelSpace M]
    (hf : ∀ j, F.IsFlatZero (σ j) ρ (f j)) (hσ : ∀ j, |σ j| = 1) (hρ : 0 < ρ)
    (hz : ∀ x, F.field x = 0 → ∃ j, x = f j 0) (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n)
    (hn0 : ∀ x, n x ≠ 0) {A : M → Fin 3 → ℝ} {τ : M → Fin 3 → Fin 3 → ℝ}
    (hA : IsVacuumData F.isFrame (fun x => F.vector (n x) x) F.field A τ)
    (hc : ∀ x, F.field x ≠ 0 → ContinuousAt A x) : Integrable A (frameVolume F.frame) := by
  cases nonempty_fintype J
  have := isFiniteMeasure_frameVolume F.isFrame
  have hv : Continuous fun x => F.field x ⬝ᵥ F.field x :=
    F.contMDiff.continuous.dotProduct F.contMDiff.continuous
  choose B hB using fun j => IsFlatZero.exists_norm_mul_le hn hn0 hA (hf j) (hσ j) hρ
  -- the bound off the zeros
  have hU : IsOpen (⋃ j, f j '' ball 0 (1 / 4)) := isOpen_iUnion fun j =>
    (f j).isOpen_image_of_subset_source isOpen_ball ((ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by norm_num))).trans (hf j).closedBall_subset)
  obtain ⟨B', hB'⟩ := hU.isClosed_compl.isCompact.exists_bound_of_continuousOn
    (f := fun x => ‖A x‖ * (F.field x ⬝ᵥ F.field x)) fun x hx => by
      refine ((hc x fun h => hx ?_).norm.mul hv.continuousAt).continuousWithinAt
      obtain ⟨j, rfl⟩ := hz x h
      exact mem_iUnion.2 ⟨j, mem_image_of_mem _ (mem_ball_self (by norm_num))⟩
  have hK (x : M) : ‖A x‖ * (F.field x ⬝ᵥ F.field x) ≤ |B'| + ∑ j, |B j| := by
    by_cases hx : x ∈ ⋃ j, f j '' ball 0 (1 / 4)
    · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hx
      have h1 := Finset.single_le_sum (fun i _ => abs_nonneg (B i)) (Finset.mem_univ j)
      linarith [hB j p (ball_subset_closedBall hp), le_abs_self (B j), abs_nonneg B']
    · have h1 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => abs_nonneg (B j)
      linarith [(le_abs_self _).trans (hB' x hx), le_abs_self B']
  obtain ⟨C, hC⟩ := exists_volume_le hf hσ hρ hz
  have h0 : ∀ᵐ x ∂frameVolume F.frame, 0 < F.field x ⬝ᵥ F.field x :=
    (ae_pos_of_rpow (p := 3) (by norm_num) (by simpa using hC)).mono fun x hx => Real.sqrt_pos.1 hx
  refine ((integrable_inv_sq_of_rpow hv.sqrt.measurable (p := 3) (by norm_num)
    (by simpa using hC)).const_mul
    (|B'| + ∑ j, |B j|)).mono' ?_ ?_
  · rw [← Measure.restrict_eq_self_of_ae_mem (s := {x | 0 < F.field x ⬝ᵥ F.field x}) h0]
    refine ContinuousOn.aestronglyMeasurable (fun x hx => (hc x fun h => ?_).continuousWithinAt)
      (isOpen_lt continuous_const hv).measurableSet
    simp [h] at hx
  · filter_upwards [h0] with x hx
    rw [Real.sq_sqrt hx.le, ← div_eq_mul_inv, le_div_iff₀ hx]
    exact hK x

/-- **The connection zero has an energy**, if the zeros of the field are flat. -/
theorem exists_isZeroEnergy (hf : ∀ j, F.IsFlatZero (σ j) ρ (f j)) (hσ : ∀ j, |σ j| = 1)
    (hρ : 0 < ρ) (hz : ∀ x, F.field x = 0 → ∃ j, x = f j 0)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn0 : ∀ x, n x ≠ 0) : ∃ c, F.IsZeroEnergy n c := by
  borelize M
  obtain ⟨A, τ, hA, h1⟩ := F.exists_isVacuumData (isSmoothFunctionFamily_const hn) fun _ => hn0
  exact ⟨_, A 0, τ 0, hA 0, integrable_of_isVacuumData hf hσ hρ hz hn hn0 (hA 0) fun x hx =>
    (h1 0 x hx).2.comp (f := fun x => ((0 : ℝ), x)) (by fun_prop), rfl⟩

end SeibergWitten.HeegaardPlug.ExactField
