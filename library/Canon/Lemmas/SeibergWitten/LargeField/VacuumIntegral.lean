/-
The integral of the curvature of the vacua of a field with mild zeros.
-/
import Canon.Lemmas.SeibergWitten.LargeField.VacuumSize
import Canon.Lemmas.SeibergWitten.LargeField.ZerosContinuity

/-!
# The integral of the curvature of vacua

Let `v` be a field without divergence whose zeros are mild: the volume of the set where the length
of `v` is at most `ε` is of the order of a power of `ε` greater than two. Then the curvature of the
vacua of `v` is integrable, and for a compact family of fields the integrals are bounded.

## Main result

* `SeibergWitten.LargeField.exists_integral_norm_le_of_isVacuumData`: the bound.
-/

open Manifold MeasureTheory FurtherProofs.MonopoleKnot Set
open scoped ContDiff

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : Set W}
  {e : W → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : ∀ w, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e w) univ}
  {u : W → (x : Y) → TangentSpace (𝓡 3) x} {v : W → Y → Fin 3 → ℝ} (hE : IsFrameFamily e)
  (hdir : IsSmoothFunctionFamily fun w => direction (he w) (u w))
  (hn : ∀ w y, direction (he w) (u w) y ⬝ᵥ direction (he w) (u w) y = 1)
  (hv : IsSmoothFunctionFamily v)
  (hv0 : ∀ w y, FrameHodge.codifferential (he w) (fun k x => v w x k) y = 0) (hM : IsCompact M)

include hE hdir hn hv hv0 hM

/-- **The integral of the curvature of the vacua** is bounded, if the zeros are mild. -/
theorem exists_integral_norm_le_of_isVacuumData [MeasurableSpace Y] [BorelSpace Y]
    (hvol : ∃ C k : ℝ, 2 < k ∧ ∀ w ∈ M, ∀ ε > 0,
      (frameVolume (e w)).real {y | √(v w y ⬝ᵥ v w y) ≤ ε} ≤ C * ε ^ k) :
    ∃ B, ∀ w ∈ M, ∀ A τ, IsVacuumData (he w) (u w) (v w) A τ →
      Integrable A (frameVolume (e w)) ∧ ∫ y, ‖A y‖ ∂frameVolume (e w) ≤ B := by
  obtain ⟨C, hC⟩ := exists_norm_mul_dotProduct_self_le hE hdir hn hv hv0 hM
  obtain ⟨K, k, hk, hK⟩ := hvol
  obtain ⟨V, -, hV⟩ := hE.exists_frameVolume_le he hM
  obtain ⟨A', τ', hA', h⟩ := exists_isVacuumData hE hdir hn hv hv0
  refine ⟨|C| * (V + K * (2 / (k - 2))), fun w hw A τ hA => ?_⟩
  have := isFiniteMeasure_frameVolume (he w)
  obtain ⟨s, hs⟩ : ∃ s : Y → ℝ, s = fun y => √(v w y ⬝ᵥ v w y) := ⟨_, rfl⟩
  have hvc := (hv.contMDiff w).continuous
  have hsm : Measurable s := hs ▸ (hvc.dotProduct hvc).sqrt.measurable
  have hs0 (y : Y) : 0 ≤ s y := hs ▸ Real.sqrt_nonneg _
  have hsv (y : Y) : s y ^ 2 = v w y ⬝ᵥ v w y :=
    hs ▸ Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  replace hK : ∀ ε > 0, (frameVolume (e w)).real {y | s y ≤ ε} ≤ K * ε ^ k := hs ▸ hK w hw
  have h1 := ae_pos_of_rpow (by linarith) hK
  have h2 := integrable_inv_sq_of_rpow hsm hk hK
  -- the values are those of a function that is continuous off the zeros
  have h3 {y : Y} (hy : 0 < s y) : A y = A' w y := by
    have hy' : v w y ≠ 0 := fun h0 => hy.ne' (by simp [hs, h0])
    obtain ⟨x, hx⟩ := (h w y hy').1
    exact (hA.starCurvature_eq hy' hx).symm.trans ((hA' w).starCurvature_eq hy' hx)
  have h4 : AEStronglyMeasurable A (frameVolume (e w)) := by
    have h5 : ContinuousOn (A' w) {y | 0 < s y} := fun y (hy : 0 < s y) => by
      have h6 := (h w y fun h0 => hy.ne' (by simp [hs, h0])).2.1.continuousAt
      exact (h6.comp (f := fun y => (w, y)) (by fun_prop)).continuousWithinAt
    have h6 := h5.aestronglyMeasurable (μ := frameVolume (e w))
      (measurableSet_lt measurable_const hsm)
    rw [Measure.restrict_eq_self_of_ae_mem (s := {y | 0 < s y}) h1] at h6
    exact h6.congr (h1.mono fun y hy => (h3 hy).symm)
  have h5 : ∀ᵐ y ∂frameVolume (e w), ‖A y‖ ≤ |C| * (s y ^ 2)⁻¹ := by
    filter_upwards [h1] with y hy
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hy 2), hsv]
    exact (hC w hw A τ hA y).trans (le_abs_self C)
  have h6 : ∫ y, (s y ^ 2)⁻¹ ∂frameVolume (e w) ≤ V + K * (2 / (k - 2)) :=
    (integral_inv_sq_le_of_rpow hk hsm hs0 hK).trans (add_le_add_left (hV w hw) _)
  refine ⟨(h2.const_mul |C|).mono' h4 h5, ?_⟩
  refine (integral_mono_ae ((h2.const_mul |C|).mono' h4 h5).norm (h2.const_mul |C|) h5).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h6 (abs_nonneg C)

end SeibergWitten.LargeField
