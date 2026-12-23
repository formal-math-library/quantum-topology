/-
A smooth pair that is a limit of gauge transforms in square mean is a gauge transform.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.ClosedOrbit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Operator
import Canon.Lemmas.SeibergWitten.Cylinder.EndInvariance.FrameShift

/-!
# Orbits of the gauge group are closed in square mean

The gauge action depends on a vector field only through its direction.  So the theorem on limits of
gauge transforms for smooth vector fields, applied to the unit field, holds when only the direction
is smooth.

## Main results

* `SeibergWitten.VortexLine.exists_gaugeField_eq_of_forall`: the orbits are closed.
-/

open Complex Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
  SeibergWitten.Cylinder
open FarTopology.InstantonClosed (meanNorm meanNorm_sq)
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}

/-- The norm of a smooth pair in square mean is bounded by the mean norm of its section. -/
theorem fieldNorm_zero_le (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {h : MonopoleFloer.Field Y} (hh : IsSmoothField h) :
    fieldNorm e 0 h ≤ 2 * meanNorm e (extendedSection (0, h)) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hi {f : Y → ℝ} (hf : Continuous f) : Integrable f (frameVolume e) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 := hh.1.continuous
  have h2 := hh.2.continuous
  have h3 := (contMDiff_extendedSection (w := (0, h)) ⟨contMDiff_const, hh⟩).continuous
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg zero_le_two ENNReal.toReal_nonneg, ?_⟩
  rw [mul_pow, meanNorm_sq he h3, ← integral_const_mul, Finset.sum_range_one]
  refine integral_mono (hi ?_) (hi (by fun_prop)) fun y => ?_
  · simp only [derivNormSq]
    fun_prop
  · have h4 : ‖extendedSection (0, h) y‖ ^ 2 = ‖h.2 y‖ ^ 2 + 1 / 4 * ∑ k, h.1 y k ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_extendedSection]
      simp only [Pi.zero_apply, real_inner_self_eq_norm_sq, ← sq]
      ring
    simp only [derivNormSq, h4, Real.norm_eq_abs, sq_abs]
    linarith [sq_nonneg ‖h.2 y‖]

variable [T2Space Y] {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- **Orbits of the gauge group are closed in square mean.** -/
theorem exists_gaugeField_eq_of_forall
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hu0 : ∀ y, u y ≠ 0)
    {w w' : MonopoleFloer.Field Y} (hw : IsSmoothField w) (hw' : IsSmoothField w')
    (h : ∀ η, 0 < η → ∃ l : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ l ∧ meanNorm e (extendedSection
      (0, gaugeField he u (fun y => exp (I * l y)) w - w')) ≤ η) :
    ∃ γ ∈ gaugeGroup Y, gaugeField he u γ w = w' := by
  -- the unit field
  let v : (y : Y) → TangentSpace (𝓡 3) y := fun y => ∑ i, direction he u y i • e i y
  have hvc (y : Y) (i : Fin 3) : he.coeff i y (v y) = direction he u y i :=
    coeff_sum_smul he y _ i
  have hv0 (y : Y) : v y ≠ 0 := fun h0 => by
    obtain ⟨t, -, ht⟩ := exists_pos_eq_smul_sum_direction he (hu0 y)
    exact hu0 y (ht.trans ((congrArg (t • ·) h0).trans (smul_zero t)))
  have hvu : direction he v = direction he u := funext fun y =>
    direction_eq_of_coeff_eq one_pos (sum_sq_direction he u (hu0 y)) fun i => by rw [hvc, one_mul]
  have hv : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun y => (⟨y, v y⟩ : TangentBundle (𝓡 3) Y)) :=
    contMDiffOn_univ.1 (he.contMDiffOn_of_coeff fun i => contMDiffOn_univ.2
      ((contMDiff_pi_space.1 hn i).congr fun y => hvc y i))
  have hG (γ : Y → ℂ) : gaugeField he u γ w = gaugeField he v γ w := by
    simp only [gaugeField, hvu]
  -- the sequence of gauge transformations
  choose l hl hle using fun n : ℕ => h (1 / (n + 1)) (by positivity)
  have hg (n : ℕ) : (fun y => exp (I * l n y)) ∈ gaugeGroup Y := by
    simpa [mul_comm] using exp_mem_gaugeGroup (hl n) 1
  simp only [hG] at hle ⊢
  refine exists_gaugeField_eq_of_tendsto hv hv0 hw' hw (k := 0) hg (squeeze_zero
    (fun n => Real.sqrt_nonneg _) (fun n => (fieldNorm_zero_le he ?_).trans
      (mul_le_mul_of_nonneg_left (hle n) zero_le_two)) ?_)
  · have h1 := isSmoothField_gaugeField (hvu ▸ hn) (hg n) hw
    exact ⟨h1.1.sub hw'.1, h1.2.sub hw'.2⟩
  · simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)

end SeibergWitten.VortexLine
