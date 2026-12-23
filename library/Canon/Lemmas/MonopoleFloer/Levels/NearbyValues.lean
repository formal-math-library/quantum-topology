/-
The values of stationary pairs of near perturbations at near times are bounded.
-/
import Canon.Lemmas.MonopoleFloer.Levels.NearSlopes
import Canon.Lemmas.MonopoleFloer.Levels.StationaryDegree

/-!
# Bounded values

The critical points of a datum of monopole Floer theory are compact up to gauge transformations.  So
each of them has a value of bounded size, if the integer is its degree.  The bound holds for all
small perturbations at near times of a path of data.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_fieldNorm_gaugeField_le`: the stationary
  pairs are bounded in a gauge.
* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_abs_value_le`: the bound of the values.
-/

open scoped ContDiff Manifold Topology
open Filter Set Manifold MeasureTheory MonopoleFloer SeibergWitten

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] (P : DataPath Y)

/-- The stationary pairs at near times are bounded in square mean, in a gauge. -/
theorem exists_forall_fieldNorm_gaugeField_le (t : ℝ) : ∃ ρ > 0, ∃ R : ℝ, ∀ s, |s - t| < ρ → ∀ x,
    IsStationary (P.datum s).isLocalFrameOn (P.datum s).field (P.datum s).perturbation x →
      ∃ g ∈ gaugeGroup (P.datum s).Slice, fieldNorm (P.datum s).frame 0
        (gaugeField (P.datum s).isLocalFrameOn (P.datum s).field g x) ≤ R := by
  borelize Y
  obtain ⟨C, hC⟩ := P.exists_fieldNorm_gradient_transfer_le t
  obtain ⟨ρ₁, hρ₁, h1⟩ := P.exists_fieldNorm_transfer_le t
  obtain ⟨ρ₂, hρ₂, h2⟩ := Metric.eventually_nhds_iff.1 hC
  obtain ⟨R, hR⟩ := exists_fieldNorm_gaugeField_le_of_gradient (he := P.isLocalFrameOn t)
    (P.datum t).contMDiff_field (P.datum t).field_ne_zero
      (|C| * ρ₁ + fieldNorm (P.frame t) 0 (-(P.form t, 0)))
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, 2 * R, fun s hs (x : MonopoleFloer.Field Y) hx => ?_⟩
  obtain ⟨hs1, hs2⟩ := lt_min_iff.1 hs
  have hz : IsSmoothField (P.transfer s t x) := isSmoothField_transfer hx.smooth
  have hf := P.isSmoothField_form t
  have h3 : P.slope t (P.transfer s t x) 0 =
      P.slope t (P.transfer s t x) (P.form t, 0) + -(P.form t, 0) := by
    rw [← slope_add, add_neg_cancel]
  have h4 := (h2 hs2 x hx).trans (mul_le_mul (le_abs_self C) hs1.le (abs_nonneg _) (abs_nonneg _))
  obtain ⟨g, hg, hgR⟩ := hR _ hz ((congrArg _ h3).trans_le ((fieldNorm_add_le (P.isLocalFrameOn t) 0
    (P.isSmoothField_slope t hz hf) ⟨hf.1.neg, hf.2.neg⟩).trans (add_le_add_left h4 _)))
  refine ⟨g, hg, ?_⟩
  have h5 := (h1 s hs1.le _ (isSmoothField_gaugeField (SeibergWitten.contMDiff_direction
    (P.isLocalFrameOn s) (P.datum s).field (P.datum s).contMDiff_field (P.datum s).field_ne_zero) hg
      hx.smooth)).2
  rw [transfer_gaugeField] at h5
  exact h5.trans (mul_le_mul_of_nonneg_left hgR zero_le_two)

/-- **The values are bounded** for near perturbations at near times. -/
theorem exists_forall_abs_value_le (t : ℝ) : ∃ ρ > 0, ∃ C, ∀ {s}, |s - t| < ρ →
    ∀ {q} {hq : IsTame (P.datum s).isLocalFrameOn (P.datum s).field q},
      (P.datum s).IsSmallChange ρ q → ∀ x, IsStationary (P.datum s).isLocalFrameOn
        (P.datum s).field q x → ∀ m, ((P.datum s).perturb hq).HasDegree x m →
          |((P.datum s).perturb hq).value x m| ≤ C := by
  borelize Y
  have hM : IsCompact (Metric.closedBall t 1) := isCompact_closedBall t 1
  obtain ⟨ρ₁, hρ₁, R, hR⟩ := P.exists_forall_fieldNorm_gaugeField_le t
  obtain ⟨C, hC⟩ := P.exists_abs_chernSimonsDirac_add_le_of_isCompact hM (3 + ‖imQCLM‖)
  obtain ⟨V, hV0, hV⟩ := LargeField.IsFrameFamily.exists_frameVolume_le
    ⟨P.frame 0, P.isLocalFrameOn 0, P.contMDiff_frame⟩ P.isLocalFrameOn hM
  obtain ⟨F, hF0, hF⟩ := LargeField.exists_norm_le_of_isCompact hM fun _ : Unit =>
    (P.contMDiff_form : IsSmoothFunctionFamily P.form)
  set B := 2 * √V * F
  set S := R + 2 * √V + B + 1
  refine ⟨min 1 ρ₁, lt_min one_pos hρ₁, C + B * R + 4 * S ^ 2, fun {s} hs q hq hch x hx m hm => ?_⟩
  obtain ⟨hs1, hs2⟩ := lt_min_iff.1 hs
  have hsM : s ∈ Metric.closedBall t 1 := Metric.mem_closedBall.2 hs1.le
  have hρ : 0 ≤ min 1 ρ₁ := (lt_min one_pos hρ₁).le
  have hρ1 : min 1 ρ₁ ≤ 1 := min_le_left _ _
  obtain ⟨x₀, hx₀, hR₀, g, hg, hz, hzx, l, hl, hl'⟩ :=
    hch.exists_isStationary_gaugeField (hq := hq) (hR s hs2) hx hm
  have hc : (P.datum s).perturbation = fun _ => (P.form s, 0) := rfl
  have hV' := Real.sqrt_le_sqrt (hV s hsM)
  have hB : fieldNorm (P.datum s).frame 0 (P.form s, 0) ≤ B :=
    (SliceDatum.fieldNorm_zero_le_of_forall_norm_le (D := P.datum s) (P.isSmoothField_form s) hF0
      fun p => ⟨hF () s hsM p, norm_zero.trans_le hF0⟩).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV' zero_le_two) hF0)
  have h1 := hC s hsM x₀ hx₀ _ (SliceDatum.zeroPart_mem_symmOps (D := (P.datum s).perturb hq)
    hz.smooth) ((hch.norm_zeroPart_sub_le hc hz hx₀.smooth hρ hzx).trans
      (mul_le_of_le_one_right (by positivity) hρ1)) l hl
  have h2 := hch.abs_value_sub_le (hq := hq) hc hz hx₀ hρ hρ1 hzx (R := S)
    (add_le_add_left (add_le_add (add_le_add hR₀ (mul_le_mul_of_nonneg_left hV' zero_le_two)) hB) 1)
      l
  have h3 := SliceDatum.value_eq hc hx₀.smooth l
  have h4 := abs_fieldInner_le (P.datum s).isLocalFrameOn (P.isSmoothField_form s) hx₀.smooth
  have h5 : |fieldInner (P.datum s).frame (P.form s, 0) x₀| ≤ B * R :=
    h4.trans (mul_le_mul hB hR₀ (Real.sqrt_nonneg _) (by positivity))
  have h6 : 4 * S ^ 2 * min 1 ρ₁ ≤ 4 * S ^ 2 := mul_le_of_le_one_right (by positivity) hρ1
  rw [← hl']
  rw [h3] at h2
  rw [abs_le] at h1 h2 h5 ⊢
  constructor <;> linarith

end FurtherProofs.MonopoleKnot.DataPath
