/-
The volume of the image of a set under a smooth map.
-/
import Canon.Lemmas.Manifold.Divergence.ChartDensity
import Canon.Lemmas.Manifold.FrameVolumeImage
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The volume of images

The volume of the image of a subset of a compact set, under a smooth map between spaces of the same
dimension, is at most a multiple of the volume of the set.

## Main results

* `Manifold.exists_frameVolume_image_le`: this bound.
-/

open scoped Manifold ContDiff ENNReal Topology
open MeasureTheory Module Set Filter

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}

/-- The volume of the image of a small compact set. -/
private theorem exists_nhds_frameVolume_image_le (he : IsLocalFrameOn I E ∞ e univ) {f : E → M}
    {p : E} (hf : ContMDiffAt 𝓘(ℝ, E) I ∞ f p) : ∃ U ∈ 𝓝 p, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ S ⊆ U, IsCompact S → frameVolume e (f '' S) ≤ C * (finBasis ℝ E).addHaar S := by
  set φ := extChartAt I (f p)
  have hp : f p ∈ φ.source := mem_extChartAt_source (f p)
  let g : E → E := fun q => φ (f q)
  have hg : ContDiffAt ℝ ∞ g p := contMDiffAt_iff_contDiffAt.1
    ((contMDiffAt_extChartAt (I := I) (n := ∞) (x := f p)).comp p hf)
  have h1 : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 1 g q ∧ |(fderiv ℝ g q).det| < |(fderiv ℝ g p).det| + 1 :=
    ((hg.of_le (by simp)).eventually (by simp)).and
      ((ContinuousLinearMap.continuous_det.continuousAt.comp
        (hg.fderiv_right (m := ∞) le_rfl).continuousAt).abs.eventually_lt_const (by simp))
  have hT : φ.target ∈ 𝓝 (g p) :=
    (isOpen_extChartAt_target_of_boundaryless (f p)).mem_nhds (mem_extChartAt_target (f p))
  have h0 : ∀ᶠ q in 𝓝 p, ContinuousAt f q :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (hf.of_le (by simp))).mono
      fun q hq => hq.continuousAt
  have h2 : ∀ᶠ q in 𝓝 p, f q ∈ φ.source ∧
      (chartDensity e (f p) (g q)).toReal < (chartDensity e (f p) (g p)).toReal + 1 :=
    (hf.continuousAt.eventually (extChartAt_source_mem_nhds (I := I) (f p))).and
      ((((contDiffOn_toReal_chartDensity he (f p)).continuousOn.continuousAt hT).comp
        (f := g) hg.continuousAt).eventually_lt_const (by simp))
  refine ⟨_, (h0.and h1).and h2, ENNReal.ofReal ((chartDensity e (f p) (g p)).toReal + 1) *
    ENNReal.ofReal (|(fderiv ℝ g p).det| + 1), ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top, fun S hS hSc => ?_⟩
  have hSf : IsCompact (f '' S) :=
    hSc.image_of_continuousOn fun q hq => (hS hq).1.1.continuousWithinAt
  have h3 : φ.target ∩ φ.symm ⁻¹' (f '' S) ⊆ g '' S := by
    rintro y ⟨hy, q, hq, hqy⟩
    exact ⟨q, hq, (congrArg φ hqy).trans (φ.right_inv hy)⟩
  rw [frameVolume_apply_of_subset e (f p) hSf.measurableSet ?_,
    chartVolume_apply e (f p) hSf.measurableSet]
  · calc _ ≤ ∫⁻ y in g '' S, ENNReal.ofReal ((chartDensity e (f p) (g p)).toReal + 1)
          ∂(finBasis ℝ E).addHaar := by
          refine (setLIntegral_mono' ?_ fun y hy => ?_).trans (lintegral_mono_set h3)
          · exact measurableSet_extChartAt_target_inter_preimage (f p) hSf.measurableSet
          · obtain ⟨q, hq, rfl⟩ := h3 hy
            rw [← ENNReal.ofReal_toReal (chartDensity_ne_top he (f p) hy.1)]
            exact ENNReal.ofReal_le_ofReal (hS hq).2.2.le
      _ = ENNReal.ofReal ((chartDensity e (f p) (g p)).toReal + 1) *
          (finBasis ℝ E).addHaar (g '' S) := setLIntegral_const _ _
      _ ≤ _ := by
        rw [mul_assoc]
        gcongr
        have h4 (q : E) (hq : q ∈ S) : HasFDerivWithinAt g (fderiv ℝ g q) S q :=
          ((hS hq).1.2.1.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
        exact (addHaar_image_le_lintegral_abs_det_fderiv _ hSc.measurableSet h4).trans
          ((setLIntegral_mono' hSc.measurableSet fun q hq =>
            ENNReal.ofReal_le_ofReal (hS hq).1.2.2.le).trans_eq (setLIntegral_const _ _))
  · rintro _ ⟨q, hq, rfl⟩
    rw [← extChartAt_source (I := I)]
    exact (hS hq).2.1

/-- **The volume of the image of a set** is at most a multiple of the volume of the set. -/
theorem exists_frameVolume_image_le (he : IsLocalFrameOn I E ∞ e univ) {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasurableSpace P] [BorelSpace P] (μ : Measure P)
    [μ.IsAddHaarMeasure] (T : E ≃L[ℝ] P) {f : P → M} {K : Set P} (hK : IsCompact K)
    (hf : ∀ p ∈ K, ContMDiffAt 𝓘(ℝ, P) I ∞ f p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ S ⊆ K, IsCompact S → frameVolume e (f '' S) ≤ C * μ S := by
  have h1 (p : P) (hp : p ∈ K) := exists_nhds_frameVolume_image_le he (f := f ∘ T) (p := T.symm p)
    (ContMDiffAt.comp (I' := 𝓘(ℝ, P)) _ (by simpa using hf p hp) T.contDiff.contMDiff.contMDiffAt)
  choose! U hU C hC hUC using h1
  have h2 (p : P) (hp : p ∈ K) : ∃ V ∈ 𝓝 p, IsClosed V ∧ V ⊆ T.symm ⁻¹' U p := by
    obtain ⟨V, hV, hVc, hVU⟩ :=
      exists_mem_nhds_isClosed_subset (T.symm.continuous.continuousAt (hU p hp))
    exact ⟨V, hV, hVc, hVU⟩
  choose! V hV hVc hVU using h2
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover V hV
  have := T.toLinearEquiv.finiteDimensional
  have := T.isAddHaarMeasure_map (finBasis ℝ E).addHaar
  set c := ((finBasis ℝ E).addHaar.map T).addHaarScalarFactor μ
  have hc (A : Set P) : (finBasis ℝ E).addHaar (T.symm '' A) = c * μ A := by
    have h3 : T.symm '' A = T ⁻¹' A := T.symm.toEquiv.image_eq_preimage_symm A
    refine (congrArg _ h3).trans ((T.toHomeomorph.measurableEmbedding.map_apply _ _).symm.trans ?_)
    exact congrArg (fun m : Measure P => m A)
      (Measure.isAddLeftInvariant_eq_smul ((finBasis ℝ E).addHaar.map T) μ)
  refine ⟨(∑ p ∈ t, C p) * c, ENNReal.mul_ne_top (ENNReal.sum_ne_top.2 fun p hp =>
    hC p (htK p hp)) ENNReal.coe_ne_top, fun S hS hSc => ?_⟩
  calc frameVolume e (f '' S) ≤ frameVolume e (⋃ p ∈ t, f '' (S ∩ V p)) :=
        measure_mono fun x ⟨q, hq, hx⟩ => by
          obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 (ht (hS hq))
          exact mem_iUnion₂.2 ⟨p, hp, q, ⟨hq, hqp⟩, hx⟩
    _ ≤ ∑ p ∈ t, frameVolume e (f '' (S ∩ V p)) := measure_biUnion_finset_le _ _
    _ ≤ ∑ p ∈ t, C p * (c * μ S) := Finset.sum_le_sum fun p hp => by
        have h3 := hUC p (htK p hp) (T.symm '' (S ∩ V p))
          (image_subset_iff.2 fun q hq => hVU p (htK p hp) hq.2)
          ((hSc.inter_right (hVc p (htK p hp))).image T.symm.continuous)
        rw [← image_comp, hc] at h3
        simp only [Function.comp_assoc, ContinuousLinearEquiv.self_comp_symm,
          Function.comp_id] at h3
        exact h3.trans (by gcongr; exact inter_subset_left)
    _ = _ := by rw [← Finset.sum_mul, mul_assoc]

end Manifold
