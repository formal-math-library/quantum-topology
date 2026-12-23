/-
Lower bounds for the volume of the image of a set.
-/
import Canon.Lemmas.Manifold.Divergence.ChartDensity
import Canon.Lemmas.Manifold.FrameVolumeImage
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The volume of images from below

In coordinates near a point of a manifold the volume of a frame is at least a multiple of Lebesgue
measure.

## Main results

* `Manifold.exists_nhds_le_frameVolume_image`: this bound.
-/

open Module MeasureTheory Set
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}

/-- **The volume in coordinates** is near a point at least a multiple of Lebesgue measure. -/
theorem exists_nhds_le_frameVolume_image (he : IsLocalFrameOn I E ∞ e univ) {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasurableSpace P] [BorelSpace P] (μ : Measure P)
    [μ.IsAddHaarMeasure] (T : E ≃L[ℝ] P) {j : OpenPartialHomeomorph M P}
    (hj : ContMDiffOn I 𝓘(ℝ, P) ∞ j j.source) (hj' : ContMDiffOn 𝓘(ℝ, P) I ∞ j.symm j.target)
    {p : M} (hp : p ∈ j.source) : ∃ U ∈ 𝓝 (j p), ∃ C : ℝ≥0, ∀ S ⊆ U, IsCompact S →
      μ S ≤ C * frameVolume e (j.symm '' S) := by
  set φ := extChartAt I p
  set ν := (finBasis ℝ E).addHaar
  let f : E → M := j.symm ∘ T
  set t₀ := T.symm (j p)
  have hf0 : f t₀ = p := by simp [f, t₀, hp]
  have hf : ContMDiffAt 𝓘(ℝ, E) I ∞ f t₀ :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, P)) _ (by
      simpa [t₀] using hj'.contMDiffAt (j.open_target.mem_nhds (j.map_source hp)))
      T.contDiff.contMDiff.contMDiffAt
  let g : E → E := φ ∘ f
  have hg : ContDiffAt ℝ ∞ g t₀ := contMDiffAt_iff_contDiffAt.1
    (ContMDiffAt.comp t₀ (by rw [hf0]; exact contMDiffAt_extChartAt) hf)
  have hs : ∀ᶠ t in 𝓝 t₀, f t ∈ φ.source ∧ T t ∈ j.target :=
    (hf.continuousAt.eventually (by rw [hf0]; exact extChartAt_source_mem_nhds p)).and
      (T.continuous.continuousAt.eventually (j.open_target.mem_nhds (by simp [t₀, hp])))
  have hg0 : g t₀ = φ p := congrArg φ hf0
  have hT : φ.target ∈ 𝓝 (φ p) :=
    (isOpen_extChartAt_target_of_boundaryless p).mem_nhds (mem_extChartAt_target p)
  -- the derivative is invertible
  have hdet : (fderiv ℝ g t₀).det ≠ 0 := by
    let h : E → E := T.symm ∘ j ∘ φ.symm
    have hh : DifferentiableAt ℝ h (g t₀) := by
      refine T.symm.differentiableAt.comp _ (ContDiffAt.differentiableAt (n := ∞) ?_ (by simp))
      refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (I' := I) _ ?_ ?_)
      · rw [hg0, extChartAt_to_inv]
        exact hj.contMDiffAt (j.open_source.mem_nhds hp)
      · rw [hg0]
        exact (contMDiffOn_extChartAt_symm p).contMDiffAt hT
    have h1 : h ∘ g =ᶠ[𝓝 t₀] id := by
      filter_upwards [hs] with t ht
      show T.symm (j (φ.symm (φ (f t)))) = t
      rw [φ.left_inv ht.1]
      show T.symm (j (j.symm (T t))) = t
      rw [j.right_inv ht.2, T.symm_apply_apply]
    have h2 := hh.hasFDerivAt.comp t₀ (hg.differentiableAt (by simp)).hasFDerivAt
    have h3 := congrArg ContinuousLinearMap.toLinearMap
      (h2.unique ((hasFDerivAt_id t₀).congr_of_eventuallyEq h1))
    have h4 := congrArg LinearMap.det h3
    rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp] at h4
    intro h5
    rw [ContinuousLinearMap.det] at h5
    simp [h5] at h4
  set a := |(fderiv ℝ g t₀).det| / 2
  set d := (chartDensity e p (φ p)).toReal / 2
  have ha : 0 < a := half_pos (abs_pos.2 hdet)
  have hd : 0 < d := half_pos (toReal_chartDensity_pos he p (mem_extChartAt_target p))
  have h1 : ∀ᶠ t in 𝓝 t₀, ContDiffAt ℝ 1 g t ∧ a < |(fderiv ℝ g t).det| :=
    ((hg.of_le (by simp)).eventually (by simp)).and
      ((ContinuousLinearMap.continuous_det.continuousAt.comp
        (hg.fderiv_right (m := ∞) le_rfl).continuousAt).abs.eventually_const_lt
          (half_lt_self (abs_pos.2 hdet)))
  have h2 : ∀ᶠ t in 𝓝 t₀, d < (chartDensity e p (g t)).toReal := by
    have h3 := (contDiffOn_toReal_chartDensity he p).continuousOn.continuousAt hT
    rw [← hg0] at h3
    refine (h3.comp (f := g) hg.continuousAt).eventually_const_lt ?_
    rw [Function.comp_apply, hg0]
    exact half_lt_self (toReal_chartDensity_pos he p (mem_extChartAt_target p))
  have := T.toLinearEquiv.finiteDimensional
  have := T.isAddHaarMeasure_map ν
  set c := (ν.map T).addHaarScalarFactor μ
  have hc0 : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have hc (A : Set P) : ν (T ⁻¹' A) = c * μ A :=
    (T.toHomeomorph.measurableEmbedding.map_apply _ _).symm.trans
      (congrArg (fun m : Measure P => m A) (Measure.isAddLeftInvariant_eq_smul (ν.map T) μ))
  refine ⟨T.symm ⁻¹' {t | (f t ∈ φ.source ∧ T t ∈ j.target) ∧
    (ContDiffAt ℝ 1 g t ∧ a < |(fderiv ℝ g t).det|) ∧ d < (chartDensity e p (g t)).toReal},
    T.symm.continuous.continuousAt (hs.and (h1.and h2)), (c * (a * d).toNNReal)⁻¹,
    fun S hS hSc => ?_⟩
  have hSU (t : E) (ht : t ∈ T ⁻¹' S) := hS ht
  simp only [mem_preimage, mem_ofPred_eq, T.symm_apply_apply] at hSU
  have hSf : f '' (T ⁻¹' S) = j.symm '' S := by
    rw [image_comp, image_preimage_eq _ T.surjective]
  have hSm : MeasurableSet (T ⁻¹' S) := T.continuous.measurable hSc.measurableSet
  have hSj : IsCompact (j.symm '' S) := hSc.image_of_continuousOn
    (j.symm.continuousOn.mono fun q hq => by simpa using (hS hq).1.2)
  have h3 := frameVolume_image_eq_lintegral (f := f) e p hSm (hSf ▸ hSj.measurableSet)
    (fun t ht t' ht' htt => T.injective (j.symm.injOn (hSU t ht).1.2 (hSU t' ht').1.2 htt))
    (by
      rintro _ ⟨t, ht, rfl⟩
      rw [← extChartAt_source (I := I)]
      exact (hSU t ht).1.1)
    fun t ht => ?_
  · have h4 : ENNReal.ofReal (a * d) * ν (T ⁻¹' S) ≤ frameVolume e (j.symm '' S) := by
      rw [← hSf, h3, ← setLIntegral_const]
      refine setLIntegral_mono' hSm fun t ht => ?_
      rw [ENNReal.ofReal_mul ha.le]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hSU t ht).2.1.2.le)
        ((ENNReal.ofReal_le_ofReal (hSU t ht).2.2.le).trans ENNReal.ofReal_toReal_le)
    have h5 : c * (a * d).toNNReal ≠ 0 := by positivity
    rw [ENNReal.coe_inv h5, mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le
      (.inl (by simpa using h5)) (.inl ENNReal.coe_ne_top), ENNReal.coe_mul]
    rw [hc] at h4
    refine le_of_eq_of_le ?_ h4
    rw [ENNReal.ofReal]
    ring
  · exact ((hj'.contMDiffAt (j.open_target.mem_nhds (hSU t ht).1.2)).comp (I' := 𝓘(ℝ, P)) t
      T.contDiff.contMDiff.contMDiffAt).mdifferentiableAt (by simp)

end Manifold
