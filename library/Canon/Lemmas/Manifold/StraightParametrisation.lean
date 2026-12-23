/-
Parametrisations which carry a fixed basis to a frame, and the Sobolev inequality in them.
-/
import Canon.Lemmas.Manifold.FrameChange
import Canon.Lemmas.Manifold.FrameVolumeImage
import Canon.Lemmas.Manifold.FrameVolumeFinite
import Canon.Lemmas.Manifold.Divergence.Frame
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Straight parametrisations

A parametrisation of an open set of a framed three-manifold by an open set of the model space is
straight if its differential carries a fixed basis of unit volume to a turn of the frame, which may
vary from point to point: an image by a matrix of determinant `± 1` with entries in `[-1, 1]`.  It
preserves the volume and bounds its derivatives by those along the frame, so smooth functions with
compact support in its image satisfy the inequality of Gagliardo, Nirenberg and Sobolev with one
constant, whatever the frame and however long the image is.

## Main definitions

* `Manifold.coordBasis`: the basis.
* `Manifold.IsStraightParametrisation`: straight parametrisations.

## Main results

* `Manifold.IsStraightParametrisation.map_restrict`: the volume.
* `Manifold.exists_eLpNorm_six_le_straight`: the inequality.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open MeasureTheory Module Set Filter

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The basis of the model space of a three-manifold in which the reference measure is one. -/
def coordBasis (hE : finrank ℝ E = 3) : Basis (Fin 3) ℝ E :=
  (finBasis ℝ E).reindex (finCongr hE)

/-- Its parallelepiped has volume one. -/
theorem addHaar_parallelepiped_coordBasis (hE : finrank ℝ E = 3) :
    (finBasis ℝ E).addHaar (parallelepiped (coordBasis hE)) = 1 := by
  rw [coordBasis, Basis.coe_reindex, parallelepiped_comp_equiv]
  exact Basis.addHaar_self _

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]

/-- A parametrisation which carries the basis to a turn of the frame, with image in the domain of
one chart. -/
structure IsStraightParametrisation (b : Basis (Fin 3) ℝ E)
    (e : Fin 3 → (x : M) → TangentSpace I x) (f : OpenPartialHomeomorph E M) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, E) I ∞ f f.source
  exists_turn : ∀ z ∈ f.source, ∃ R : Matrix (Fin 3) (Fin 3) ℝ, |R.det| = 1 ∧
    (∀ i k, |R i k| ≤ 1) ∧ ∀ i, mfderiv 𝓘(ℝ, E) I f z (b i) = ∑ k, R i k • e k (f z)
  exists_chart : ∃ x₀, f.target ⊆ (chartAt H x₀).source

variable {e : Fin 3 → (x : M) → TangentSpace I x}

namespace IsStraightParametrisation

variable {hE : finrank ℝ E = 3} {f : OpenPartialHomeomorph E M}

omit [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] in
/-- It is differentiable on its domain. -/
theorem mdifferentiableAt {b : Basis (Fin 3) ℝ E} (h : IsStraightParametrisation b e f) {z : E}
    (hz : z ∈ f.source) : MDifferentiableAt 𝓘(ℝ, E) I f z :=
  (h.contMDiffOn.contMDiffAt (f.open_source.mem_nhds hz)).mdifferentiableAt (by simp)

omit [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] in
/-- Some vectors which span a parallelepiped of the volume of that of the basis go to the frame. -/
theorem exists_preimage_frame {b : Basis (Fin 3) ℝ E} (h : IsStraightParametrisation b e f) {z : E}
    (hz : z ∈ f.source) :
    ∃ Q : Matrix (Fin 3) (Fin 3) ℝ, |Q.det| = 1 ∧
      ∀ i, mfderiv 𝓘(ℝ, E) I f z (∑ k, Q i k • b k) = e i (f z) := by
  obtain ⟨R, hR, -, hd⟩ := h.exists_turn z hz
  have hu : IsUnit R.det := isUnit_iff_ne_zero.2 fun h0 => by simp [h0] at hR
  refine ⟨R⁻¹, by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', abs_inv, hR, inv_one],
    fun i => ?_⟩
  refine ((map_sum (mfderiv 𝓘(ℝ, E) I f z : E →L[ℝ] TangentSpace I (f z)) _ _).trans
    (Finset.sum_congr rfl fun k _ => (map_smul _ _ _).trans
      (congrArg (R⁻¹ i k • ·) (hd k)))).trans ?_
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.nonsing_inv_mul R hu, Matrix.one_apply]
  simp

omit [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E] in
/-- Its differential is injective. -/
theorem injective_mfderiv {b : Basis (Fin 3) ℝ E} (h : IsStraightParametrisation b e f)
    (he : IsLocalFrameOn I E ∞ e univ) {z : E} (hz : z ∈ f.source) :
    Function.Injective (mfderiv 𝓘(ℝ, E) I f z) := by
  obtain ⟨Q, -, hQ⟩ := h.exists_preimage_frame hz
  set L : E →ₗ[ℝ] TangentSpace I (f z) :=
    (mfderiv 𝓘(ℝ, E) I f z : E →L[ℝ] TangentSpace I (f z)).toLinearMap
  have hs : Function.Surjective L := by
    refine LinearMap.range_eq_top.1 (top_le_iff.1 ((he.generating (mem_univ (f z))).trans
      (Submodule.span_le.2 ?_)))
    rintro _ ⟨i, rfl⟩
    exact ⟨_, hQ i⟩
  have : FiniteDimensional ℝ (TangentSpace I (f z)) := inferInstanceAs (FiniteDimensional ℝ E)
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L) rfl).2 hs

/-- **It preserves the volume.** -/
theorem map_restrict (h : IsStraightParametrisation (coordBasis hE) e f)
    (he : IsLocalFrameOn I E ∞ e univ) :
    ((finBasis ℝ E).addHaar.restrict f.source).map f = (frameVolume e).restrict f.target := by
  obtain ⟨x₀, hx₀⟩ := h.exists_chart
  have hm : AEMeasurable f ((finBasis ℝ E).addHaar.restrict f.source) :=
    h.contMDiffOn.continuousOn.aemeasurable f.open_source.measurableSet
  ext t ht
  have hs : MeasurableSet (f.source ∩ f ⁻¹' t) := by
    have h1 := h.contMDiffOn.continuousOn.domRestrict.measurable ht
    convert f.open_source.measurableSet.subtype_image h1 using 1
    ext y
    constructor
    · rintro ⟨hy, hys⟩
      exact ⟨⟨y, hy⟩, hys, rfl⟩
    · rintro ⟨⟨z, hz⟩, hzs, rfl⟩
      exact ⟨hz, hzs⟩
  have himg : f '' (f.source ∩ f ⁻¹' t) = f.target ∩ t := by
    ext y
    constructor
    · rintro ⟨z, ⟨hz, hzt⟩, rfl⟩
      exact ⟨f.map_source hz, hzt⟩
    · rintro ⟨hy, hyt⟩
      exact ⟨f.symm y, ⟨f.map_target hy, by rwa [mem_preimage, f.right_inv hy]⟩, f.right_inv hy⟩
  rw [Measure.map_apply_of_aemeasurable hm ht, Measure.restrict_apply' f.open_source.measurableSet,
    Measure.restrict_apply ht, inter_comm t, ← himg, inter_comm,
    frameVolume_image_eq_lintegral e x₀ hs
      (by rw [himg]; exact f.open_target.measurableSet.inter ht) (f.injOn.mono inter_subset_left)
      (by rw [himg]; exact inter_subset_left.trans hx₀) (fun z hz => h.mdifferentiableAt hz.1)]
  rw [setLIntegral_congr_fun hs (g := fun _ => 1) fun z hz => ?_]
  · rw [setLIntegral_one]
  · obtain ⟨Q, hQ, hQe⟩ := h.exists_preimage_frame hz.1
    rw [abs_det_mul_chartDensity_eq e (hx₀ (f.map_source hz.1)) (h.mdifferentiableAt hz.1)
      (h.injective_mfderiv he hz.1) (fun i => ∑ k, Q i k • coordBasis hE k)
      (fun i => (hQe i).symm),
      addHaar_parallelepiped_eq_mul (finBasis ℝ E).addHaar (coordBasis hE),
      Basis.det_sum_smul, hQ, ENNReal.ofReal_one, one_mul, addHaar_parallelepiped_coordBasis,
      inv_one]

/-- Norms are read in a straight parametrisation. -/
theorem eLpNorm_comp (h : IsStraightParametrisation (coordBasis hE) e f)
    (he : IsLocalFrameOn I E ∞ e univ) {W : Type*} [NormedAddCommGroup W] {g : M → W}
    (hg : AEStronglyMeasurable g (frameVolume e)) (hs : ∀ y ∉ f.target, g y = 0) (p : ℝ≥0∞) :
    eLpNorm (f.source.indicator (g ∘ f)) p (finBasis ℝ E).addHaar =
      eLpNorm g p (frameVolume e) := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict f.open_source.measurableSet,
    ← eLpNorm_map_measure (by rw [h.map_restrict he]; exact hg.restrict)
      (h.contMDiffOn.continuousOn.aemeasurable f.open_source.measurableSet), h.map_restrict he,
    eLpNorm_restrict_eq_of_support_subset fun y hy => by_contra fun hy' => hy (hs y hy')]

end IsStraightParametrisation

/-- **The inequality of Gagliardo, Nirenberg and Sobolev in straight parametrisations**, with one
constant for all frames. -/
theorem exists_eLpNorm_six_le_straight [BoundarylessManifold I M] [T2Space M] (hE : finrank ℝ E = 3)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    ∃ K : ℝ≥0, ∀ (e : Fin 3 → (x : M) → TangentSpace I x) (f : OpenPartialHomeomorph E M),
      IsLocalFrameOn I E ∞ e univ → IsStraightParametrisation (coordBasis hE) e f →
      ∀ g : M → V, ContMDiff I 𝓘(ℝ, V) ∞ g → HasCompactSupport g → tsupport g ⊆ f.target →
        eLpNorm g 6 (frameVolume e) ≤ K * ∑ i, eLpNorm (frameDeriv e i g) 2 (frameVolume e) := by
  set b := coordBasis hE
  set μ := (finBasis ℝ E).addHaar
  obtain ⟨C, hC, hop⟩ := b.exists_opNorm_le (F := V)
  refine ⟨SNormLESNormFDerivOfEqConst V μ (2 : ℝ≥0) * C.toNNReal * 3,
    fun e f he hf g hg hgc hgs => ?_⟩
  set G : E → V := f.source.indicator (g ∘ f)
  have h0 : ∀ y ∉ f.target, g y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h => hy (hgs h)
  have hK : IsCompact (f.symm '' tsupport g) :=
    hgc.image_of_continuousOn (f.continuousOn_symm.mono hgs)
  have hG0 : ∀ z ∉ f.symm '' tsupport g, G z = 0 := fun z hz => by
    by_cases hz' : z ∈ f.source
    · rw [show G z = g (f z) from indicator_of_mem hz' _]
      exact image_eq_zero_of_notMem_tsupport fun h => hz ⟨f z, h, f.left_inv hz'⟩
    · exact indicator_of_notMem hz' _
  have hev : ∀ z ∉ f.source, G =ᶠ[𝓝 z] fun _ => (0 : V) := fun z hz => by
    have hz' : z ∉ f.symm '' tsupport g := by
      rintro ⟨y, hy, rfl⟩
      exact hz (f.map_target (hgs hy))
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hz'] with w hw using hG0 w hw
  have hevin : ∀ z ∈ f.source, G =ᶠ[𝓝 z] g ∘ f := fun z hz => by
    filter_upwards [f.open_source.mem_nhds hz] with w hw using indicator_of_mem hw _
  have hGs : ContDiff ℝ 1 G := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ f.source
    · exact (((contMDiffAt_iff_contDiffAt.1 ((hg (f z)).comp z
        (hf.contMDiffOn.contMDiffAt (f.open_source.mem_nhds hz)))).of_le (by simp))).congr_of_eventuallyEq
        (hevin z hz)
    · exact contDiffAt_const.congr_of_eventuallyEq (hev z hz)
  have hd : ∀ z i, ‖fderiv ℝ G z (b i)‖ ≤
      ∑ k, ‖f.source.indicator (frameDeriv e k g ∘ f) z‖ := fun z i => by
    by_cases hz : z ∈ f.source
    · obtain ⟨R, -, hR, hRd⟩ := hf.exists_turn z hz
      rw [(hevin z hz).fderiv_eq, ← mfderiv_eq_fderiv,
        mfderiv_comp z ((hg (f z)).mdifferentiableAt (by simp)) (hf.mdifferentiableAt hz)]
      refine le_trans (le_of_eq (congrArg norm ((congrArg (mfderiv I 𝓘(ℝ, V) g (f z)) (hRd i)).trans
        ((map_sum (mfderiv I 𝓘(ℝ, V) g (f z)) _ _).trans
          (Finset.sum_congr rfl fun k _ => map_smul _ _ _))))) ?_
      refine (norm_sum_le (E := V) _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [indicator_of_mem hz]
      refine (norm_smul_le (α := ℝ) (β := V) _ _).trans ?_
      exact mul_le_of_le_one_left (norm_nonneg _) (hR i k)
    · rw [(hev z hz).fderiv_eq]
      simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, norm_zero]
      exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hfd0 : ∀ i, ∀ y ∉ f.target, frameDeriv e i g y = 0 := fun i y hy =>
    frameDeriv_eq_zero_of_notMem_tsupport e i fun h => hy (hgs h)
  have hm : ∀ i, AEStronglyMeasurable (frameDeriv e i g) (frameVolume e) := fun i => by
    exact (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hg
      (by simp)).aestronglyMeasurable
  have hdm : ∀ j, AEStronglyMeasurable (fun z => fderiv ℝ G z (b j)) μ := fun j =>
    ((hGs.continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable
  calc eLpNorm g 6 (frameVolume e) = eLpNorm G 6 μ :=
        (hf.eLpNorm_comp he hg.continuous.aestronglyMeasurable h0 6).symm
    _ ≤ SNormLESNormFDerivOfEqConst V μ (2 : ℝ≥0) * eLpNorm (fderiv ℝ G) 2 μ :=
        eLpNorm_le_eLpNorm_fderiv_of_eq μ (p := 2) (p' := 6) hGs
          (HasCompactSupport.intro hK hG0) one_le_two (by omega) (by rw [hE]; norm_num)
    _ ≤ SNormLESNormFDerivOfEqConst V μ (2 : ℝ≥0) * ((C.toNNReal : ℝ≥0∞) *
          ∑ i, eLpNorm (fun z => fderiv ℝ G z (b i)) 2 μ) := by
        refine mul_le_mul' le_rfl ?_
        calc eLpNorm (fderiv ℝ G) 2 μ
            ≤ ENNReal.ofReal C * eLpNorm (fun z => ∑ j, ‖fderiv ℝ G z (b j)‖) 2 μ := by
              refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ fun z => ?_) 2
              rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
              exact hop (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun i =>
                Finset.single_le_sum (f := fun j => ‖fderiv ℝ G z (b j)‖)
                  (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
          _ ≤ _ := by
              refine mul_le_mul' le_rfl ?_
              refine le_trans (le_of_eq (congrArg (fun h => eLpNorm h 2 μ) ?_))
                ((eLpNorm_sum_le (fun j _ => (hdm j).norm) one_le_two).trans
                  (le_of_eq (Finset.sum_congr rfl fun j _ => eLpNorm_norm _)))
              funext z
              rw [Finset.sum_apply]
    _ ≤ _ := by
        rw [ENNReal.coe_mul, ENNReal.coe_mul, mul_assoc, mul_assoc]
        refine mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)
        have hm' : ∀ k, AEStronglyMeasurable
            (fun z => ‖f.source.indicator (frameDeriv e k g ∘ f) z‖) μ := fun k => by
          refine ((aestronglyMeasurable_indicator_iff f.open_source.measurableSet).2 ?_).norm
          exact ((continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k).continuous
            hg (by simp)).comp_continuousOn hf.contMDiffOn.continuousOn).aestronglyMeasurable
              f.open_source.measurableSet
        have hle : ∀ i, eLpNorm (fun z => fderiv ℝ G z (b i)) 2 μ ≤
            ∑ k, eLpNorm (frameDeriv e k g) 2 (frameVolume e) := fun i => by
          refine (eLpNorm_mono_real fun z => hd z i).trans (le_trans (le_of_eq (congrArg
            (fun h => eLpNorm h 2 μ) ?_)) ((eLpNorm_sum_le (fun k _ => hm' k) one_le_two).trans
              (le_of_eq (Finset.sum_congr rfl fun k _ => (eLpNorm_norm _).trans
                (hf.eLpNorm_comp he (hm k) (hfd0 k) 2)))))
          funext z
          rw [Finset.sum_apply]
        refine (Finset.sum_le_sum fun i _ => hle i).trans (le_of_eq ?_)
        simp [Finset.sum_const]

end Manifold
