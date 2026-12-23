/-
Small balls for a smooth family of frames of a three-manifold.
-/
import Canon.Lemmas.Manifold.FrameHodge.SupBound
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.ChartBall
import Canon.Lemmas.SeibergWitten.LargeField.FamilyBounds

/-!
# Small balls for families of frames

For parameters in a compact set the frames of a smooth family are comparable. So there are cut-offs
of small balls, and small balls with the expected volumes, with the same constants for all these
frames.

## Main results

* `SeibergWitten.LargeField.IsFrameFamily.exists_cutOff`: the cut-offs.
* `SeibergWitten.LargeField.IsFrameFamily.exists_ball`: the balls.
-/

open Manifold MeasureTheory Metric Set Topology
open FarTopology.InstantonClosed SeibergWitten.FlowAsymptotics
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {I : Set W}
  {e : W → Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} (hE : IsFrameFamily e)
  (he : ∀ w, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e w) univ) (hI : IsCompact I)

include hE he hI

omit [T2Space Y] in
/-- The frames of a smooth family are comparable with one frame, for parameters in a compact set. -/
private theorem exists_comparable : ∃ (e₀ : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y)
    (_ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e₀ univ) (K : ℝ), 0 < K ∧ ∀ w ∈ I,
      (∀ S, MeasurableSet S → frameVolume (e w) S ≤ ENNReal.ofReal K * frameVolume e₀ S ∧
        frameVolume e₀ S ≤ ENNReal.ofReal K * frameVolume (e w) S) ∧
      ∀ (f : Y → ℝ) (y : Y) (m : ℝ),
        ((∀ k, |frameDeriv e₀ k f y| ≤ m) → ∀ k, |frameDeriv (e w) k f y| ≤ K * m) ∧
          ((∀ k, |frameDeriv (e w) k f y| ≤ m) → ∀ k, |frameDeriv e₀ k f y| ≤ K * m) := by
  obtain ⟨e₀, he₀, h⟩ := hE
  obtain ⟨C, hC, h1⟩ := exists_bound_frameVolume_family he₀ he h hI
  have h2 : Continuous fun p : W × Y => frameMatrix he₀ (e p.1) p.2 :=
    continuous_pi fun i => continuous_pi fun j => (h i j).continuous
  have h3 : Continuous fun p : W × Y => frameMatrix (he p.1) e₀ p.2 := by
    have h3 (p : W × Y) : frameMatrix (he p.1) e₀ p.2 = (frameMatrix he₀ (e p.1) p.2).det⁻¹ •
        (frameMatrix he₀ (e p.1) p.2).adjugate := by
      rw [← Ring.inverse_eq_inv', ← Matrix.inv_def]
      exact (Matrix.inv_eq_right_inv (Manifold.frameMatrix_mul_frameMatrix he₀ (he p.1) p.2)).symm
    simp only [h3]
    exact (h2.matrix_det.inv₀ fun p =>
      (isUnit_det_frameMatrix he₀ (he p.1) p.2).ne_zero).smul h2.matrix_adjugate
  obtain ⟨A, hA⟩ := (hI.prod isCompact_univ).exists_bound_of_continuousOn
    (f := fun p : W × Y => fun i j => frameMatrix he₀ (e p.1) p.2 i j) h2.continuousOn
  obtain ⟨B, hB⟩ := (hI.prod isCompact_univ).exists_bound_of_continuousOn
    (f := fun p : W × Y => fun i j => frameMatrix (he p.1) e₀ p.2 i j) h3.continuousOn
  have hK : C ≤ C + 3 * (|A| + |B|) := le_add_of_nonneg_right (by positivity)
  have hbound {M : Fin 3 → Fin 3 → ℝ} {D m : ℝ} (hM : ‖M‖ ≤ D) {g : Fin 3 → ℝ}
      (hg : ∀ j, |g j| ≤ m) (i : Fin 3) : |∑ j, M i j • g j| ≤ 3 * D * m := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => D * m)
      fun j _ => ?_).trans_eq (by simp; ring))
    rw [smul_eq_mul, abs_mul]
    exact mul_le_mul ((norm_le_pi_norm (M i) j).trans ((norm_le_pi_norm M i).trans hM)) (hg j)
      (abs_nonneg _) ((norm_nonneg _).trans hM)
  refine ⟨e₀, he₀, C + 3 * (|A| + |B|), by positivity, fun w hw => ⟨fun S hS => ?_,
    fun f y m => ⟨fun hm k => ?_, fun hm k => ?_⟩⟩⟩
  · have h4 := (h1 w hw).1
    rw [frameVolume_eq_withDensity_frameRatio he₀ (he w), withDensity_apply _ hS]
    refine ⟨(lintegral_mono fun y => ENNReal.ofReal_le_ofReal ((h4 y).1.trans hK)).trans_eq
      (setLIntegral_const _ _), ?_⟩
    have h5 : Measurable fun y => ENNReal.ofReal (frameRatio he₀ (e w) y) :=
      (contMDiff_frameRatio he₀ (he w)).continuous.measurable.ennreal_ofReal
    rw [← lintegral_const_mul _ h5, ← setLIntegral_one]
    refine lintegral_mono fun y => ?_
    have h6 := frameRatio_pos he₀ (he w) y
    rw [← ENNReal.ofReal_mul (by positivity), ENNReal.one_le_ofReal, ← div_le_iff₀ h6, one_div]
    exact (h4 y).2.trans hK
  · have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm 0)
    rw [frameDeriv_eq_sum_frameMatrix_smul he₀ (e w)]
    refine (hbound (hA (w, y) ⟨hw, trivial⟩) hm k).trans (mul_le_mul_of_nonneg_right ?_ hm0)
    linarith [le_abs_self A, abs_nonneg B]
  · have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm 0)
    rw [frameDeriv_eq_sum_frameMatrix_smul (he w) e₀]
    refine (hbound (hB (w, y) ⟨hw, trivial⟩) hm k).trans (mul_le_mul_of_nonneg_right ?_ hm0)
    linarith [le_abs_self B, abs_nonneg A]

/-- **Cut-offs of small balls** for the frames of a smooth family. The largest derivative times the
volume is small. -/
theorem IsFrameFamily.exists_cutOff {y₀ : Y} {N : Set Y} (hN : N ∈ 𝓝 y₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g h : Y → ℝ) (D : ℝ), 0 < D ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h ∧ (∀ y, g y ∈ Icc (0 : ℝ) 1) ∧ (∀ y, h y ∈ Icc (0 : ℝ) 1) ∧
      tsupport h ⊆ N ∧ (∀ y ∈ tsupport g, h y = 1) ∧ (∀ᶠ y in 𝓝 y₀, g y = 1) ∧ ∀ w ∈ I,
        (∀ y k, |Manifold.frameDeriv (e w) k g y| ≤ D) ∧
          D * ∫ y, h y ∂frameVolume (e w) ≤ ε := by
  obtain ⟨e₀, he₀, K, hK, h1⟩ := exists_comparable hE he hI
  obtain ⟨o, F, rfl⟩ := FrameHodge.exists_orientedFrame he₀
  set φ := extChartAt (𝓡 3) y₀
  have h2 : φ.target ∩ φ.symm ⁻¹' N ∈ 𝓝 (φ y₀) :=
    Filter.inter_mem ((isOpen_extChartAt_target_of_boundaryless y₀).mem_nhds
      (mem_extChartAt_target y₀)) ((continuousAt_extChartAt_symm (I := 𝓡 3) y₀).preimage_mem_nhds
        (by rwa [extChartAt_to_inv]))
  obtain ⟨s, hs, hst⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h2
  have hst' := hst.trans inter_subset_left
  obtain ⟨C, hC, h3⟩ := exists_chartCutoff he₀ y₀ hst'
  obtain ⟨m, U, -, hU, h4⟩ := exists_chart_ball_bounds F y₀ (isCompact_closedBall (φ y₀) s) hst'
  obtain ⟨t, ht0, ht1, ht2⟩ : ∃ t > 0, 4 * t ≤ s ∧ K * (C + 1) * (K * U) * 64 * t ^ 2 ≤ ε := by
    have h5 : ∀ᶠ t : ℝ in 𝓝[>] 0, 4 * t ≤ s ∧ K * (C + 1) * (K * U) * 64 * t ^ 2 ≤ ε := by
      refine nhdsWithin_le_nhds (Filter.Eventually.and ?_ ?_)
      · exact ((continuous_const_mul (4 : ℝ)).continuousAt.eventually_lt_const
          (by simpa using hs)).mono fun t ht => ht.le
      · exact ((continuous_const.mul (continuous_pow 2)).continuousAt.eventually_lt_const
          (by simpa using hε)).mono fun t ht => ht.le
    obtain ⟨t, h6, h7⟩ := (h5.and self_mem_nhdsWithin).exists
    exact ⟨t, h7, h6⟩
  obtain ⟨g, hg, hg1, hg2, hg3, hg4⟩ := h3 (φ y₀) t ht0
    (Metric.ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
  obtain ⟨h, hh, hh1, hh2, hh3, -⟩ := h3 (φ y₀) (2 * t) (by positivity)
    (Metric.ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
  refine ⟨g, h, K * ((C + 1) / t), by positivity, hg, hh, hg1, hh1, ?_, fun y hy => ?_, ?_,
    fun w hw => ⟨fun y k => ((h1 w hw).2 g y ((C + 1) / t)).1 (fun k => (hg4 k y).trans ?_) k, ?_⟩⟩
  · intro y hy
    obtain ⟨h5, h6⟩ := hh3 hy
    have h7 := (hst (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall h6))).2
    rwa [mem_preimage, φ.left_inv h5] at h7
  · obtain ⟨h5, h6⟩ := hg3 hy
    rw [← hh2 _ (ball_subset_closedBall h6), φ.left_inv h5]
  · filter_upwards [(isOpen_chartPatch (I := 𝓡 3) y₀ (φ y₀) t).mem_nhds
      ⟨mem_extChartAt_source y₀, mem_ball_self ht0⟩] with y hy
    rw [← hg2 _ (ball_subset_closedBall hy.2), φ.left_inv hy.1]
  · gcongr
    linarith
  · have h5 : MeasurableSet (chartPatch (𝓡 3) y₀ (φ y₀) (2 * (2 * t))) :=
      (isOpen_chartPatch (I := 𝓡 3) y₀ _ _).measurableSet
    have h6 : frameVolume (e w) (chartPatch (𝓡 3) y₀ (φ y₀) (2 * (2 * t))) ≤
        ENNReal.ofReal (K * (U * (4 * t) ^ 3)) := by
      refine ((h1 w hw).1 _ h5).1.trans ?_
      rw [ENNReal.ofReal_mul hK.le]
      refine mul_le_mul' le_rfl ((h4 (φ y₀) (4 * t) (by positivity) _ h5).2 fun y hy => ?_)
      have h7 : extChartAt (𝓡 3) y₀ y ∈ closedBall (φ y₀) (4 * t) :=
        closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hy.2)
      exact ⟨hy.1, closedBall_subset_closedBall ht1 h7, h7⟩
    have := isFiniteMeasure_frameVolume (he w)
    have h7 : ∫ y, h y ∂frameVolume (e w) ≤ K * (U * (4 * t) ^ 3) := by
      refine (integral_mono_of_nonneg (ae_of_all _ fun y => (hh1 y).1)
        (g := (chartPatch (𝓡 3) y₀ (φ y₀) (2 * (2 * t))).indicator 1)
          ((integrable_const 1).indicator h5) (ae_of_all _ fun y => ?_)).trans ?_
      · by_cases hy : y ∈ chartPatch (𝓡 3) y₀ (φ y₀) (2 * (2 * t))
        · rw [indicator_of_mem hy]
          exact (hh1 y).2
        · rw [indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport fun h => hy (hh3 h)]
      · rw [integral_indicator_one h5]
        exact ENNReal.toReal_le_of_le_ofReal (by positivity) h6
    refine (mul_le_mul_of_nonneg_left h7 (by positivity)).trans ((Eq.le ?_).trans ht2)
    field_simp
    ring

omit [T2Space Y] in
/-- **Small balls** for the frames of a smooth family: their volumes are at least multiples of the
cubes of the radii, and functions with bounded derivatives are nearly constant there. -/
theorem IsFrameFamily.exists_ball (y₀ : Y) : ∃ C > 0, ∀ V ∈ 𝓝 y₀, ∃ t₀ > 0, ∀ᶠ y in 𝓝 y₀,
    ∀ t, 0 < t → t ≤ t₀ → ∃ B ⊆ V, MeasurableSet B ∧ ∀ w ∈ I,
      t ^ 3 ≤ C * (frameVolume (e w)).real B ∧ ∀ (f : Y → ℝ) (m : ℝ),
        ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → (∀ z k, |Manifold.frameDeriv (e w) k f z| ≤ m) →
          ∀ z ∈ B, |f z - f y| ≤ C * m * t := by
  obtain ⟨e₀, he₀, K, hK, h1⟩ := exists_comparable hE he hI
  obtain ⟨o, F, rfl⟩ := FrameHodge.exists_orientedFrame he₀
  set φ := extChartAt (𝓡 3) y₀
  obtain ⟨s, hs, hst⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((isOpen_extChartAt_target_of_boundaryless (I := 𝓡 3) y₀).mem_nhds (mem_extChartAt_target y₀))
  obtain ⟨C, hC, h3⟩ := exists_norm_comp_symm_sub_le (V := ℝ) he₀ y₀ hst
  obtain ⟨m, U, hm, -, h4⟩ := exists_chart_ball_bounds F y₀ (isCompact_closedBall (φ y₀) s) hst
  refine ⟨8 * K / m + C * K, by positivity, fun V hV => ?_⟩
  obtain ⟨s', hs', hsV⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (Filter.inter_mem (closedBall_mem_nhds (φ y₀) hs)
      ((continuousAt_extChartAt_symm (I := 𝓡 3) y₀).preimage_mem_nhds
        (by rwa [extChartAt_to_inv])))
  refine ⟨s' / 2, half_pos hs', ?_⟩
  filter_upwards [(isOpen_chartPatch (I := 𝓡 3) y₀ (φ y₀) (s' / 2)).mem_nhds
    ⟨mem_extChartAt_source y₀, mem_ball_self (half_pos hs')⟩] with y hy t ht hts
  have h5 : ball (φ y) t ⊆ closedBall (φ y₀) s ∩ φ.symm ⁻¹' V :=
    ((ball_subset_ball' (by linarith [mem_ball.1 hy.2])).trans ball_subset_closedBall).trans hsV
  have h6 : MeasurableSet (chartPatch (𝓡 3) y₀ (φ y) t) :=
    (isOpen_chartPatch (I := 𝓡 3) y₀ _ _).measurableSet
  refine ⟨chartPatch (𝓡 3) y₀ (φ y) t, fun z hz => ?_, h6,
    fun w hw => ⟨?_, fun f b hf hb z hz => ?_⟩⟩
  · have h7 := (h5 hz.2).2
    rwa [mem_preimage, φ.left_inv hz.1] at h7
  · have h8 := (h4 (φ y) (t / 2) (by positivity) _ h6).1 fun x hx => by
      have h8 : x ∈ ball (φ y) t := closedBall_subset_ball (half_lt_self ht) hx
      have h9 := hst (h5 h8).1
      refine ⟨(h5 h8).1, φ.map_target h9, ?_⟩
      rw [mem_preimage, φ.right_inv h9]
      exact h8
    have := isFiniteMeasure_frameVolume (he w)
    have h9 := (ENNReal.ofReal_le_iff_le_toReal (by finiteness)).1 (h8.trans ((h1 w hw).1 _ h6).2)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK.le] at h9
    have h10 : t ^ 3 ≤ 8 * K / m * (frameVolume (e w)).real (chartPatch (𝓡 3) y₀ (φ y) t) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hm]
      change m * (t / 2) ^ 3 ≤ K * (frameVolume (e w)).real _ at h9
      linarith
    exact h10.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      measureReal_nonneg)
  · have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb z 0)
    have h8 := h3 f hf (φ y) t (K * b) (h5.trans inter_subset_left)
      (fun z _ => ((h1 w hw).2 f z b).2 (hb z)) (φ z) hz.2 (φ y) (mem_ball_self ht)
    have h9 : ‖φ z - φ y‖ ≤ t := (mem_ball_iff_norm.1 hz.2).le
    rw [φ.left_inv hz.1, φ.left_inv hy.1, Real.norm_eq_abs, ← mul_assoc] at h8
    refine h8.trans (mul_le_mul (mul_le_mul_of_nonneg_right ?_ hb0) h9 (norm_nonneg _)
      (by positivity))
    exact le_add_of_nonneg_left (by positivity)

end SeibergWitten.LargeField
