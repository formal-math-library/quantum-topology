/-
Cut-off functions of small balls in coordinates of the product of a line and a three-manifold.
-/
import Canon.Lemmas.Manifold.FrameVolumeImageBound
import Canon.Lemmas.SeibergWitten.MovingPath.ChartIntegral

/-!
# Small balls in coordinates of the product

In coordinates of the product of a line and a three-manifold, the ball of radius `s` lies over a set
of the manifold whose volume is at most a multiple of `s ^ 3`. There is a cut-off function for it.

## Main results

* `SeibergWitten.MovingPath.exists_cutOff_ball`: the cut-off functions.
* `SeibergWitten.MovingPath.exists_setIntegral_snd_le`: integrals over the balls of functions on the
  manifold.
-/

open Filter Manifold MeasureTheory Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- **Cut-off functions of small balls** in coordinates of the product. -/
theorem exists_cutOff_ball [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {Φ : ℂ × ℂ → ℝ × Y}
    (hΦ : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ 0) {N : Set Y}
    (hN : N ∈ 𝓝 (Φ 0).2) : ∃ C, 0 < C ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ g : Y → ℝ,
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧ (∀ y, 0 ≤ g y) ∧ tsupport g ⊆ N ∧
        ∫ y, g y ∂frameVolume e ≤ C * s ^ 3 ∧
          ∀ p ∈ ball 0 s, |(Φ p).1 - (Φ 0).1| ≤ C * s ∧ g (Φ p).2 = 1 := by
  set φ := extChartAt (𝓡 3) (Φ 0).2
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ (fun p => (Φ p).1) 0 := contMDiffAt_fst.comp 0 hΦ
  have h2 : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡 3) ∞ (fun p => (Φ p).2) 0 := contMDiffAt_snd.comp 0 hΦ
  have h3 : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (fun p => φ (Φ p).2) 0 :=
    (contMDiffAt_extChartAt (I := 𝓡 3) (n := ∞) (x := (Φ 0).2)).comp 0 h2
  obtain ⟨L₁, hL₁⟩ := ((contMDiffAt_iff_contDiffAt.1 h1).differentiableAt
    (by simp)).isBigO_sub.bound
  obtain ⟨L₂, hL₂⟩ := ((contMDiffAt_iff_contDiffAt.1 h3).differentiableAt
    (by simp)).isBigO_sub.bound
  let L : ℝ := max 1 (max L₁ L₂)
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  have h4 : φ.target ∩ φ.symm ⁻¹' N ∈ 𝓝 (φ (Φ 0).2) :=
    inter_mem ((isOpen_extChartAt_target_of_boundaryless (Φ 0).2).mem_nhds
      (mem_extChartAt_target (Φ 0).2))
      ((continuousAt_extChartAt_symm (I := 𝓡 3) (Φ 0).2).preimage_mem_nhds
        (by rwa [extChartAt_to_inv]))
  obtain ⟨R, hR, hRN⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h4
  obtain ⟨C₁, hC₁, hvol⟩ := exists_frameVolume_image_le he volume (.refl ℝ _) (f := φ.symm)
    (isCompact_closedBall (φ (Φ 0).2) R) fun q hq =>
      (contMDiffOn_extChartAt_symm (I := 𝓡 3) (n := ∞) (Φ 0).2).contMDiffAt
        ((isOpen_extChartAt_target_of_boundaryless (Φ 0).2).mem_nhds (hRN hq).1)
  let V : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal
  have h5 : {p : ℂ × ℂ | ‖(Φ p).1 - (Φ 0).1‖ ≤ L₁ * ‖p - 0‖ ∧
      ‖φ (Φ p).2 - φ (Φ 0).2‖ ≤ L₂ * ‖p - 0‖ ∧ (Φ p).2 ∈ φ.source} ∈ 𝓝 0 :=
    hL₁.and (hL₂.and (h2.continuousAt.eventually (extChartAt_source_mem_nhds (I := 𝓡 3) (Φ 0).2)))
  obtain ⟨S, hS, hSN⟩ := Metric.mem_nhds_iff.1 h5
  have h6 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 (min S (R / (2 * L))) :=
    Ioo_mem_nhdsGT (lt_min hS (by positivity))
  refine ⟨max L (C₁.toReal * (2 * L) ^ 3 * V), hL.trans_le (le_max_left _ _),
    h6.mono fun s hs => ?_⟩
  have hs0 : 0 < s := hs.1
  have hsR : 2 * (L * s) < R := by
    have := (lt_div_iff₀ (by positivity)).1 (hs.2.trans_le (min_le_right _ _))
    linarith
  let g : SmoothBumpFunction (𝓡 3) (Φ 0).2 :=
    { rIn := L * s
      rOut := 2 * (L * s)
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith [mul_pos hL hs0]
      closedBall_subset := fun q hq => (hRN (closedBall_subset_closedBall hsR.le hq.1)).1 }
  have h7 : tsupport g ⊆ φ.symm '' closedBall (φ (Φ 0).2) (2 * (L * s)) :=
    g.tsupport_subset_symm_image_closedBall.trans (image_mono inter_subset_left)
  refine ⟨g, g.contMDiff, fun y => g.nonneg, h7.trans ?_, ?_, fun p hp => ⟨?_, ?_⟩⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact (hRN (closedBall_subset_closedBall hsR.le hq)).2
  · have h8 : frameVolume e (φ.symm '' closedBall (φ (Φ 0).2) (2 * (L * s))) ≤
        C₁ * volume (closedBall (φ (Φ 0).2) (2 * (L * s))) :=
      hvol _ (closedBall_subset_closedBall hsR.le) (isCompact_closedBall _ _)
    have h9 : C₁ * volume (closedBall (φ (Φ 0).2) (2 * (L * s))) < ⊤ :=
      ENNReal.mul_lt_top hC₁.lt_top measure_closedBall_lt_top
    have h10 := norm_setIntegral_le_of_norm_le_const (f := g) (C := 1) (h8.trans_lt h9)
      fun y _ => by rw [Real.norm_of_nonneg g.nonneg]; exact g.le_one
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
      image_eq_zero_of_notMem_tsupport fun h => hy (h7 h), one_mul] at h10
    refine (le_abs_self _).trans (h10.trans ((ENNReal.toReal_mono h9.ne h8).trans ?_))
    rw [ENNReal.toReal_mul, Measure.addHaar_closedBall _ _ (by positivity), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin]
    refine (Eq.le ?_).trans (mul_le_mul_of_nonneg_right (le_max_right L _) (by positivity))
    ring
  · have h8 := (hSN (ball_subset_ball (hs.2.le.trans (min_le_left _ _)) hp)).1
    rw [sub_zero] at h8
    refine h8.trans ?_
    have h9 : ‖p‖ ≤ s := (mem_ball_zero_iff.1 hp).le
    gcongr
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  · have h8 := (hSN (ball_subset_ball (hs.2.le.trans (min_le_left _ _)) hp)).2
    rw [sub_zero] at h8
    refine g.one_of_dist_le (by rw [← extChartAt_source (I := 𝓡 3)]; exact h8.2) ?_
    rw [dist_eq_norm]
    refine h8.1.trans ?_
    have h9 : ‖p‖ ≤ s := (mem_ball_zero_iff.1 hp).le
    change L₂ * ‖p‖ ≤ L * s
    gcongr
    exact (le_max_right _ _).trans (le_max_right _ _)

/-- Integrals in coordinates of functions that do not depend on the time. -/
theorem exists_setIntegral_snd_le [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (K : ℝ) :
    ∃ C, 0 < C ∧ ∀ v V Φ J, IsOpen V → IsFieldChart he v K V Φ J → ∀ t b, 0 ≤ b →
      (∀ p ∈ V, |(Φ p).1 - t| ≤ b) → ∀ f : Y → ℝ, Continuous f → (∀ y, 0 ≤ f y) →
        ∫ p in V, f (Φ p).2 ≤ C * b * ∫ y, f y ∂frameVolume e := by
  obtain ⟨C, hC, h⟩ := exists_setIntegral_chart_le he K
  refine ⟨2 * C, by positivity, fun v V Φ J hV hΦ t b hb hVb f hf hf0 => ?_⟩
  have := isLocallyFiniteMeasure_frameVolume he
  have h1 : Φ '' V ⊆ Icc (t - b) (t + b) ×ˢ univ := by
    rintro _ ⟨a, ha, rfl⟩
    have h2 := abs_le.1 (hVb a ha)
    exact ⟨⟨by linarith, by linarith⟩, mem_univ _⟩
  have h2 : IntegrableOn (fun p : ℝ × Y => f p.2) (Icc (t - b) (t + b) ×ˢ univ)
      (volume.prod (frameVolume e)) :=
    (hf.comp continuous_snd).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)
  refine (h v V Φ J hV hΦ (fun p => f p.2) (fun p => hf0 p.2) (h2.mono_set h1)).trans ?_
  have h3 := setIntegral_mono_set h2 (ae_of_all _ fun p => hf0 p.2) (ae_of_all _ h1)
  have h4 := setIntegral_prod_mul (μ := volume) (ν := frameVolume e) (fun _ : ℝ => (1 : ℝ)) f
    (Icc (t - b) (t + b)) univ
  simp only [one_mul, Measure.restrict_univ, setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Icc] at h4
  rw [h4, max_eq_left (by linarith)] at h3
  refine (mul_le_mul_of_nonneg_left h3 hC.le).trans_eq ?_
  ring

end SeibergWitten.MovingPath
