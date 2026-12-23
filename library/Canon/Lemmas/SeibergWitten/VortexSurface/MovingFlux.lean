/-
The flux of the curvature is continuous in the path of pairs and in the one-forms.
-/
import Canon.Lemmas.Manifold.FrameHodge.Primitive
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.PathLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.TurnPath
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Basic
import Canon.Lemmas.SeibergWitten.LargeField.VacuumCurvature
import Canon.Lemmas.SeibergWitten.LargeField.ZerosCurvature
import Canon.Lemmas.SeibergWitten.VortexSurface.CurvatureFlux

/-!
# Fluxes through moving one-forms

The flux of the curvature of a path of pairs through one-forms of compact support in time is an
integral without derivatives of the path. So it is continuous in the path and in the one-forms at
once.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.tendsto_curvatureFlux`
-/

open Filter Manifold MeasureTheory MonopoleFloer Set
open SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable (D : SliceDatum) {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- **The flux** is an integral over a compact set, and the integrand is affine in the path. -/
private theorem exists_curvatureFlux_eq {α : Λ → ℝ → D.Slice → Fin 3 → ℝ}
    (hα : IsSmoothFunctionFamily fun p : Λ × ℝ => α p.1 p.2) {R : ℝ}
    (hR : ∀ l t, R ≤ |t| → α l t = 0) : ∃ (b : Λ × ℝ × D.Slice → ℝ)
      (c : Λ × ℝ × D.Slice → Fin 3 → ℝ), Continuous b ∧ Continuous c ∧ ∀ l z, IsSmoothFamily z →
        curvatureFlux D.isLocalFrameOn D.field (α l) z = ∫ p in Icc (-R) R ×ˢ univ,
          (b (l, p) + (z p.1).1 p.2 ⬝ᵥ c (l, p)) ∂(volume.prod (frameVolume D.frame)) := by
  have he := D.isLocalFrameOn
  have hdir := SeibergWitten.contMDiff_direction he D.field D.contMDiff_field D.field_ne_zero
  have : IsFiniteMeasure (frameVolume D.frame) := SeibergWitten.isFiniteMeasure_frameVolume he
  have h0 : Continuous fun p : Λ × ℝ × D.Slice => starCurvature he D.field 0 p.2.2 :=
    continuous_pi fun k => (contMDiff_starCurvature_family (P := ℝ) he hdir (z := fun _ => 0)
      ⟨contMDiff_const, contMDiff_const⟩ k).continuous.comp
        (continuous_snd (X := Λ) (Y := ℝ × D.Slice))
  have h1 : Continuous fun p : Λ × ℝ × D.Slice => starCurvature he D.field (α p.1 p.2.1) p.2.2 :=
    continuous_pi fun k => (contMDiff_starCurvature_family he hdir
      (z := fun p : Λ × ℝ => (α p.1 p.2, 0)) ⟨hα, contMDiff_const⟩ k).continuous.comp
        (Homeomorph.prodAssoc Λ ℝ D.Slice).symm.continuous
  have h2 : Continuous fun p : Λ × ℝ × D.Slice => α p.1 p.2.1 p.2.2 :=
    hα.continuous.comp (Homeomorph.prodAssoc Λ ℝ D.Slice).symm.continuous
  refine ⟨_, _, h2.dotProduct h0, h1.sub h0, fun l z hz => ?_⟩
  have hl : Continuous fun p : ℝ × D.Slice => (l, p) := continuous_const.prodMk continuous_id
  have ha : Continuous fun p : ℝ × D.Slice => (z p.1).1 p.2 := hz.1.continuous
  have h3 := ((h2.dotProduct h0).comp hl).add (ha.dotProduct ((h1.sub h0).comp hl))
  refine Eq.trans ?_ (setIntegral_prod _ (h3.continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_univ))).symm
  simp only [Measure.restrict_univ, curvatureFlux]
  refine Eq.trans (integral_congr_ae (.of_forall fun t => ?_))
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_).symm
  · have hi {f : D.Slice → ℝ} (hf : Continuous f) : Integrable f (frameVolume D.frame) :=
      hf.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hz' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (z t).1 := (isSmoothField_slice hz t).1
    have hα' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (α l t) := hα.contMDiff (l, t)
    have h4 (a : D.Slice → Fin 3 → ℝ) (y : D.Slice) (k : Fin 3) : starCurvature he D.field a y k -
        starCurvature he D.field 0 y k = frameCurl he (fun i y => a y i) k y := by
      rw [starCurvature_eq_frameCurl_sub, starCurvature_eq_frameCurl_sub]
      simp [frameCurl, frameDeriv_fun_const]
    have h5 {a a' : D.Slice → Fin 3 → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a)
        (ha' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a') :=
      hi (ha.continuous.dotProduct (Manifold.FrameHodge.contMDiff_frameCurl_pi he ha').continuous)
    have h6 := hi ((h2.dotProduct h0).comp (hl.comp (.prodMk_right t)))
    have h7 := (integral_add h6 (h5 hα' hz')).trans ((congrArg (_ + ·)
      (Manifold.FrameHodge.integral_sum_mul_frameCurl_comm he hα' hz')).trans
        (integral_add h6 (h5 hz' hα')).symm)
    refine Eq.trans (integral_congr_ae (.of_forall fun y => ?_))
      (h7.trans (integral_congr_ae (.of_forall fun y => ?_)))
    · simp only [dotProduct, ← h4, mul_sub, Finset.sum_sub_distrib]
      exact (add_sub_cancel _ _).symm
    · simp only [dotProduct, ← h4]
      rfl
  · have h4 : α l t = 0 := hR l t (le_of_not_ge fun h => ht (abs_le.1 h))
    simp [h4]

variable {D}

/-- **Fluxes of the curvature** are continuous in the paths and in the one-forms, and they do not
see gauge transformations. -/
theorem tendsto_curvatureFlux {α : Λ → ℝ → D.Slice → Fin 3 → ℝ}
    (hα : IsSmoothFunctionFamily fun p : Λ × ℝ => α p.1 p.2) {R : ℝ}
    (hR : ∀ l t, R ≤ |t| → α l t = 0) {l : ℕ → Λ} {l₀ : Λ} (hl : Tendsto l atTop (𝓝 l₀))
    {z : ℕ → ℝ → MonopoleFloer.Field D.Slice} {v : ℝ → MonopoleFloer.Field D.Slice}
    {g : ℕ → D.Slice → ℂ} (hz : ∀ n, IsSmoothFamily (z n) ∧ g n ∈ gaugeGroup D.Slice)
    (hv : IsSmoothFamily v) (h : TendsToPath D.frame univ
      (fun n t => gaugeField D.isLocalFrameOn D.field (g n) (z n t)) v) :
    Tendsto (fun n => curvatureFlux D.isLocalFrameOn D.field (α (l n)) (z n)) atTop
      (𝓝 (curvatureFlux D.isLocalFrameOn D.field (α l₀) v)) := by
  have he := D.isLocalFrameOn
  have hdir := SeibergWitten.contMDiff_direction he D.field D.contMDiff_field D.field_ne_zero
  have : IsFiniteMeasure (frameVolume D.frame) := SeibergWitten.isFiniteMeasure_frameVolume he
  let w (n : ℕ) (t : ℝ) := gaugeField he D.field (g n) (z n t)
  have hw (n : ℕ) : IsSmoothFamily (w n) :=
    isSmoothFamily_gaugeField he D.contMDiff_field D.field_ne_zero (hz n).1 (G := fun _ => g n)
      ((hz n).2.1.comp contMDiff_snd) fun _ => (hz n).2.2
  obtain ⟨b, c, hb, hc, hbc⟩ := D.exists_curvatureFlux_eq hα hR
  have h1 (n : ℕ) : curvatureFlux he D.field (α (l n)) (z n) =
      curvatureFlux he D.field (α (l n)) (w n) := by
    simp only [w, curvatureFlux, starCurvature_gaugeField hdir (fun y =>
      SeibergWitten.dotProduct_direction_self he D.field (D.field_ne_zero y)) (hz n).2
        (isSmoothField_slice (hz n).1 _)]
  simp only [h1, hbc _ _ (hw _), hbc _ _ hv]
  have hK : IsCompact (Icc (-R) R ×ˢ (univ : Set D.Slice)) := isCompact_Icc.prod isCompact_univ
  have h2 := h.isSupClose he hw hv (mem_univ (-R - 1)) (mem_univ (R + 1)) hK
    (prod_mono (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) subset_rfl) 0
  have h3 (n : ℕ) {p : ℝ × D.Slice} (hp : p ∈ Icc (-R) R ×ˢ (univ : Set D.Slice)) :
      ‖(w n p.1).1 p.2 - (v p.1).1 p.2‖ₑ ≤ supSize (InstantonKnot.cylinderFrame D.frame)
        (Icc (-R) R ×ˢ univ) 0 (cylinderField (w n) - cylinderField v) :=
    (enorm_le_iff_norm_le.2 (norm_fst_le (cylinderField (w n) p - cylinderField v p))).trans
      (enorm_le_supSize hp)
  have hL := hl.isCompact_insert_range.prod hK
  obtain ⟨B, hB⟩ := hL.exists_bound_of_continuousOn hb.continuousOn
  obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hv.1.continuous.continuousOn
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B + 3 * ((A + 1) * C))
    (.of_forall fun n => ?_) ?_ ?_ ?_
  · exact ((hb.comp (.prodMk_right (l n))).add ((hw n).1.continuous.dotProduct
      (hc.comp (.prodMk_right (l n))))).aestronglyMeasurable
  · filter_upwards [h2.eventually_le_const one_pos] with n hn
    refine ae_restrict_of_forall_mem hK.measurableSet fun p hp => ?_
    have h4 : (l n, p) ∈ insert l₀ (range l) ×ˢ (Icc (-R) R ×ˢ (univ : Set D.Slice)) :=
      ⟨mem_insert_of_mem _ (mem_range_self n), hp⟩
    have h5 := (h3 n hp).trans hn
    rw [← ofReal_norm, ENNReal.ofReal_le_one] at h5
    have h6 := (norm_le_insert' _ _).trans (add_le_add (hA p hp) h5)
    refine (norm_add_le _ _).trans (add_le_add (hB _ h4) ((abs_dotProduct_le _ _).trans ?_))
    gcongr
    · exact (norm_nonneg _).trans h6
    · exact hC _ h4
  · exact continuousOn_const.integrableOn_compact hK
  · refine ae_restrict_of_forall_mem hK.measurableSet fun p hp => ?_
    have h4 : Tendsto (fun n => (w n p.1).1 p.2) atTop (𝓝 ((v p.1).1 p.2)) :=
      tendsto_iff_edist_tendsto_0.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        h2 (fun _ => zero_le) fun n => (edist_eq_enorm_sub _ _).trans_le (h3 n hp))
    have h5 := hl.prodMk_nhds (tendsto_const_nhds (x := p))
    exact ((hb.tendsto _).comp h5).add (((continuous_fst.dotProduct continuous_snd).tendsto
      ((v p.1).1 p.2, c (l₀, p))).comp (h4.prodMk_nhds ((hc.tendsto _).comp h5)))

end FurtherProofs.MonopoleKnot.SliceDatum
