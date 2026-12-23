/-
The Riemannian measure in a patch.
-/
import Canon.Lemmas.Manifold.EllipticPatch.Basic
import Canon.Lemmas.Riemannian.Coordinate.Gram
import Canon.Lemmas.Riemannian.VolumeMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The Riemannian measure in a smooth chart and in a patch

A chart which is smooth with smooth inverse, in the atlas or not, sees a metric as a metric in
coordinates and the Riemannian measure as `√(det g_ij) dy`.  For a patch this is a smooth
positive density on the image in the cube, so over a compact part of the patch the `L²` norms on
the manifold and in the cube bound each other.

## Main definitions

* `EllipticPatch.Patch.euclidean`: the patch with values in the Euclidean space.
* `EllipticPatch.Patch.density`: the density of the Riemannian measure in the patch.

## Main results

* `Riemannian.volumeMeasure_restrict_source_eq`: the measure in a smooth chart.
* `EllipticPatch.Patch.integral_eq`: integrals in the patch.
* `EllipticPatch.Patch.exists_eLpNorm_bounds`: the `L²` norms over a compact part.
-/

open Bundle MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal NNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))
  {e c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
  (he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source)
  (he' : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target)

/-- Pulling back a smooth family of bilinear forms by a smooth family of maps is smooth. -/
theorem contDiffAt_bilinearComp {D V : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {G : D → V →L[ℝ] V →L[ℝ] ℝ}
    {A : D → V →L[ℝ] V} {z : D} (hG : ContDiffAt ℝ ∞ G z) (hA : ContDiffAt ℝ ∞ A z) :
    ContDiffAt ℝ ∞ (fun y => (G y).bilinearComp (A y) (A y)) z :=
  contDiffAt_clm_apply fun u => contDiffAt_clm_apply fun v =>
    (hG.clm_apply (hA.clm_apply (g := fun _ => u) contDiffAt_const)).clm_apply
      (hA.clm_apply (g := fun _ => v) contDiffAt_const)

include he' in
/-- In a smooth chart the metric is the pull-back of its expression in a chart of the atlas. -/
theorem chartMetric_eq_bilinearComp (hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) M)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ e.target) (hzc : e.symm z ∈ c.source) :
    chartMetric g.inner e z = (chartMetric g.inner c (c (e.symm z))).bilinearComp
      (fderiv ℝ (c ∘ e.symm) z) (fderiv ℝ (c ∘ e.symm) z) := by
  have hd : MDifferentiableAt (𝓡 n) (𝓡 n) e.symm z :=
    (he'.contMDiffAt (e.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  have h : fderiv ℝ (c ∘ e.symm) z =
      (mfderiv (𝓡 n) (𝓡 n) c (e.symm z)).comp (mfderiv (𝓡 n) (𝓡 n) e.symm z) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp z (mdifferentiableAt_atlas hc hzc) hd
  ext a b
  rw [h]
  exact (chartMetric_apply_mfderiv g hc hzc _ _).symm

include he he' in
/-- A smooth chart sees a metric as a metric in coordinates. -/
theorem isMetricOn_chartMetric_of_smooth : IsMetricOn (chartMetric g.inner e) e.target where
  isOpen := e.open_target
  contDiffOn := by
    intro z₀ hz₀
    refine ContDiffAt.contDiffWithinAt ?_
    set c := chartAt (EuclideanSpace ℝ (Fin n)) (e.symm z₀)
    have hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) M := chart_mem_atlas _ _
    have hx : e.symm z₀ ∈ c.source := mem_chart_source _ _
    have hτ : ContDiffAt ℝ ∞ (c ∘ e.symm) z₀ := contMDiffAt_iff_contDiffAt.1 <|
      (contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc) hx).comp z₀
        (he'.contMDiffAt (e.open_target.mem_nhds hz₀))
    have hτ' : ContDiffAt ℝ ∞ (fderiv ℝ (c ∘ e.symm)) z₀ := hτ.fderiv_right (m := ∞) (by simp)
    have hc₀ : ContDiffAt ℝ ∞ (chartMetric g.inner c) ((c ∘ e.symm) z₀) :=
      (contDiffOn_chartMetric g hc).contDiffAt (c.open_target.mem_nhds (c.map_source hx))
    have hG : ContDiffAt ℝ ∞ (fun z => chartMetric g.inner c ((c ∘ e.symm) z)) z₀ :=
      hc₀.comp z₀ hτ
    refine (contDiffAt_bilinearComp hG hτ').congr_of_eventuallyEq ?_
    filter_upwards [e.open_target.mem_nhds hz₀, (e.symm.continuousAt (by simpa using hz₀))
      (c.open_source.mem_nhds hx)] with z hz hzc
    exact chartMetric_eq_bilinearComp g he' hc hz hzc
  symm y u v := g.symm (e.symm y) (mfderiv (𝓡 n) (𝓡 n) e.symm y u)
    (mfderiv (𝓡 n) (𝓡 n) e.symm y v)
  pos y hy u hu := by
    let E := EuclideanSpace ℝ (Fin n)
    let A : E →L[ℝ] E := mfderiv (𝓡 n) (𝓡 n) e.symm y
    let B : E →L[ℝ] E := mfderiv (𝓡 n) (𝓡 n) e (e.symm y)
    have hm : OpenPartialHomeomorph.MDifferentiable (𝓡 n) (𝓡 n) e :=
      ⟨he.mdifferentiableOn (by simp), he'.mdifferentiableOn (by simp)⟩
    have hBA : B.comp A = ContinuousLinearMap.id ℝ E :=
      OpenPartialHomeomorph.MDifferentiable.comp_symm_deriv hm hy
    have h1 : B (A u) = u := congrArg (fun L : E →L[ℝ] E => L u) hBA
    have h2 : A u ≠ 0 := fun h0 => hu (h1.symm.trans ((congrArg B h0).trans (map_zero B)))
    show 0 < g.inner (e.symm y) (A u) (A u)
    exact g.pos (e.symm y) (A u) h2

variable [MeasurableSpace M] [BorelSpace M]

include he' in
/-- In a smooth chart the Riemannian measure is that of the chart. -/
theorem volumeMeasure_restrict_source_eq :
    (Riemannian.volumeMeasure g).restrict e.source = chartVolumeMeasure g e := by
  have hS := e.open_source.measurableSet
  have hnull : chartVolumeMeasure g e e.sourceᶜ = 0 :=
    chartVolumeMeasure_eq_zero_of_disjoint e hS.compl disjoint_compl_left
  have hsrc : (chartVolumeMeasure g e).restrict e.source = chartVolumeMeasure g e :=
    Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hnull)
  set U : e.target → Set (EuclideanSpace ℝ (Fin n)) := fun z => e.target ∩ e.symm ⁻¹'
    (chartAt (EuclideanSpace ℝ (Fin n)) (e.symm z)).source
  obtain ⟨t, htc, ht⟩ := TopologicalSpace.isOpen_iUnion_countable U fun z =>
    e.continuousOn_symm.isOpen_inter_preimage e.open_target (chartAt _ _).open_source
  have hcov : e.source =
      ⋃ z ∈ t, e.source ∩ (chartAt (EuclideanSpace ℝ (Fin n)) (e.symm z)).source := by
    refine subset_antisymm (fun x hx => ?_) (iUnion₂_subset fun z _ => inter_subset_left)
    have hx' : e x ∈ ⋃ z ∈ t, U z := by
      rw [ht]
      exact mem_iUnion.2 ⟨⟨e x, e.map_source hx⟩, e.map_source hx, mem_chart_source _ _⟩
    obtain ⟨z, hz, -, hxc⟩ := mem_iUnion₂.1 hx'
    rw [mem_preimage, e.left_inv hx] at hxc
    exact mem_iUnion₂.2 ⟨z, hz, hx, hxc⟩
  rw [← hsrc, hcov, Measure.restrict_biUnion_congr htc]
  intro z _
  set c := chartAt (EuclideanSpace ℝ (Fin n)) (e.symm z)
  have hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) M := chart_mem_atlas _ _
  refine Measure.ext fun B hB => ?_
  rw [Measure.restrict_apply hB, Measure.restrict_apply hB]
  have hBm : MeasurableSet (B ∩ (e.source ∩ c.source)) :=
    hB.inter (hS.inter c.open_source.measurableSet)
  set B' := B ∩ (e.source ∩ c.source)
  have hBe : B' ⊆ e.source := inter_subset_right.trans inter_subset_left
  have hBc : B' ⊆ c.source := inter_subset_right.trans inter_subset_right
  rw [volumeMeasure_apply_of_subset_source hc hBm hBc, chartVolumeMeasure_apply hBm]
  have h := lintegral_gramDensity_eq_of_subset (g := g) e.open_target he'
    (G := fun y => chartMetric g.inner e y) (fun _ _ _ _ => rfl) hc
    (measurableSet_symm_preimage_inter_target hBm e) inter_subset_right
    (e.symm.injOn.mono inter_subset_right) fun y hy => hBc hy.1
  simp only [← chartVolumeDensity_eq] at h
  rw [h.2]
  congr 2
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨e x, ⟨show e.symm (e x) ∈ B' by rw [e.left_inv (hBe hx)]; exact hx,
      e.map_source (hBe hx)⟩, show c (e.symm (e x)) = c x by rw [e.left_inv (hBe hx)]⟩
  · rintro ⟨y, hy, rfl⟩
    exact mem_image_of_mem c hy.1

end Riemannian

namespace EllipticPatch

open Riemannian (chartVolumeMeasure chartVolumeDensity)
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  (P : Patch n M)

/-- The patch with values in the Euclidean space. -/
def Patch.euclidean : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)) :=
  P.chart.transHomeomorph (EuclideanSpace.equiv (Fin n) ℝ).symm.toHomeomorph

/-- The patch with values in the Euclidean space is smooth. -/
theorem Patch.contMDiffOn_euclidean :
    ContMDiffOn (𝓡 n) (𝓡 n) ∞ P.euclidean P.euclidean.source :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.contMDiff.comp_contMDiffOn P.contMDiffOn_chart

/-- Its inverse is smooth. -/
theorem Patch.contMDiffOn_euclidean_symm :
    ContMDiffOn (𝓡 n) (𝓡 n) ∞ P.euclidean.symm P.euclidean.target :=
  P.contMDiffOn_symm.comp (EuclideanSpace.equiv (Fin n) ℝ).contDiff.contMDiff.contMDiffOn
    fun _ hy => hy

variable [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- The density `√(det g_ij)` of the Riemannian measure in the coordinates of the patch. -/
def Patch.density (y : Fin n → ℝ) : ℝ :=
  Riemannian.Coord.volDensity (chartMetric g.inner P.euclidean) (WithLp.toLp 2 y)

/-- The density is smooth on the image. -/
theorem Patch.contDiffOn_density : ContDiffOn ℝ ∞ (P.density g) P.chart.target :=
  (Riemannian.Coord.contDiffOn_volDensity (Riemannian.isMetricOn_chartMetric_of_smooth g
    P.contMDiffOn_euclidean P.contMDiffOn_euclidean_symm)).comp
    (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.contDiffOn fun _ hy => hy

/-- The density is positive on the image. -/
theorem Patch.density_pos {y : Fin n → ℝ} (hy : y ∈ P.chart.target) : 0 < P.density g y :=
  Riemannian.Coord.volDensity_pos (Riemannian.isMetricOn_chartMetric_of_smooth g
    P.contMDiffOn_euclidean P.contMDiffOn_euclidean_symm) hy

variable [MeasurableSpace M] [BorelSpace M]

/-- The Riemannian measure on the patch, transported from the image. -/
theorem Patch.volumeMeasure_restrict_source :
    (Riemannian.volumeMeasure g).restrict P.chart.source =
      ((volume.restrict P.chart.target).withDensity
        fun y => ENNReal.ofReal (P.density g y)).map P.chart.symm := by
  refine (Riemannian.volumeMeasure_restrict_source_eq g P.contMDiffOn_euclidean_symm).trans
    (Measure.ext fun B hB => ?_)
  have hm : MeasurableSet (P.chart.symm ⁻¹' B ∩ P.chart.target) := by
    have h : Measurable (P.chart.target.domRestrict P.chart.symm) :=
      P.chart.continuousOn_symm.domRestrict.measurable
    have := P.chart.open_target.measurableSet.subtype_image (h hB)
    convert! this using 1
    ext y
    simp [and_comm]
  have hae : AEMeasurable P.chart.symm ((volume.restrict P.chart.target).withDensity
      fun y => ENNReal.ofReal (P.density g y)) :=
    (P.chart.continuousOn_symm.aemeasurable P.chart.open_target.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  rw [Riemannian.chartVolumeMeasure_apply hB, Measure.map_apply_of_aemeasurable hae hB,
    withDensity_apply', Measure.restrict_restrict' P.chart.open_target.measurableSet]
  exact (MeasurePreserving.setLIntegral_comp_preimage_emb (PiLp.volume_preserving_ofLp (Fin n))
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding
    (fun y => ENNReal.ofReal (P.density g y)) (P.chart.symm ⁻¹' B ∩ P.chart.target))

/-- Lower integrals in the patch. -/
theorem Patch.setLIntegral_eq {f : M → ℝ≥0∞}
    (hf : AEMeasurable f (Riemannian.volumeMeasure g)) :
    ∫⁻ x in P.chart.source, f x ∂Riemannian.volumeMeasure g =
      ∫⁻ y in P.chart.target, ENNReal.ofReal (P.density g y) * f (P.chart.symm y) := by
  have hf' := hf.restrict (s := P.chart.source)
  rw [P.volumeMeasure_restrict_source g] at hf' ⊢
  have hae : AEMeasurable P.chart.symm ((volume.restrict P.chart.target).withDensity
      fun y => ENNReal.ofReal (P.density g y)) :=
    (P.chart.continuousOn_symm.aemeasurable P.chart.open_target.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hm : AEMeasurable (fun y => ENNReal.ofReal (P.density g y))
      (volume.restrict P.chart.target) := ENNReal.measurable_ofReal.comp_aemeasurable
    ((P.contDiffOn_density g).continuousOn.aemeasurable P.chart.open_target.measurableSet)
  rw [lintegral_map' hf' hae, lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ hm
    (ae_of_all _ fun y => ENNReal.ofReal_lt_top)]
  rfl

/-- The integral of a function supported in the patch is the integral of its reading against the
density. -/
theorem Patch.integral_eq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : M → G}
    (hf : AEStronglyMeasurable f (Riemannian.volumeMeasure g))
    (hfs : Function.support f ⊆ P.chart.source) :
    ∫ x, f x ∂Riemannian.volumeMeasure g =
      ∫ y in P.chart.target, P.density g y • f (P.chart.symm y) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := P.chart.source)
    fun x hx => Function.notMem_support.1 fun h => hx (hfs h)]
  have hf' := hf.restrict (s := P.chart.source)
  rw [P.volumeMeasure_restrict_source g] at hf' ⊢
  have hT := P.chart.open_target.measurableSet
  have hm : AEMeasurable (fun y => ENNReal.ofReal (P.density g y))
      (volume.restrict P.chart.target) := ENNReal.measurable_ofReal.comp_aemeasurable
    ((P.contDiffOn_density g).continuousOn.aemeasurable hT)
  rw [integral_map ((P.chart.continuousOn_symm.aemeasurable hT).mono_ac
      (withDensity_absolutelyContinuous _ _)) hf',
    integral_withDensity_eq_integral_toReal_smul₀ hm (ae_of_all _ fun y => ENNReal.ofReal_lt_top)]
  exact setIntegral_congr_fun hT fun y hy => by
    show (ENNReal.ofReal (P.density g y)).toReal • _ = _
    rw [ENNReal.toReal_ofReal (P.density_pos g hy).le]

/-- Over a compact part of the patch the `L²` norms on the manifold and in the cube bound each
other. -/
theorem Patch.exists_eLpNorm_bounds [T2Space M] {K : Set M} (hK : IsCompact K)
    (hKP : K ⊆ P.chart.source) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ {G : Type} [NormedAddCommGroup G] (f : M → G),
        AEStronglyMeasurable f (Riemannian.volumeMeasure g) → Function.support f ⊆ K →
          eLpNorm f 2 (Riemannian.volumeMeasure g) ≤
              C * eLpNorm (P.chart.target.indicator (f ∘ P.chart.symm)) 2 volume ∧
            eLpNorm (P.chart.target.indicator (f ∘ P.chart.symm)) 2 volume ≤
              C * eLpNorm f 2 (Riemannian.volumeMeasure g) := by
  set K' := P.chart '' K
  have hK' : IsCompact K' := hK.image_of_continuousOn (P.chart.continuousOn.mono hKP)
  have hK't : K' ⊆ P.chart.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact P.chart.map_source (hKP hx)
  have hd : ContinuousOn (P.density g) K' := (P.contDiffOn_density g).continuousOn.mono hK't
  obtain ⟨A, hA0, hA⟩ : ∃ A : ℝ, 1 ≤ A ∧ ∀ y ∈ K', P.density g y ≤ A ∧ 1 ≤ A * P.density g y := by
    obtain ⟨A₁, h₁⟩ := hK'.exists_bound_of_continuousOn hd
    obtain ⟨A₂, h₂⟩ := hK'.exists_bound_of_continuousOn
      (hd.inv₀ fun y hy => (P.density_pos g (hK't hy)).ne')
    refine ⟨max 1 (max A₁ A₂), le_max_left _ _, fun y hy => ⟨?_, ?_⟩⟩
    · exact ((le_abs_self _).trans (h₁ y hy)).trans ((le_max_left _ _).trans (le_max_right _ _))
    · rw [← div_le_iff₀ (P.density_pos g (hK't hy)), one_div]
      exact ((le_abs_self _).trans (h₂ y hy)).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨ENNReal.ofReal A, ENNReal.ofReal_ne_top, fun {G} _ f hf hfK => ?_⟩
  set a : (Fin n → ℝ) → ℝ≥0∞ := P.chart.target.indicator fun y => ‖f (P.chart.symm y)‖ₑ ^ (2 : ℝ)
  have h1 : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂Riemannian.volumeMeasure g =
      ∫⁻ y, ENNReal.ofReal (P.density g y) * a y := by
    rw [← setLIntegral_eq_of_support_subset (s := P.chart.source) fun x hx =>
        hKP (hfK fun h0 => hx (by simp [h0])),
      P.setLIntegral_eq g (hf.enorm.pow_const _),
      ← lintegral_indicator P.chart.open_target.measurableSet]
    exact lintegral_congr fun y => Set.indicator_mul_right _ _ _
  have h2 : ∫⁻ y, ‖P.chart.target.indicator (f ∘ P.chart.symm) y‖ₑ ^ (2 : ℝ) = ∫⁻ y, a y :=
    lintegral_congr fun y => by
      by_cases hy : y ∈ P.chart.target <;> simp [a, hy]
  have hle : ∀ y, ENNReal.ofReal (P.density g y) * a y ≤ ENNReal.ofReal A * a y ∧
      a y ≤ ENNReal.ofReal A * (ENNReal.ofReal (P.density g y) * a y) := fun y => by
    by_cases hy : y ∈ K'
    · obtain ⟨h, h'⟩ := hA y hy
      refine ⟨mul_le_mul' (ENNReal.ofReal_le_ofReal h) le_rfl, ?_⟩
      rw [← mul_assoc, ← ENNReal.ofReal_mul (zero_le_one.trans hA0)]
      exact le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 h')
    · have : a y = 0 := by
        by_cases ht : y ∈ P.chart.target
        · have : f (P.chart.symm y) = 0 := Function.notMem_support.1 fun h =>
            hy ⟨_, hfK h, P.chart.right_inv ht⟩
          simp [a, ht, this]
        · simp [a, ht]
      simp [this]
  have hroot : ∀ {I J : ℝ≥0∞}, I ≤ ENNReal.ofReal A * J →
      I ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal A * J ^ (1 / 2 : ℝ) := fun {I J} h => by
    refine (ENNReal.rpow_le_rpow h (by norm_num)).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine mul_le_mul' ?_ le_rfl
    conv_rhs => rw [← ENNReal.rpow_one (ENNReal.ofReal A)]
    exact ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_ofReal.2 hA0) (by norm_num)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, h1, h2]
  refine ⟨hroot ?_, hroot ?_⟩
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun y => (hle y).1
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun y => (hle y).2

end EllipticPatch
