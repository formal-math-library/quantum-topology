/-
Sections of a Dirac bundle made from functions in a gauged chart, and the chart readings.
-/
import Canon.Lemmas.Manifold.LeviCivita
import Canon.Lemmas.Manifold.SpincFour.Weitzenbock.FrameDensity
import Canon.Lemmas.Riemannian.Global.Integral
import Canon.Lemmas.Riemannian.Weitzenbock.ChartKernels

/-!
# Readings in gauged charts

On an inner product space that is the smooth sections of a Dirac bundle with the integrated
pointwise product, in which an operator is the Dirac operator of the bundle, every gauged chart
reads the operator in its smooth Dirac frame data, with the volume element as density.

## Main definitions

* `Manifold.SpincStructureFour.OrthonormalChart.pointSet`: the part of the manifold in the chart.
* `Manifold.SpincStructureFour.OrthonormalChart.volumeElement`: the volume element there.
* `Manifold.SpincStructureFour.GaugedCharts.putSection`: the section made from a function.
* `Manifold.SpincStructureFour.IsSectionSpace B emb T`.
* `GaugedCharts.sectionRead`: the readings of the space.

## Main results

* `GaugedCharts.isSmoothReading_sectionRead`.
-/

open Bundle Matrix Module Set Filter MeasureTheory Riemannian.Weitzenbock
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open scoped Manifold ContDiff Matrix Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace Manifold.SpincStructureFour

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o} {κ : Type} [Fintype κ] [DecidableEq κ]
  {B : DiracBundle g S.frameCover κ}

/-- The pointwise product of two families of vectors. -/
def pairing (ψ φ : M → κ → ℂ) (y : M) : ℝ :=
  inner ℝ (WithLp.toLp 2 (ψ y) : EuclideanSpace ℂ κ) (WithLp.toLp 2 (φ y))

/-- The pointwise product in a frame. -/
theorem pairing_eq_coordIn {i : S.Index} {y : M} (hy : y ∈ S.baseSet i) (ψ φ : M → κ → ℂ) :
    pairing ψ φ y = inner ℝ (WithLp.toLp 2 (B.coordIn i ψ y) : EuclideanSpace ℂ κ)
      (WithLp.toLp 2 (B.coordIn i φ y)) := by
  have hu : (B.coord i (S.indexAt y) y)ᴴ * B.coord i (S.indexAt y) y = 1 :=
    Unitary.star_mul_self_of_mem (B.coord_mem_unitaryGroup i _ y ⟨hy, S.mem_baseSet_at y⟩)
  rw [pairing, ← SpincFour.inner_matrixOp_of_unitary hu]
  rfl

/-- The pointwise product of sections is continuous. -/
theorem continuous_pairing {ψ φ : M → κ → ℂ} (hψ : ψ ∈ B.sections) (hφ : φ ∈ B.sections) :
    Continuous (pairing ψ φ) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  have hn := (S.isOpen_baseSet (S.indexAt y)).mem_nhds (S.mem_baseSet_at y)
  have h : ∀ {χ}, χ ∈ B.sections → ContinuousAt
      (fun w => (WithLp.toLp 2 (B.coordIn (S.indexAt y) χ w) : EuclideanSpace ℂ κ)) y :=
    fun {χ} hχ => (PiLp.continuous_toLp 2 _).continuousAt.comp
      ((hχ (S.indexAt y)).continuousOn.continuousAt hn)
  refine ((h hψ).inner (h hφ)).congr ?_
  filter_upwards [hn] with w hw
  exact (pairing_eq_coordIn hw ψ φ).symm

/-- A space of sections with the integrated product, and the Dirac operator on it. -/
structure IsSectionSpace [MeasurableSpace M] [BorelSpace M] {Sp : Type*} [NormedAddCommGroup Sp]
    [InnerProductSpace ℝ Sp] (B : DiracBundle g S.frameCover κ) (emb : Sp →ₗ[ℝ] M → κ → ℂ)
    (T : Module.End ℝ Sp) : Prop where
  /-- Its elements are sections. -/
  mem : ∀ s, emb s ∈ B.sections
  /-- Every section is among them. -/
  exists_eq : ∀ ψ ∈ B.sections, ∃ s, emb s = ψ
  /-- The product is the integral of the pointwise product. -/
  inner_eq : ∀ s t, inner ℝ s t = ∫ y, pairing (emb s) (emb t) y ∂Riemannian.volumeMeasure g
  /-- The operator is the Dirac operator. -/
  map_eq : ∀ s, emb (T s) = B.dirac (emb s)

/-- The operator vanishes where the section vanishes nearby. -/
theorem dirac_eq_zero_of_eventuallyEq {ψ : M → κ → ℂ} {y : M} (h : ψ =ᶠ[𝓝 y] 0) :
    B.dirac ψ y = 0 := by
  have hev : B.coordIn (S.indexAt y) ψ =ᶠ[𝓝 y] fun _ => (0 : κ → ℂ) :=
    h.mono fun w hw => by simp [UnitaryConnection.coordIn, show ψ w = 0 from hw]
  have hn : ∀ v, B.nabla (S.indexAt y) ψ y v = 0 := fun v => by
    simp only [UnitaryConnection.nabla, hev.mfderiv_eq, mfderiv_const, hev.self_of_nhds,
      mulVec_zero]
    exact add_zero _
  simp [DiracBundle.dirac, DiracBundle.diracAt, DiracBundle.summand, hn]

namespace OrthonormalChart

variable (C : OrthonormalChart S)

/-- The points of the manifold in the chart. -/
def pointSet : Set M :=
  (chartAt (EuclideanSpace ℝ (Fin 4)) C.center).source ∩
    chartAt (EuclideanSpace ℝ (Fin 4)) C.center ⁻¹' C.domain

variable {C} {y : M} {z : EuclideanSpace ℝ (Fin 4)}

/-- The points of the chart form an open set. -/
theorem isOpen_pointSet : IsOpen C.pointSet :=
  (chartAt (EuclideanSpace ℝ (Fin 4)) C.center).isOpen_inter_preimage C.isOpen

/-- A point with coordinates in the domain is in the chart. -/
theorem point_mem_pointSet (hz : z ∈ C.domain) : C.point z ∈ C.pointSet :=
  ⟨point_mem_source hz, show _ ∈ C.domain by rwa [chartAt_point hz]⟩

/-- A point of the chart is the point of its coordinates. -/
theorem point_chartAt (hy : y ∈ C.pointSet) :
    C.point (chartAt (EuclideanSpace ℝ (Fin 4)) C.center y) = y :=
  (chartAt (EuclideanSpace ℝ (Fin 4)) C.center).left_inv hy.1

/-- A point of the chart is over the spinor frame. -/
theorem mem_baseSet_of_mem_pointSet (hy : y ∈ C.pointSet) : y ∈ S.baseSet C.index := by
  simpa [point_chartAt hy] using point_mem_baseSet (C := C) hy.2

/-- The inverse chart is continuous on the domain. -/
theorem continuousOn_point : ContinuousOn C.point C.domain :=
  (chartAt (EuclideanSpace ℝ (Fin 4)) C.center).continuousOn_symm.mono fun _ hz => mem_target hz

variable (C) in
/-- The volume element of the metric in the coordinates of the chart. -/
def volumeElement : EuclideanSpace ℝ (Fin 4) → ℝ :=
  Riemannian.Coord.volDensity
    (chartMetric g.inner (chartAt (EuclideanSpace ℝ (Fin 4)) C.center))

/-- The volume element is positive. -/
theorem volumeElement_pos (hz : z ∈ C.domain) : 0 < C.volumeElement z :=
  Riemannian.Coord.volDensity_pos (Riemannian.isMetricOn_chartMetric g (chart_mem_atlas _ _))
    (mem_target hz)

/-- The volume element is continuous. -/
theorem continuousOn_volumeElement : ContinuousOn C.volumeElement C.domain :=
  (Riemannian.Coord.contDiffOn_volDensity
    (Riemannian.isMetricOn_chartMetric g (chart_mem_atlas _ _))).continuousOn.mono
      fun _ hz => mem_target hz

variable [MeasurableSpace M] [BorelSpace M]

/-- **A continuous function vanishing outside a compact part of the chart integrates to the
integral against the density of the frame.** -/
theorem integral_volumeMeasure_eq {L : Set (EuclideanSpace ℝ (Fin 4))} (hL : IsCompact L)
    (hLC : L ⊆ C.domain) {h : M → ℝ} (hc : Continuous h)
    (h0 : ∀ y, y ∉ C.point '' L → h y = 0) :
    ∫ y, h y ∂Riemannian.volumeMeasure g = ∫ z in L, C.volumeElement z * h (C.point z) := by
  set e := chartAt (EuclideanSpace ℝ (Fin 4)) C.center
  have hsupp : Function.support h ⊆ e.source := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := by_contra fun hn => hy (h0 y hn)
    exact point_mem_source (hLC hz)
  rw [Riemannian.Global.integral_eq_setIntegral_chart g (chart_mem_atlas _ C.center) hc hsupp]
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero e.open_target.measurableSet
    (hLC.trans fun _ hz => mem_target hz) fun z hz => ?_).trans
      (setIntegral_congr_fun hL.measurableSet fun z hz => ?_)
  · have hzero : h (e.symm z) = 0 := h0 _ fun ⟨w, hw, hwe⟩ => hz.2 <| by
      rwa [← e.right_inv hz.1, ← show C.point w = e.symm z from hwe, chartAt_point (hLC hw)]
    exact mul_eq_zero_of_right _ hzero
  · rfl

end OrthonormalChart

namespace GaugedCharts

variable {c : Fin 4 → Matrix κ κ ℂ} (Gc : GaugedCharts B c) (x : M)
  {f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℂ κ}

/-- The pointwise product in a gauged chart. -/
theorem pairing_point (ψ φ : M → κ → ℂ) {z : EuclideanSpace ℝ (Fin 4)}
    (hz : z ∈ (Gc.chart x).domain) :
    pairing ψ φ ((Gc.chart x).point z) = inner ℝ (Gc.reading x ψ z) (Gc.reading x φ z) :=
  (Gc.inner_reading x ψ φ hz).symm

/-- The section with a given reading in the chart, zero outside it. -/
def putSection (f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℂ κ) (y : M) : κ → ℂ :=
  (Gc.chart x).pointSet.indicator (fun w => B.coord (S.indexAt w) (Gc.chart x).index w *ᵥ
    WithLp.ofLp (SpincFour.matrixOp
      (Gc.gauge x (chartAt (EuclideanSpace ℝ (Fin 4)) (Gc.chart x).center w))
      (f (chartAt (EuclideanSpace ℝ (Fin 4)) (Gc.chart x).center w)))) y

/-- Outside the support of the function the section vanishes. -/
theorem putSection_eq_zero {y : M} (hy : y ∉ (Gc.chart x).point '' tsupport f) :
    Gc.putSection x f y = 0 := by
  by_cases hO : y ∈ (Gc.chart x).pointSet
  · rw [putSection, Set.indicator_of_mem hO, image_eq_zero_of_notMem_tsupport fun h =>
      hy ⟨_, h, OrthonormalChart.point_chartAt hO⟩]
    simp
  · exact Set.indicator_of_notMem hO _

/-- The section is read as the function. -/
theorem reading_putSection (f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℂ κ)
    {z : EuclideanSpace ℝ (Fin 4)} (hz : z ∈ (Gc.chart x).domain) :
    Gc.reading x (Gc.putSection x f) z = f z := by
  have hb := OrthonormalChart.point_mem_baseSet hz
  rw [reading, UnitaryConnection.coordIn, putSection,
    Set.indicator_of_mem (OrthonormalChart.point_mem_pointSet hz),
    OrthonormalChart.chartAt_point hz, mulVec_mulVec,
    B.coord_mul _ _ _ _ ⟨⟨hb, S.mem_baseSet_at _⟩, hb⟩, B.coord_self hb, one_mulVec,
    WithLp.toLp_ofLp]
  exact congrArg (fun L : EuclideanSpace ℂ κ →L[ℝ] EuclideanSpace ℂ κ => L _)
    ((Gc.isRotation x).inv_mul z hz)

variable [T2Space M]

/-- The section of a smooth function with compact support in the chart is smooth. -/
theorem putSection_mem (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (hU : tsupport f ⊆ (Gc.chart x).domain) : Gc.putSection x f ∈ B.sections := by
  set C := Gc.chart x
  set e := chartAt (EuclideanSpace ℝ (Fin 4)) C.center
  intro i y hy
  refine ContMDiffAt.contMDiffWithinAt ?_
  by_cases hO : y ∈ C.pointSet
  · have hn : S.baseSet i ∩ C.pointSet ∈ 𝓝 y :=
      ((S.isOpen_baseSet i).inter OrthonormalChart.isOpen_pointSet).mem_nhds ⟨hy, hO⟩
    set w := fun z => WithLp.ofLp (SpincFour.matrixOp (Gc.gauge x z) (f z))
    have hw : ContMDiffAt (𝓡 4) 𝓘(ℝ, κ → ℂ) ∞ (w ∘ e) y := by
      refine (((PiLp.continuousLinearEquiv 2 ℝ fun _ : κ => ℂ).contDiff.contDiffAt.comp (e y)
        (((SpincFour.contDiffOn_matrixOp (Gc.contDiffOn_gauge x)).clm_apply hf.contDiffOn).contDiffAt
          (C.isOpen.mem_nhds hO.2))).contMDiffAt).comp y ?_
      exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas C.center) hO.1
    refine ContMDiffAt.congr_of_eventuallyEq (f := fun v => B.coord i C.index v *ᵥ w (e v))
      (contMDiffAt_pi_space.2 fun r => ?_) ?_
    · simp only [mulVec, dotProduct]
      exact ContMDiffAt.sum fun s _ => ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.contMDiffAt).comp
        y (((B.contMDiffOn_coord i C.index r s).contMDiffAt
          (((S.isOpen_baseSet i).inter (S.isOpen_baseSet C.index)).mem_nhds
            ⟨hy, OrthonormalChart.mem_baseSet_of_mem_pointSet hO⟩)).prodMk_space
          (contMDiffAt_pi_space.1 hw s))
    · filter_upwards [hn] with v hv
      rw [UnitaryConnection.coordIn, putSection, Set.indicator_of_mem hv.2, mulVec_mulVec,
        B.coord_mul _ _ _ _ ⟨⟨hv.1, S.mem_baseSet_at v⟩,
          OrthonormalChart.mem_baseSet_of_mem_pointSet hv.2⟩]
  · have hK : IsClosed (C.point '' tsupport f) :=
      (hs.image_of_continuousOn (OrthonormalChart.continuousOn_point.mono hU)).isClosed
    refine (contMDiffAt_const (c := (0 : κ → ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hK.isOpen_compl.mem_nhds fun ⟨z, hz, e⟩ =>
      hO (e ▸ OrthonormalChart.point_mem_pointSet (hU hz))] with v hv
    simp [UnitaryConnection.coordIn, Gc.putSection_eq_zero x hv]

variable [MeasurableSpace M] [BorelSpace M] {Sp : Type*} [NormedAddCommGroup Sp]
  [InnerProductSpace ℝ Sp] {emb : Sp →ₗ[ℝ] M → κ → ℂ} {T : Module.End ℝ Sp}

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- The readings of a space of sections in the gauged chart about `x`. -/
def sectionRead (emb : Sp →ₗ[ℝ] M → κ → ℂ) :
    Sp →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℂ κ where
  toFun s := Gc.reading x (emb s)
  map_add' s t := funext fun z => by
    simp [reading, UnitaryConnection.coordIn, mulVec_add]
  map_smul' r s := funext fun z => by
    simp [reading, UnitaryConnection.coordIn, mulVec_smul]

variable (hS : IsSectionSpace B emb T)
include hS

omit [T2Space M] in
/-- An element whose section vanishes outside a compact part of the chart has as products the
integrals against its reading. -/
theorem isPut_of_eqOn {s : Sp} {L : Set (EuclideanSpace ℝ (Fin 4))} (hL : IsCompact L)
    (hLC : L ⊆ (Gc.chart x).domain) (h0 : ∀ y, y ∉ (Gc.chart x).point '' L → emb s y = 0)
    (hf0 : ∀ z ∉ L, f z = 0) (heq : EqOn (Gc.reading x (emb s)) f (Gc.chart x).domain) :
    IsPut (Gc.sectionRead x emb) (Gc.chart x).volumeElement volume f s := fun t => by
  rw [hS.inner_eq, OrthonormalChart.integral_volumeMeasure_eq hL hLC
    (continuous_pairing (hS.mem t) (hS.mem s)) fun y hy => by simp [pairing, h0 y hy]]
  refine (setIntegral_congr_fun hL.measurableSet fun z hz => ?_).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero (s := L) fun z hz => by simp [hf0 z hz])
  rw [Gc.pairing_point x _ _ (hLC hz), heq (hLC hz)]
  rfl

/-- **The gauged chart reads the operator in its data.** -/
theorem isSmoothReading_sectionRead :
    IsSmoothReading T (Gc.sectionRead x emb) (Gc.frame x)
      (fun a => SpincFour.matrixOp (c a)) (Gc.chart x).volumeElement volume where
  continuousOn_read s := (Gc.contDiffOn_reading x (hS.mem s)).continuousOn
  continuousOn_density := OrthonormalChart.continuousOn_volumeElement
  density_pos _ hz := OrthonormalChart.volumeElement_pos hz
  exists_put f hf hs hU := by
    obtain ⟨s, he⟩ := hS.exists_eq _ (Gc.putSection_mem x hf hs hU)
    have heq : EqOn (Gc.reading x (emb s)) f (Gc.chart x).domain := fun z hz =>
      he ▸ Gc.reading_putSection x f hz
    exact ⟨s, Gc.isPut_of_eqOn x hS hs hU (fun y hy => he ▸ Gc.putSection_eq_zero x hy)
      (fun z hz => image_eq_zero_of_notMem_tsupport hz) heq, heq⟩
  map_put f s hf hs hU hput := by
    obtain ⟨s', he⟩ := hS.exists_eq _ (Gc.putSection_mem x hf hs hU)
    have heq : EqOn (Gc.reading x (emb s')) f (Gc.chart x).domain := fun z hz =>
      he ▸ Gc.reading_putSection x f hz
    obtain rfl : s = s' := hput.unique (Gc.isPut_of_eqOn x hS hs hU
      (fun y hy => he ▸ Gc.putSection_eq_zero x hy)
      (fun z hz => image_eq_zero_of_notMem_tsupport hz) heq)
    refine Gc.isPut_of_eqOn x hS hs hU (fun y hy => ?_) (fun z hz => ?_) fun z hz => ?_
    · rw [hS.map_eq]
      refine dirac_eq_zero_of_eventuallyEq ?_
      filter_upwards [(hs.image_of_continuousOn
        (OrthonormalChart.continuousOn_point.mono hU)).isClosed.isOpen_compl.mem_nhds hy] with v hv
      exact he ▸ Gc.putSection_eq_zero x hv
    · have h : f =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 hz
      rw [DiracFrame.dirac_congr _ (φ := fun _ => 0) h]
      simp [DiracFrame.dirac, DiracFrame.nabla, DiracFrame.dv]
    · rw [hS.map_eq, ← Gc.dirac_frame_reading x (hS.mem s) hz]
      refine DiracFrame.dirac_congr _ ?_
      filter_upwards [(Gc.chart x).isOpen.mem_nhds hz] with w hw
      exact heq hw
  isDiracFrame := Gc.isDiracFrame_frame x
  contDiffOn_vec := Gc.contDiffOn_frame_vec x
  contDiffOn_coeff := Gc.contDiffOn_frame_coeff x
  contDiffOn_conn := Gc.contDiffOn_frame_conn x
  cliff_eq a z hz := Gc.cliff_frame x hz a
  map_frameMap z hz := by
    rw [Gc.map_frameMap x hz, OrthonormalChart.volumeElement, Gc.center_eq x]

end GaugedCharts

end Manifold.SpincStructureFour
