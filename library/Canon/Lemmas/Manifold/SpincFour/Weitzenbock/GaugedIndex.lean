/-
The local index formula for a graded Dirac bundle with gauged charts.
-/
import Canon.Lemmas.Manifold.Diagonalisation.SelfDual.Volume
import Canon.Lemmas.Manifold.RefinedIntegral
import Canon.Lemmas.Manifold.SpincFour.DiracBundleGraded
import Canon.Lemmas.Manifold.SpincFour.Weitzenbock.GaugedPut
import Canon.Lemmas.Riemannian.Weitzenbock.LocalIndex
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.PartitionOfUnity

/-!
# The index of a graded Dirac bundle as an integral over gauged charts

The sections of a Dirac bundle over the cover of a spin-c structure with their `L²` product are a
space of sections in the sense of the gauged readings.  With continuous weights adding up to one
and supported in gauged charts, the index of the positive half of a graded Dirac operator is the
sum of the weighted integrals of the index density; such sums are integrals over the manifold of
functions that agree with the densities in the charts.

## Main definitions

* `Manifold.SpincStructureFour.bundleEmb`: the elements of the `L²` space as sections.
* `Manifold.SpincStructureFour.IsChartWeights`, `OrthonormalChart.weightIntegral`.

## Main results

* `GaugedCharts.exists_isChartWeights`.
* `IsChartWeights.sum_weightIntegral`.
* `GaugedCharts.index_eq_sum_weightIntegral`.
-/

open Bundle Matrix Module Set Filter MeasureTheory Riemannian.Weitzenbock
open scoped Manifold ContDiff Matrix Topology

noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxSynthPendingDepth 3

namespace Manifold.SpincStructureFour

/-- Euclidean four-space. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ E4 (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The elements of the space of readings as sections of the bundle. -/
def bundleEmb (B : DiracBundle g S.frameCover κ) :
    (bundleCharts B).SmoothSection →ₗ[ℝ] M → κ → ℂ :=
  B.sections.subtype.restrictScalars ℝ ∘ₗ (sectionsEquiv B).symm.toLinearMap

/-- Continuous weights adding up to one, each supported in the chart at its index. -/
structure IsChartWeights (C : M → OrthonormalChart S) (t : Finset M) (ρ : M → M → ℝ) : Prop where
  /-- They are continuous. -/
  continuous : ∀ x ∈ t, Continuous (ρ x)
  /-- They are not negative. -/
  nonneg : ∀ x ∈ t, ∀ y, 0 ≤ ρ x y
  /-- They are supported in the charts. -/
  tsupport_subset : ∀ x ∈ t, tsupport (ρ x) ⊆ (C x).pointSet
  /-- They add up to one. -/
  sum_eq : ∀ y, ∑ x ∈ t, ρ x y = 1

/-- The integral in a chart of a function of the coordinates times a weight on the manifold and
the volume element. -/
def OrthonormalChart.weightIntegral (C : OrthonormalChart S) (ρ : M → ℝ) (δ : E4 → ℝ) : ℝ :=
  ∫ z in chartAt E4 C.center '' tsupport ρ, ρ (C.point z) * C.volumeElement z * δ z

/-- The coordinates of the support of a weight are a compact set of the chart. -/
theorem OrthonormalChart.isCompact_image_tsupport [CompactSpace M] (C : OrthonormalChart S)
    {ρ : M → ℝ} (hρ : tsupport ρ ⊆ C.pointSet) :
    IsCompact (chartAt E4 C.center '' tsupport ρ) ∧ chartAt E4 C.center '' tsupport ρ ⊆ C.domain ∧
      ∀ y, y ∉ C.point '' (chartAt E4 C.center '' tsupport ρ) → ρ y = 0 :=
  ⟨(isClosed_tsupport ρ).isCompact.image_of_continuousOn
      ((chartAt E4 C.center).continuousOn.mono fun _ hy => (hρ hy).1),
    Set.image_subset_iff.2 fun _ hy => (hρ hy).2,
    fun y hy => by_contra fun h0 => hy
      ⟨_, ⟨y, subset_tsupport _ h0, rfl⟩, OrthonormalChart.point_chartAt (hρ (subset_tsupport _ h0))⟩⟩

/-- Weighted integrals are linear in the function. -/
theorem OrthonormalChart.weightIntegral_smul_add [CompactSpace M] (C : OrthonormalChart S)
    {ρ : M → ℝ} (hρc : Continuous ρ) (hρ : tsupport ρ ⊆ C.pointSet) (r : ℝ) {δ δ' : E4 → ℝ}
    (hδ : ContinuousOn δ C.domain) (hδ' : ContinuousOn δ' C.domain) :
    r * C.weightIntegral ρ δ + C.weightIntegral ρ δ' =
      C.weightIntegral ρ fun z => r * δ z + δ' z := by
  obtain ⟨hK, hKC, -⟩ := C.isCompact_image_tsupport hρ
  have hint : ∀ {f : E4 → ℝ}, ContinuousOn f C.domain →
      IntegrableOn (fun z => ρ (C.point z) * C.volumeElement z * f z)
        (chartAt E4 C.center '' tsupport ρ) := fun hf =>
    ((((hρc.comp_continuousOn OrthonormalChart.continuousOn_point).mul
      OrthonormalChart.continuousOn_volumeElement).mul hf).mono hKC).integrableOn_compact hK
  simp only [OrthonormalChart.weightIntegral]
  rw [← integral_const_mul, ← integral_add ((hint hδ).const_mul r) (hint hδ')]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  ring

variable [MeasurableSpace M] [BorelSpace M]

/-- The integral of a weighted continuous function is its weighted integral in the chart. -/
theorem OrthonormalChart.integral_eq_weightIntegral [CompactSpace M] (C : OrthonormalChart S)
    {ρ f : M → ℝ} (hρc : Continuous ρ) (hρ : tsupport ρ ⊆ C.pointSet) (hf : Continuous f) :
    ∫ y, ρ y * f y ∂Riemannian.volumeMeasure g = C.weightIntegral ρ (f ∘ C.point) := by
  obtain ⟨hK, hKC, h0⟩ := C.isCompact_image_tsupport hρ
  refine (OrthonormalChart.integral_volumeMeasure_eq hK hKC
    (show Continuous fun y => ρ y * f y from hρc.mul hf)
    fun y hy => by rw [h0 y hy, zero_mul]).trans ?_
  refine setIntegral_congr_fun hK.measurableSet fun z _ => ?_
  simp only [Function.comp_apply]
  ring

variable [T2Space M] [CompactSpace M]

/-- **Weighted integrals of functions agreeing with one on the manifold add up to its
integral.** -/
theorem IsChartWeights.sum_weightIntegral {C : M → OrthonormalChart S} {t : Finset M}
    {ρ : M → M → ℝ} (h : IsChartWeights C t ρ) {f : M → ℝ} (hf : Continuous f)
    {δ : M → E4 → ℝ} (hδ : ∀ x ∈ t, ∀ z ∈ (C x).domain, δ x z = f ((C x).point z)) :
    ∑ x ∈ t, (C x).weightIntegral (ρ x) (δ x) = ∫ y, f y ∂Riemannian.volumeMeasure g := by
  have hsum : ∫ y, f y ∂Riemannian.volumeMeasure g =
      ∑ x ∈ t, ∫ y, ρ x y * f y ∂Riemannian.volumeMeasure g := by
    rw [← integral_finsetSum _ fun x hx => Riemannian.Global.integrable_of_continuous g
      (f := fun y => ρ x y * f y) ((h.continuous x hx).mul hf)]
    exact integral_congr_ae (ae_of_all _ fun y => by simp [← Finset.sum_mul, h.sum_eq])
  rw [hsum]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨hK, hKC, -⟩ := (C x).isCompact_image_tsupport (h.tsupport_subset x hx)
  rw [(C x).integral_eq_weightIntegral (h.continuous x hx) (h.tsupport_subset x hx) hf]
  exact setIntegral_congr_fun hK.measurableSet fun z hz => by
    simp only [hδ x hx z (hKC hz), Function.comp_apply]

/-- **The `L²` space of readings is a space of sections with the Dirac operator.** -/
theorem isSectionSpace_bundleEmb (B : DiracBundle g S.frameCover κ) :
    letI := (bundleCharts B).normedAddCommGroup (volume : Measure E4)
    letI := (bundleCharts B).innerProductSpace (volume : Measure E4)
    IsSectionSpace B (bundleEmb B) (diracEnd B) := by
  let _ := (bundleCharts B).normedAddCommGroup (volume : Measure E4)
  let _ := (bundleCharts B).innerProductSpace (volume : Measure E4)
  refine ⟨fun s => ((sectionsEquiv B).symm s).2, fun ψ hψ => ⟨sectionsEquiv B ⟨ψ, hψ⟩, ?_⟩,
    fun s t => ?_, fun s => ?_⟩
  · exact congrArg Subtype.val ((sectionsEquiv B).symm_apply_apply ⟨ψ, hψ⟩)
  · have hc : Continuous (pairing (bundleEmb B s) (bundleEmb B t)) :=
      continuous_pairing ((sectionsEquiv B).symm s).2 ((sectionsEquiv B).symm t).2
    set D : M → ℝ := fun y => (formCharts g o).density y * pairing (bundleEmb B s) (bundleEmb B t) y
    have hD : IsContinuousDensity (𝓡 4) D := fun c => by
      refine ((((formCharts g o).contDiffOn_density c).continuousOn.comp
        (continuousOn_extChartAt (I := 𝓡 4) c) (extChartAt (𝓡 4) c).mapsTo).mul
          hc.continuousOn).congr fun y hy => ?_
      simp only [Function.comp_apply, Pi.mul_apply, (extChartAt (𝓡 4) c).left_inv hy, smul_eq_mul, D]
      ring
    have e : (bundleCharts B).innerDensity s.1 t.1 = fun y : S.Cover => D y.base :=
      funext fun y => by
        have hb : ∀ w : κ → ℂ, bundleCoord B y y w = WithLp.toLp 2 w := bundleCoord_self B y
        show _ * inner ℝ (bundleCoord B y y (s.1 y)) (bundleCoord B y y (t.1 y)) = _
        rw [hb, hb]
        rfl
    show (bundleCharts B).sectionInner volume s.1 t.1 = _
    rw [DiracSystem.SectionCharts.sectionInner, e, Refined.sum_chartIntegral volume hD,
      ← sum_chartIntegral_density_eq_integral (o := o) hc]
  · obtain ⟨ψ, rfl⟩ := (sectionsEquiv B).surjective s
    rfl

namespace GaugedCharts

variable {B : DiracBundle g S.frameCover κ} {c : Fin 4 → Matrix κ κ ℂ}

omit [MeasurableSpace M] [BorelSpace M] in
/-- Gauged charts have weights. -/
theorem exists_isChartWeights (Gc : GaugedCharts B c) :
    ∃ (t : Finset M) (ρ : M → M → ℝ), IsChartWeights Gc.chart t ρ := by
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun x => (Gc.chart x).pointSet) (fun _ => OrthonormalChart.isOpen_pointSet) fun y _ => by
      refine Set.mem_iUnion.2 ⟨y, ?_⟩
      rw [OrthonormalChart.pointSet, Gc.center_eq]
      exact ⟨mem_chart_source E4 y, Gc.mem_domain y⟩
  have hfin := f.locallyFinite.finite_nonempty_of_compact
  refine ⟨hfin.toFinset, fun x => f x, fun x _ => (f x).continuous, fun x _ => f.nonneg x,
    fun x _ => hf x, fun y => ?_⟩
  rw [← f.sum_eq_one (Set.mem_univ y)]
  exact (finsum_eq_sum_of_support_subset _ fun x hx => (Set.Finite.mem_toFinset hfin).2 ⟨y, hx⟩).symm

variable (Gc : GaugedCharts B c) {ε : Matrix κ κ ℂ} (h : B.IsGrading ε)
  (hcl : CliffordFour.IsCliffordFamily c) (hskew : ∀ a, (c a)ᴴ = -c a)
  (hv : ε = -CliffordFour.volume c)
  (hG : ∀ x, ∀ z ∈ (Gc.chart x).domain, Commute ε (Gc.gauge x z))
  {t : Finset M} {ρ : M → M → ℝ} (hw : IsChartWeights Gc.chart t ρ)
include hcl hskew hv hG hw

/-- **The index of the positive half is the sum of the weighted integrals of the index
density.** -/
theorem index_eq_sum_weightIntegral [Nonempty κ] :
    ((diracPlusHalf h).index : ℝ) = ∑ x ∈ t, (Gc.chart x).weightIntegral (ρ x)
      (frameDensity (SpincFour.matrixOp ε) (fun a => SpincFour.matrixOp (c a)) (Gc.frame x)) := by
  let _ := (bundleCharts B).normedAddCommGroup (volume : Measure E4)
  let _ := (bundleCharts B).innerProductSpace (volume : Measure E4)
  let _ := complexNormedAddCommGroup B (volume : Measure E4)
  let _ := complexInnerProductSpace B (volume : Measure E4)
  have hS := isSectionSpace_bundleEmb B
  have hgr := isGradedOperator_diracEnd h (volume : Measure E4)
  set γ := fun a => SpincFour.matrixOp (c a)
  have hat : IsReadingAtlas (J := t) (diracEnd B : End ℝ (bundleCharts B).SmoothSection)
      (fun x => Gc.sectionRead (x : M) (bundleEmb B)) (fun x => Gc.frame (x : M)) γ
      (fun x => (Gc.chart (x : M)).volumeElement)
      (fun x => ρ x ∘ (Gc.chart (x : M)).point)
      (fun x => chartAt E4 (Gc.chart (x : M)).center '' tsupport (ρ x)) volume :=
    { chart := fun x => Gc.isSmoothReading_sectionRead x hS
      isCompact := fun x => ((Gc.chart (x : M)).isCompact_image_tsupport
        (hw.tsupport_subset x x.2)).1
      subset := fun x => ((Gc.chart (x : M)).isCompact_image_tsupport
        (hw.tsupport_subset x x.2)).2.1
      continuousOn_weight := fun x => ((hw.continuous x x.2).comp_continuousOn
        OrthonormalChart.continuousOn_point).mono
          ((Gc.chart (x : M)).isCompact_image_tsupport (hw.tsupport_subset x x.2)).2.1
      weight_nonneg := fun x y _ => hw.nonneg x x.2 _
      norm_sq := fun s => by
        rw [← real_inner_self_eq_norm_sq, hS.inner_eq,
          ← hw.sum_weightIntegral (continuous_pairing (hS.mem s) (hS.mem s))
            (δ := fun x z => ‖Gc.sectionRead x (bundleEmb B) s z‖ ^ 2) fun x _ z hz => by
              rw [Gc.pairing_point x _ _ hz, real_inner_self_eq_norm_sq]
              rfl]
        exact (Finset.sum_coe_sort t _).symm }
  have hop : IsClifford γ := fun a b => by
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, ← map_mul, hcl.sq, map_neg, map_one]
      module
    · rw [if_neg hab, zero_smul, ← map_mul, ← map_mul, hcl.anticomm hab, map_neg, neg_add_cancel]
  have hεγ : ∀ a, SpincFour.matrixOp ε * γ a = -(γ a * SpincFour.matrixOp ε) := fun a => by
    have e := hcl.mul_word a [0, 1, 2, 3]
    rw [show CliffordFour.word c [0, 1, 2, 3] = CliffordFour.volume c by
        simp [CliffordFour.volume, CliffordFour.word],
      show ([0, 1, 2, 3] : List (Fin 4)).countP (fun d => d != a) = 3 by fin_cases a <;> rfl] at e
    rw [← map_mul, ← map_mul, ← map_neg]
    refine congrArg _ ?_
    rw [hv, Matrix.neg_mul, Matrix.mul_neg, neg_neg, e]
    simp [pow_succ]
  have hεc : ∀ X, (∀ a, Commute X (γ a)) → Commute (SpincFour.matrixOp ε) X := fun X hX => by
    rw [hv, map_neg, CliffordFour.volume, map_mul, map_mul, map_mul]
    exact (((hX 0).mul_right ((hX 1).mul_right ((hX 2).mul_right (hX 3)))).symm).neg_left
  have hε : ∀ x, ∀ z ∈ (Gc.chart x).domain, ∀ ψ : M → κ → ℂ,
      SpincFour.matrixOp ε (Gc.reading x ψ z) = Gc.reading x (fun y => ε *ᵥ ψ y) z :=
    fun x z hz ψ => Gc.matrixOp_reading x h.commute_coord hz
      (show ε * (Gc.gauge x z)ᴴ = (Gc.gauge x z)ᴴ * ε by
        simpa [conjTranspose_mul, h.conjTranspose_eq] using
          (congrArg conjTranspose (hG x z hz).eq).symm) ψ
  obtain ⟨-, -, hind⟩ := hat.finrank_ker_sub_eq_sum_integral finrank_euclideanSpace_fin hop
    (fun a u v => SpincFour.inner_matrixOp_of_skew (hskew a) u v) hgr
    (regularOperator_diracEnd B volume) hεγ hεc
    (fun x a z hz => by
      refine (hε x z hz _).trans ?_
      exact congrArg (fun ψ : M → κ → ℂ => Gc.reading x ψ z)
        (congrArg Subtype.val ((mem_plusHalf h).1 a.2)))
    (fun x b z hz => by
      refine (hε x z hz _).trans ?_
      rw [show (fun y => ε *ᵥ bundleEmb B (inclMinus h b) y) = -bundleEmb B (inclMinus h b) from
        congrArg Subtype.val ((mem_minusHalf h).1 b.2)]
      exact congrFun (map_neg (Gc.sectionRead (x : M) (bundleEmb B)) (inclMinus h b)) z)
  rw [(index_diracPlusHalf h).2.2, HeatTrace.ker_adjoint_comp hgr.adjoint,
    HeatTrace.ker_comp_adjoint hgr.adjoint]
  push_cast
  refine hind.trans ?_
  exact Finset.sum_coe_sort t fun x => (Gc.chart x).weightIntegral (ρ x)
    (frameDensity (SpincFour.matrixOp ε) γ (Gc.frame x))

end GaugedCharts

end Manifold.SpincStructureFour
