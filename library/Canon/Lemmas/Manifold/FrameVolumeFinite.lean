/-
Finiteness of the volume of a frame near every point, and the pairing of test functions with
square integrable functions.
-/
import Canon.Lemmas.Manifold.ChartVolumeOverlap
import Canon.Manifold.FrameCalculus
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# The volume of a frame is locally finite

For a continuous frame `e` of the tangent bundle of a manifold, the volume measure
`Manifold.frameVolume e` is finite near every point
(`Manifold.isLocallyFiniteMeasure_frameVolume`): in a chart its density is the inverse of the
absolute value of a determinant which is continuous and does not vanish.  Hence the derivative of
a continuously differentiable function with compact support along a frame field, times a square
integrable function, is integrable (`Manifold.integrable_frameDeriv_mul`), so that the integrals
in the definition of weak derivatives and of weakly closed forms always exist.
-/

open scoped Manifold ContDiff ENNReal
open MeasureTheory Module Set Bundle

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [Fintype ι] in
/-- The coordinates of a continuous vector field in the preferred chart at `x₀` depend
continuously on the point, in the domain of the chart. -/
theorem continuousOn_tangentCoordChange_apply {v : (x : M) → TangentSpace I x}
    (hv : Continuous fun x => (⟨x, v x⟩ : TangentBundle I M)) (x₀ : M) :
    ContinuousOn (fun x => tangentCoordChange I x x₀ x (v x)) (chartAt H x₀).source := by
  have h1 : ContinuousOn (fun x => (trivializationAt E (TangentSpace I) x₀
      (⟨x, v x⟩ : TangentBundle I M)).2) (chartAt H x₀).source := by
    refine continuous_snd.comp_continuousOn
      ((trivializationAt E (TangentSpace I) x₀).continuousOn.comp hv.continuousOn ?_)
    intro x hx
    exact hx
  exact h1

/-- The volume in the chart at `x₀` of an open set `W` on which the density is at most `C` is at
most `C` times the Lebesgue measure of the image of `W` in the chart. -/
theorem chartVolume_le_mul (e : ι → (x : M) → TangentSpace I x) (x₀ : M) {W : Set M}
    (hW : IsOpen W) {C : ℝ≥0∞}
    (hC : ∀ y ∈ (extChartAt I x₀).symm ⁻¹' W ∩ (extChartAt I x₀).target,
      ((finBasis ℝ E).addHaar (parallelepiped fun i =>
        tangentCoordChange I ((extChartAt I x₀).symm y) x₀ ((extChartAt I x₀).symm y)
          (e i ((extChartAt I x₀).symm y))))⁻¹ ≤ C) :
    chartVolume e x₀ W ≤
      C * (finBasis ℝ E).addHaar ((extChartAt I x₀).symm ⁻¹' W ∩ (extChartAt I x₀).target) := by
  have hT := measurableSet_extChartAt_target I x₀
  obtain ⟨O, hO, hOeq⟩ := continuousOn_iff'.1 (continuousOn_extChartAt_symm (I := I) x₀) W hW
  have hS : MeasurableSet ((extChartAt I x₀).symm ⁻¹' W ∩ (extChartAt I x₀).target) := by
    rw [hOeq]
    exact hO.measurableSet.inter hT
  have hae : AEMeasurable (extChartAt I x₀).symm
      ((((finBasis ℝ E).addHaar).restrict (extChartAt I x₀).target).withDensity fun y =>
        ((finBasis ℝ E).addHaar (parallelepiped fun i =>
          tangentCoordChange I ((extChartAt I x₀).symm y) x₀ ((extChartAt I x₀).symm y)
            (e i ((extChartAt I x₀).symm y))))⁻¹) :=
    ((continuousOn_extChartAt_symm (I := I) x₀).aemeasurable hT).mono_ac
      (withDensity_absolutelyContinuous _ _)
  unfold chartVolume
  rw [Measure.map_apply_of_aemeasurable hae hW.measurableSet, withDensity_apply',
    Measure.restrict_restrict' hT]
  calc ∫⁻ y in (extChartAt I x₀).symm ⁻¹' W ∩ (extChartAt I x₀).target,
        ((finBasis ℝ E).addHaar (parallelepiped fun i =>
          tangentCoordChange I ((extChartAt I x₀).symm y) x₀ ((extChartAt I x₀).symm y)
            (e i ((extChartAt I x₀).symm y))))⁻¹ ∂(finBasis ℝ E).addHaar
      ≤ ∫⁻ _ in (extChartAt I x₀).symm ⁻¹' W ∩ (extChartAt I x₀).target, C
          ∂(finBasis ℝ E).addHaar := setLIntegral_mono' hS hC
    _ = C * (finBasis ℝ E).addHaar
          ((extChartAt I x₀).symm ⁻¹' W ∩ (extChartAt I x₀).target) := by
        rw [setLIntegral_const]

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M] in
/-- The measure of the parallelepiped spanned by a family of vectors is the absolute value of
the determinant of the family in a basis times the measure of the parallelepiped of the basis,
for every Haar measure. -/
theorem addHaar_parallelepiped_eq_mul [DecidableEq ι] (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Basis ι ℝ E) (v : ι → E) :
    μ (parallelepiped v) = ENNReal.ofReal |b.det v| * μ (parallelepiped b) := by
  have A : parallelepiped v = b.constr ℕ v '' parallelepiped b := by
    rw [image_parallelepiped]
    exact congr_arg _ <| funext fun i => (b.constr_basis ℕ v i).symm
  rw [A, Measure.addHaar_image_linearMap, ← LinearMap.det_toMatrix b,
    ← Basis.toMatrix_eq_toMatrix_constr, Basis.det_apply]

/-- **The volume of a frame is finite near every point.**  Every point of a manifold with a
continuous frame has an open neighbourhood of finite volume: in a chart the density of the volume
is the inverse of the absolute value of a determinant which is continuous and does not vanish. -/
theorem exists_isOpen_frameVolume_lt_top {n : WithTop ℕ∞} (he : IsLocalFrameOn I E n e univ)
    (x₀ : M) : ∃ W : Set M, IsOpen W ∧ x₀ ∈ W ∧ frameVolume e W < ⊤ := by
  classical
  let b : Basis ι ℝ E := he.toBasisAt (mem_univ x₀)
  have hb : ∀ i, b i = e i x₀ := fun i => he.toBasisAt_coe (mem_univ x₀) i
  have hcont : ∀ i, Continuous fun x => (⟨x, e i x⟩ : TangentBundle I M) :=
    fun i => continuousOn_univ.1 (he.contMDiffOn i).continuousOn
  let g : M → ℝ := fun x => b.det fun i => tangentCoordChange I x x₀ x (e i x)
  have hdet : Continuous fun v : ι → E => b.det v := by
    simp only [Basis.det_apply]
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    exact ((b.coord i).continuous_of_finiteDimensional).comp (continuous_apply j)
  have hgc : ContinuousOn g (chartAt H x₀).source :=
    hdet.comp_continuousOn
      (continuousOn_pi.2 fun i => continuousOn_tangentCoordChange_apply (hcont i) x₀)
  have hg0 : g x₀ = 1 := by
    have h1 : (fun i => tangentCoordChange I x₀ x₀ x₀ (e i x₀)) = b := by
      funext i
      exact (tangentCoordChange_self (I := I) (x := x₀) (z := x₀) (v := (show E from e i x₀))
        (mem_extChartAt_source x₀)).trans (hb i).symm
    change b.det (fun i => tangentCoordChange I x₀ x₀ x₀ (e i x₀)) = 1
    rw [h1, Basis.det_self]
  have hfc : ContinuousOn (fun x => (g x, extChartAt I x₀ x)) (chartAt H x₀).source := by
    refine hgc.prodMk ?_
    have h2 := continuousOn_extChartAt (I := I) x₀
    rwa [extChartAt_source] at h2
  let W : Set M := (chartAt H x₀).source ∩
    (fun x => (g x, extChartAt I x₀ x)) ⁻¹' (Ioi (1 / 2) ×ˢ Metric.ball (extChartAt I x₀ x₀) 1)
  have hW : IsOpen W :=
    hfc.isOpen_inter_preimage (chartAt H x₀).open_source (isOpen_Ioi.prod Metric.isOpen_ball)
  have hx₀ : x₀ ∈ W := by
    refine ⟨mem_chart_source H x₀, ?_, Metric.mem_ball_self one_pos⟩
    change (1 / 2 : ℝ) < g x₀
    rw [hg0]
    norm_num
  refine ⟨W, hW, hx₀, ?_⟩
  set μ := (finBasis ℝ E).addHaar with hμ
  have hP0 : μ (parallelepiped b) ≠ 0 := by
    rw [← Basis.coe_parallelepiped]
    exact (Measure.measure_pos_of_nonempty_interior μ b.parallelepiped.interior_nonempty).ne'
  have hC0 : ENNReal.ofReal (1 / 2) * μ (parallelepiped b) ≠ 0 :=
    mul_ne_zero (by norm_num) hP0
  have hvol : frameVolume e W = chartVolume e x₀ W := by
    rw [← frameVolume_restrict_chartAt_source e x₀, Measure.restrict_apply hW.measurableSet,
      inter_eq_left.2 inter_subset_left]
  rw [hvol]
  refine (chartVolume_le_mul e x₀ hW (C := (ENNReal.ofReal (1 / 2) * μ (parallelepiped b))⁻¹)
    ?_).trans_lt (ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hC0)) ?_)
  · rintro y ⟨hyW, hyT⟩
    have h3 : (1 / 2 : ℝ) < g ((extChartAt I x₀).symm y) := hyW.2.1
    rw [ENNReal.inv_le_inv]
    change _ ≤ μ (parallelepiped fun i => tangentCoordChange I ((extChartAt I x₀).symm y) x₀
      ((extChartAt I x₀).symm y) (e i ((extChartAt I x₀).symm y)))
    rw [addHaar_parallelepiped_eq_mul μ b fun i =>
      tangentCoordChange I ((extChartAt I x₀).symm y) x₀
        ((extChartAt I x₀).symm y) (e i ((extChartAt I x₀).symm y))]
    gcongr
    exact h3.le.trans (le_abs_self _)
  · refine (measure_mono ?_).trans_lt
      (measure_ball_lt_top (μ := μ) (x := extChartAt I x₀ x₀) (r := 1))
    rintro y ⟨hyW, hyT⟩
    have h4 : extChartAt I x₀ ((extChartAt I x₀).symm y) ∈ Metric.ball (extChartAt I x₀ x₀) 1 :=
      hyW.2.2
    rwa [(extChartAt I x₀).right_inv hyT] at h4

/-- The volume of a continuous frame is a locally finite measure. -/
theorem isLocallyFiniteMeasure_frameVolume {n : WithTop ℕ∞} (he : IsLocalFrameOn I E n e univ) :
    IsLocallyFiniteMeasure (frameVolume e) :=
  ⟨fun x => by
    obtain ⟨W, hW, hx, hfin⟩ := exists_isOpen_frameVolume_lt_top he x
    exact ⟨W, hW.mem_nhds hx, hfin⟩⟩

section FrameDeriv

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [Fintype ι] in
/-- The derivative of a continuously differentiable function along a continuous vector field is
a continuous function. -/
theorem continuous_frameDeriv {i : ι}
    (hei : Continuous fun x => (⟨x, e i x⟩ : TangentBundle I M)) {w : M → V} {m : WithTop ℕ∞}
    (hw : ContMDiff I 𝓘(ℝ, V) m w) (hm : 1 ≤ m) : Continuous (frameDeriv e i w) := by
  have h1 : Continuous fun x => tangentMap I 𝓘(ℝ, V) w (⟨x, e i x⟩ : TangentBundle I M) :=
    (hw.continuous_tangentMap hm).comp hei
  have h2 : Continuous fun x => (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V)
      (tangentMap I 𝓘(ℝ, V) w (⟨x, e i x⟩ : TangentBundle I M))).2 :=
    continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V)).continuous.comp h1)
  exact h2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [Fintype ι] [IsManifold I ∞ M] in
/-- The derivative along a vector field of a function with compact support has compact
support. -/
theorem hasCompactSupport_frameDeriv (e : ι → (x : M) → TangentSpace I x) (i : ι) {w : M → V}
    (hcs : HasCompactSupport w) : HasCompactSupport (frameDeriv e i w) := by
  refine hcs.mono' fun x hx => ?_
  by_contra hxn
  have h0 : w =ᶠ[nhds x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hxn
  refine hx ?_
  unfold frameDeriv
  rw [h0.mfderiv_eq, mfderiv_const]
  rfl

/-- **Test functions pair with square integrable functions.**  On a manifold with a continuous
frame, the derivative along a frame field of a continuously differentiable function with compact
support, times a square integrable function, is integrable for the volume of the frame: the
derivative is continuous with compact support and the volume is finite on compact sets. -/
theorem integrable_frameDeriv_mul {n : WithTop ℕ∞} (he : IsLocalFrameOn I E n e univ) (i : ι)
    {w : M → ℝ} {m : WithTop ℕ∞} (hw : ContMDiff I 𝓘(ℝ) m w) (hm : 1 ≤ m)
    (hcs : HasCompactSupport w) {f : M → ℝ} (hf : MemLp f 2 (frameVolume e)) :
    Integrable (fun x => frameDeriv e i w x * f x) (frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hg : MemLp (frameDeriv e i w) 2 (frameVolume e) :=
    (continuous_frameDeriv (continuousOn_univ.1 (he.contMDiffOn i).continuousOn) hw
      hm).memLp_of_hasCompactSupport (hasCompactSupport_frameDeriv e i hcs)
  exact hg.integrable_mul hf

/-- The sum over the frame of the derivatives of a test function times square integrable
functions is integrable for the volume of the frame. -/
theorem integrable_sum_frameDeriv_mul {n : WithTop ℕ∞} (he : IsLocalFrameOn I E n e univ)
    {w : M → ℝ} {m : WithTop ℕ∞} (hw : ContMDiff I 𝓘(ℝ) m w) (hm : 1 ≤ m)
    (hcs : HasCompactSupport w) {f : ι → M → ℝ} (hf : ∀ i, MemLp (f i) 2 (frameVolume e)) :
    Integrable (fun x => ∑ i, frameDeriv e i w x * f i x) (frameVolume e) :=
  integrable_finsetSum _ fun i _ => integrable_frameDeriv_mul he i hw hm hcs (hf i)

end FrameDeriv

end Manifold
