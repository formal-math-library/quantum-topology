/-
The area of a curve bounds the size of its images in the plane.
-/
import Canon.Geometry.SkeinCount.Curve
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.Integral.Basic
import Canon.Lemmas.Manifold.Integral.Continuity
import Canon.Lemmas.Manifold.Integral.Properties
import Canon.Manifold.Integral
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.PreVariation

/-!
# Area bounds the size of images

A map of a compact manifold to a space of the same dimension need not be injective, so the measure
of its image is not an integral of the Jacobian, but it is at most that integral.  The measures of
the images of the parts of the manifold form a subadditive set function, and its pre-variation, the
smallest measure above it, is at most the Jacobian in every chart.

## Main results

* `StatementNotions.CurveArea.addHaar_range_le_integral`: the image of a compact manifold in a space
  of the same dimension is at most as large as the integral of a form that bounds the Jacobian.
* `StatementNotions.CurveArea.volume_range_le_area`: the image of a curve under a function to the
  plane is at most as large as the area, up to a constant.
-/

open Set MeasureTheory Module
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace StatementNotions.CurveArea

section PreVariation

variable {X : Type*} [MeasurableSpace X] {ν : Set X → ℝ≥0∞} (hν : IsSigmaSubadditiveSetFun ν)
  (hν0 : ν ∅ = 0) {s : Set X}

/-- A subadditive set function is at most its pre-variation. -/
theorem le_preVariation (hs : MeasurableSet s) : ν s ≤ preVariation ν hν hν0 s := by
  rw [preVariation_apply, VectorMeasure.ennrealToMeasure_apply hs, ennrealPreVariation_apply]
  by_cases h : (⟨s, hs⟩ : Subtype MeasurableSet) = ⊥
  · rw [show s = ∅ from congrArg Subtype.val h, hν0]
    exact zero_le
  · refine le_of_eq_of_le ?_ (preVariation.sum_le ν hs (Finpartition.indiscrete h))
    simp

/-- The pre-variation of a set function is at most every measure above this function. -/
theorem preVariation_le {m : Measure X} (hs : MeasurableSet s)
    (h : ∀ A, MeasurableSet A → A ⊆ s → ν A ≤ m A) : preVariation ν hν hν0 s ≤ m s := by
  rw [preVariation_apply, VectorMeasure.ennrealToMeasure_apply hs, ennrealPreVariation_apply,
    preVariationFun_apply ν hs]
  refine iSup_le fun P => ?_
  calc ∑ p ∈ P.parts, ν p ≤ ∑ p ∈ P.parts, m p :=
        Finset.sum_le_sum fun p hp => h p p.2 (P.le hp)
    _ = m (⋃ p ∈ P.parts, p.1) := (measure_biUnion_finset (fun a ha b hb hab => by
        simpa [disjoint_iff, Subtype.ext_iff] using P.disjoint ha hb hab) fun p _ => p.2).symm
    _ ≤ m s := measure_mono (iUnion₂_subset fun p hp => P.le hp)

end PreVariation

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The derivative of a function on a manifold, read in the preferred chart at `c`. -/
theorem hasFDerivWithinAt_comp_extChartAt_symm {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : M → F} {x c : M} (hf : MDifferentiableAt I 𝓘(ℝ, F) f x)
    (hx : x ∈ (extChartAt I c).source) :
    HasFDerivWithinAt (f ∘ (extChartAt I c).symm)
      ((mfderiv I 𝓘(ℝ, F) f x : E →L[ℝ] F).comp (tangentCoordChange I c x x)) (range I)
      (extChartAt I c x) := by
  have h1 : HasFDerivWithinAt (f ∘ (extChartAt I x).symm) (mfderiv I 𝓘(ℝ, F) f x : E →L[ℝ] F)
      (range I) (extChartAt I x x) := hf.hasMFDerivAt.2
  have h2 := hasFDerivWithinAt_tangentCoordChange (I := I) (x := c) (y := x) (z := x)
    ⟨hx, mem_extChartAt_source (I := I) x⟩
  have hx' : (extChartAt I x ∘ (extChartAt I c).symm) (extChartAt I c x) = extChartAt I x x := by
    simp only [Function.comp_apply, (extChartAt I c).left_inv hx]
  rw [← hx'] at h1
  refine (h1.comp (extChartAt I c x) h2 fun y _ => ⟨chartAt H x ((extChartAt I c).symm y), rfl⟩)
    |>.congr_of_eventuallyEq ?_ ?_
  · have hev : ∀ᶠ y in 𝓝 (extChartAt I c x), (extChartAt I c).symm y ∈ (extChartAt I x).source :=
      (continuousAt_extChartAt_symm' hx).preimage_mem_nhds (by
        rw [(extChartAt I c).left_inv hx]
        exact extChartAt_source_mem_nhds x)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hev] with y hy
    simp only [Function.comp_apply, (extChartAt I x).left_inv hy]
  · simp only [Function.comp_apply, (extChartAt I c).left_inv hx,
      (extChartAt I x).left_inv (mem_extChartAt_source (I := I) x)]

/-- The size of the image of a part of a chart: a density that bounds the Jacobian of a map
between spaces of the same dimension bounds the measure of the image. -/
theorem measure_image_le_lintegral_chart [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {f : M → E} {A : Set M}
    (hf : ∀ x ∈ A, MDifferentiableAt I 𝓘(ℝ, E) f x) {D : M → ℝ}
    (hD : ∀ x ∈ A, |(mfderiv I 𝓘(ℝ, E) f x : E →L[ℝ] E).det| ≤ D x) (c : M)
    (hA : A ⊆ (extChartAt I c).source)
    (hm : MeasurableSet ((extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' A)) :
    μ (f '' A) ≤ ∫⁻ y in (extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' A,
      ENNReal.ofReal (Manifold.chartJac I c ((extChartAt I c).symm y) *
        D ((extChartAt I c).symm y)) ∂μ := by
  set φ := extChartAt I c
  have h1 : f '' A = (f ∘ φ.symm) '' (φ.target ∩ φ.symm ⁻¹' A) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨φ x, ⟨φ.map_source (hA hx), ?_⟩, ?_⟩
      · rwa [mem_preimage, φ.left_inv (hA hx)]
      · rw [Function.comp_apply, φ.left_inv (hA hx)]
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, hy.2, rfl⟩
  rw [h1]
  refine (addHaar_image_le_lintegral_abs_det_fderiv μ hm
    (f' := fun y => (mfderiv I 𝓘(ℝ, E) f (φ.symm y) : E →L[ℝ] E).comp
      (tangentCoordChange I c (φ.symm y) (φ.symm y))) fun y hy => ?_).trans
    (setLIntegral_mono' hm fun y hy => ENNReal.ofReal_le_ofReal ?_)
  · have h := hasFDerivWithinAt_comp_extChartAt_symm (c := c) (hf (φ.symm y) hy.2)
      (φ.map_target hy.1)
    rw [φ.right_inv hy.1] at h
    exact h.mono (inter_subset_left.trans (extChartAt_target_subset_range (I := I) c))
  · have h : ((show E →L[ℝ] E from mfderiv I 𝓘(ℝ, E) f (φ.symm y)).comp
        (tangentCoordChange I c (φ.symm y) (φ.symm y))).det =
        (show E →L[ℝ] E from mfderiv I 𝓘(ℝ, E) f (φ.symm y)).det *
          (tangentCoordChange I c (φ.symm y) (φ.symm y)).det := LinearMap.det_comp _ _
    refine (congrArg abs h).trans_le ?_
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hD _ hy.2) (abs_nonneg _)

/-- **The size of an image is at most the integral of a form which bounds the Jacobian.**  Let `f`
map a compact manifold to a space of the same dimension, with Jacobian at most the density of a
form of top degree.  Then the measure of the image is at most the integral of the form. -/
theorem addHaar_range_le_integral [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [T2Space M] [CompactSpace M] (o : Manifold.Orientation I M) {k : ℕ}
    {α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (hα : Manifold.ContinuousInCharts I α)
    (hk : k = finrank ℝ E) (b : Basis (Fin (finrank ℝ E)) ℝ E) {f : M → E}
    (hf : MDifferentiable I 𝓘(ℝ, E) f)
    (hfα : ∀ x, |(mfderiv I 𝓘(ℝ, E) f x : E →L[ℝ] E).det| ≤ Manifold.formDensity I o α hk b x) :
    b.addHaar (range f) ≤ ENNReal.ofReal (Manifold.integral I o α) := by
  classical
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  set μ := b.addHaar
  set D := Manifold.formDensity I o α hk b
  have hD0 : ∀ x, 0 ≤ D x := fun x => (abs_nonneg _).trans (hfα x)
  have hJ0 : ∀ c x : M, 0 ≤ Manifold.chartJac I c x := fun c x => abs_nonneg _
  have hDc : Manifold.IsContinuousDensity I D :=
    Manifold.isContinuousDensity_formDensity I o hα hk b
  have hDs : HasCompactSupport D :=
    Manifold.hasCompactSupport_formDensity I o isClosed_closure.isCompact hk b
  set ρ : M → M → ℝ := fun c => ⇑((Manifold.chartPartition I M).1 c)
  have hρc : ∀ c, Continuous (ρ c) := fun c => ((Manifold.chartPartition I M).1 c).2.continuous
  have hρ0 : ∀ c x, 0 ≤ ρ c x := fun c x => (Manifold.chartPartition I M).1.nonneg c x
  have hsub : ∀ c, tsupport (ρ c) ⊆ (extChartAt I c).source :=
    fun c => Manifold.chartPartition_isSubordinate I c
  have hfin : {c | (Function.support (ρ c)).Nonempty}.Finite :=
    (Manifold.chartPartition I M).1.locallyFinite.finite_nonempty_of_compact
  -- the integral is a finite sum of chart integrals
  have hint : Manifold.integral I o α =
      ∑ c ∈ hfin.toFinset, Manifold.chartIntegral I μ D c (ρ c) := by
    have h1 : Manifold.integral I o α =
        Manifold.chartSum I o α hk (finBasis ℝ E) (finBasis ℝ E).addHaar ρ id := by
      rw [Manifold.integral, dif_pos hk]
      rfl
    rw [h1, ← Manifold.chartSum_basis I o α hk (finBasis ℝ E) b,
      Manifold.chartSum_eq_finsum_chartIntegral]
    refine finsum_eq_sum_of_support_subset _ fun c hc => ?_
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    by_contra h0
    refine hc (Manifold.chartIntegral_eq_zero I μ D c (ρ c) fun x => Or.inl ?_)
    by_contra hx
    exact h0 ⟨x, hx⟩
  -- the measure on the manifold that is the supremum of the sums over partitions
  have hν : IsSigmaSubadditiveSetFun fun A : Set M => μ (f '' A) := fun s _ => by
    show μ (f '' ⋃ i, (s i).1) ≤ ∑' i, μ (f '' (s i).1)
    rw [image_iUnion]
    exact measure_iUnion_le _
  set κ := preVariation (fun A : Set M => μ (f '' A)) hν (by simp)
  have hκ : ∀ c, ∫⁻ x, ENNReal.ofReal (ρ c x) ∂κ ≤
      ENNReal.ofReal (Manifold.chartIntegral I μ D c (ρ c)) := fun c => by
    set φ := extChartAt I c
    have ht : MeasurableSet φ.target := Manifold.measurableSet_extChartAt_target I c
    have hφ : ContinuousOn φ.symm φ.target := continuousOn_extChartAt_symm c
    have hs : MeasurableSet φ.source := (isOpen_extChartAt_source c).measurableSet
    set J : E → ℝ≥0∞ := fun y =>
      ENNReal.ofReal (Manifold.chartJac I c (φ.symm y) * D (φ.symm y))
    have hJ : AEMeasurable J (μ.restrict φ.target) :=
      (((hDc c).comp hφ φ.mapsTo_symm).aemeasurable ht).ennreal_ofReal
    have hφm : AEMeasurable φ.symm ((μ.restrict φ.target).withDensity J) :=
      (hφ.aemeasurable ht).mono_ac (withDensity_absolutelyContinuous _ _)
    have hpre : ∀ A : Set M, MeasurableSet A → MeasurableSet (φ.target ∩ φ.symm ⁻¹' A) :=
      fun A hA => by
        have h := ht.subtype_image ((continuousOn_iff_continuous_domRestrict.1 hφ).measurable hA)
        rwa [domRestrict_eq, preimage_comp, Subtype.image_preimage_coe] at h
    set m := ((μ.restrict φ.target).withDensity J).map φ.symm
    have hle : κ.restrict φ.source ≤ m := by
      refine Measure.le_iff.2 fun A hA => ?_
      rw [Measure.restrict_apply hA]
      refine (preVariation_le hν _ (hA.inter hs) fun B hB hBs => ?_).trans
        (measure_mono inter_subset_left)
      calc μ (f '' B) ≤ ∫⁻ y in φ.target ∩ φ.symm ⁻¹' B, J y ∂μ :=
            measure_image_le_lintegral_chart μ (fun x _ => hf x) (fun x _ => hfα x) c
              (hBs.trans inter_subset_right) (hpre B hB)
        _ = (μ.restrict φ.target).withDensity J (φ.target ∩ φ.symm ⁻¹' B) := by
            rw [withDensity_apply _ (hpre B hB), Measure.restrict_restrict (hpre B hB),
              inter_eq_left.2 inter_subset_left]
        _ ≤ (μ.restrict φ.target).withDensity J (φ.symm ⁻¹' B) := measure_mono inter_subset_right
        _ = m B := (Measure.map_apply_of_aemeasurable hφm hB).symm
    calc ∫⁻ x, ENNReal.ofReal (ρ c x) ∂κ = ∫⁻ x in φ.source, ENNReal.ofReal (ρ c x) ∂κ := by
          rw [← lintegral_indicator hs]
          refine lintegral_congr fun x => ?_
          by_cases hx : x ∈ φ.source
          · rw [indicator_of_mem hx]
          · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport fun h => hx (hsub c h),
              ENNReal.ofReal_zero]
      _ ≤ ∫⁻ x, ENNReal.ofReal (ρ c x) ∂m := lintegral_mono' hle le_rfl
      _ = ∫⁻ y in φ.target, ENNReal.ofReal ((ρ c (φ.symm y) *
            Manifold.chartJac I c (φ.symm y)) • D (φ.symm y)) ∂μ := by
          have h1 : AEMeasurable (fun y => ENNReal.ofReal (ρ c (φ.symm y)))
              (μ.restrict φ.target) :=
            (((hρc c).comp_continuousOn hφ).aemeasurable ht).ennreal_ofReal
          rw [lintegral_map' (hρc c).measurable.ennreal_ofReal.aemeasurable hφm,
            lintegral_withDensity_eq_lintegral_mul₀ hJ h1]
          refine lintegral_congr fun y => (ENNReal.ofReal_mul
            (mul_nonneg (hJ0 c _) (hD0 _))).symm.trans (congrArg ENNReal.ofReal ?_)
          rw [smul_eq_mul]
          ring
      _ = ENNReal.ofReal (Manifold.chartIntegral I μ D c (ρ c)) := by
          refine (ofReal_integral_eq_lintegral_ofReal
            (Manifold.integrableOn_chart I μ hDs hDc c (hρc c) (hsub c)) ?_).symm
          exact Filter.Eventually.of_forall fun y =>
            mul_nonneg (mul_nonneg (hρ0 c _) (hJ0 c _)) (hD0 _)
  calc μ (range f) = μ (f '' univ) := by rw [image_univ]
    _ ≤ κ univ := le_preVariation hν _ MeasurableSet.univ
    _ = ∫⁻ x, ∑ c ∈ hfin.toFinset, ENNReal.ofReal (ρ c x) ∂κ := by
        rw [← lintegral_one]
        refine lintegral_congr fun x => ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun c _ => hρ0 c x, ← ENNReal.ofReal_one]
        congr 1
        rw [← (Manifold.chartPartition I M).1.sum_eq_one (mem_univ x)]
        refine finsum_eq_sum_of_support_subset _ fun c hc => ?_
        rw [Finset.mem_coe, Set.Finite.mem_toFinset]
        exact ⟨x, hc⟩
    _ = ∑ c ∈ hfin.toFinset, ∫⁻ x, ENNReal.ofReal (ρ c x) ∂κ :=
        lintegral_finsetSum _ fun c _ => (hρc c).measurable.ennreal_ofReal
    _ ≤ ∑ c ∈ hfin.toFinset, ENNReal.ofReal (Manifold.chartIntegral I μ D c (ρ c)) :=
        Finset.sum_le_sum fun c _ => hκ c
    _ = ENNReal.ofReal (Manifold.integral I o α) := by
        rw [hint, ENNReal.ofReal_sum_of_nonneg fun c _ => ?_]
        exact integral_nonneg fun y => mul_nonneg (mul_nonneg (hρ0 c _) (hJ0 c _)) (hD0 _)

end Manifold

/-- The determinant of a linear map of the plane is at most the product of the lengths of the
images of the two unit vectors. -/
theorem abs_det_le_norm_mul_norm (T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    |T.det| ≤ ‖T (EuclideanSpace.single 1 1)‖ * ‖T (EuclideanSpace.single 0 1)‖ := by
  set b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  set v := T (EuclideanSpace.single 0 1)
  set w := T (EuclideanSpace.single 1 1)
  have h : T.det = v 0 * w 1 - w 0 * v 1 := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, b, v, w]
  rw [h, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_mul (by positivity)]
  refine Real.abs_le_sqrt ?_
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (v 0 * w 0 + v 1 * w 1)]

/-- A symplectic form is a smooth differential form. -/
theorem isSmoothForm_symplecticForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (σ : SymplecticForm I M) :
    Manifold.IsSmoothForm I σ.toFun := by
  refine Manifold.isSmoothForm_of_forall_contDiffWithinAt fun x => ?_
  have h : Manifold.formInChartB I x σ.toFun =ᶠ[𝓝[range I] (extChartAt I x x)]
      Manifold.localTwoForm I M σ.toFun x := by
    filter_upwards [extChartAt_target_mem_nhdsWithin x] with z hz
    have hz' := (extChartAt I x).map_target hz
    rw [extChartAt_source] at hz'
    have h := Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := I) hz'
    rw [(extChartAt I x).right_inv hz] at h
    exact congrArg (σ.toFun ((extChartAt I x).symm z)).compContinuousLinearMap h.symm
  exact (σ.contDiffWithinAt x).congr_of_eventuallyEq h (h.self_of_nhdsWithin (mem_range_self _))

/-- **Area bounds the size of images.**  If the form of `X` is at least `c` times the product of the
lengths, in `V`, of the two coordinate vectors along a curve, then a function of `V` with derivative
at most `C` carries the curve to a part of the plane of measure at most `C² / c` times the area of
the curve. -/
theorem volume_range_le_area {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (σ : SymplecticForm 𝓘(ℝ, E) X) {e : X → V} (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ e)
    (u : SkeinsOnBranes.NodalMap E X) {c : ℝ} (hc : 0 < c)
    (hu : ∀ p, c * ‖(show V from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e (u.toFun p) (u.partialDeriv p 1))‖ *
      ‖(show V from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e (u.toFun p) (u.partialDeriv p 0))‖ ≤
        σ.toFun (u.toFun p) ![u.partialDeriv p 1, u.partialDeriv p 0])
    {g : V → ℂ} (hg : ContDiff ℝ 1 g) {C : ℝ} (hC : ∀ x, ‖fderiv ℝ g x‖ ≤ C) :
    volume (range fun p => g (e (u.toFun p))) ≤
      ENNReal.ofReal (C ^ 2 / c * Manifold.integral (𝓡∂ 2) u.orientation
        (Manifold.pullback (𝓡∂ 2) 𝓘(ℝ, E) u.toFun σ.toFun)) := by
  have hk : 2 = finrank ℝ (EuclideanSpace ℝ (Fin 2)) := finrank_euclideanSpace_fin.symm
  set L := Complex.orthonormalBasisOneI.repr
  set K := C ^ 2 / c
  set α := Manifold.pullback (𝓡∂ 2) 𝓘(ℝ, E) u.toFun σ.toFun
  have hb : SkeinsOnBranes.halfPlaneFrame.addHaar = volume := by
    rw [SkeinsOnBranes.halfPlaneFrame, ← OrthonormalBasis.reindex_toBasis]
    exact OrthonormalBasis.addHaar_eq_volume _
  have hvol : volume (range fun p => g (e (u.toFun p))) =
      volume (range fun p => L (g (e (u.toFun p)))) := by
    rw [show (range fun p => L (g (e (u.toFun p)))) =
      L.symm ⁻¹' range fun p => g (e (u.toFun p)) from ?_]
    · exact (L.symm.measurePreserving.measure_preimage_emb
        L.symm.toHomeomorph.measurableEmbedding _).symm
    · ext z
      simp [LinearIsometryEquiv.eq_symm_apply]
  have hint : Manifold.integral (𝓡∂ 2) u.orientation (fun x => K • α x) =
      K * Manifold.integral (𝓡∂ 2) u.orientation α := by
    rw [Manifold.integral, Manifold.integral, dif_pos hk, dif_pos hk, ← smul_eq_mul]
    exact Manifold.chartSum_smul (𝓡∂ 2) u.orientation K α hk _ _ _ _
  rw [hvol, ← hb, ← hint]
  have hud : ∀ p, MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p := fun p =>
    (u.contMDiff_toFun p).mdifferentiableAt (by simp)
  have hed : ∀ x, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V) e x := fun x =>
    (he x).mdifferentiableAt (by simp)
  let T : u.carrier → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun p =>
    (L.toContinuousLinearEquiv : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
      ((fderiv ℝ g (e (u.toFun p))).comp
        ((show E →L[ℝ] V from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e (u.toFun p)).comp
          (show EuclideanSpace ℝ (Fin 2) →L[ℝ] E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p)))
  have hd : ∀ p, HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun p => L (g (e (u.toFun p)))) p (T p) := fun p => by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) L (g (e (u.toFun p)))
        (L.toContinuousLinearEquiv : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
      L.toContinuousLinearEquiv.hasFDerivAt.hasMFDerivAt
    have h2 : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, ℂ) g (e (u.toFun p)) (fderiv ℝ g (e (u.toFun p))) :=
      ((hg.differentiable one_ne_zero) _).hasFDerivAt.hasMFDerivAt
    exact h1.comp p (h2.comp p ((hed _).hasMFDerivAt.comp p (hud p).hasMFDerivAt))
  refine addHaar_range_le_integral u.orientation ?_ hk SkeinsOnBranes.halfPlaneFrame
    (fun p => (hd p).mdifferentiableAt) fun p => ?_
  · intro x v
    exact (((isSmoothForm_symplecticForm σ).pullback u.contMDiff_toFun).continuousInCharts _ x
      v).const_smul K
  · have h1 : Manifold.formDensity (𝓡∂ 2) u.orientation (fun x => K • α x) hk
        SkeinsOnBranes.halfPlaneFrame p =
        K * σ.toFun (u.toFun p) ![u.partialDeriv p 1, u.partialDeriv p 0] := by
      have h2 : Manifold.frameSign (u.orientation.toFun p)
          (fun i => (SkeinsOnBranes.halfPlaneFrame i : TangentSpace (𝓡∂ 2) p)) = 1 :=
        Manifold.frameSign_basis_of_eq (V := TangentSpace (𝓡∂ 2) p)
          (b := SkeinsOnBranes.halfPlaneFrame) (u.orientation_eq p).symm
      have h3 : (fun i : Fin 2 => (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p
          (SkeinsOnBranes.halfPlaneFrame (Fin.cast hk i)) : TangentSpace 𝓘(ℝ, E) (u.toFun p))) =
          ![u.partialDeriv p 1, u.partialDeriv p 0] := by
        have h4 : ∀ i : Fin 2, SkeinsOnBranes.halfPlaneFrame (Fin.cast hk i) =
            EuclideanSpace.single (Equiv.swap 0 1 i) (1 : ℝ) := fun i => by
          simp [SkeinsOnBranes.halfPlaneFrame]
        funext i
        rw [h4]
        fin_cases i <;> rfl
      exact (congrArg (· • _) h2).trans ((one_smul ℝ _).trans
        (congrArg (fun w => K * σ.toFun (u.toFun p) w) h3))
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    let w : Fin 2 → V := fun k => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e (u.toFun p) (u.partialDeriv p k)
    have h2 : ∀ k, ‖L (fderiv ℝ g (e (u.toFun p)) (w k))‖ ≤ C * ‖w k‖ := fun k =>
      (L.norm_map _).trans_le ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)))
    have h3 : ∀ k, T p (EuclideanSpace.single k 1) = L (fderiv ℝ g (e (u.toFun p)) (w k)) :=
      fun k => rfl
    rw [(hd p).mfderiv, h1]
    calc |(T p).det| ≤ ‖L (fderiv ℝ g (e (u.toFun p)) (w 1))‖ *
          ‖L (fderiv ℝ g (e (u.toFun p)) (w 0))‖ := by
          rw [← h3, ← h3]
          exact abs_det_le_norm_mul_norm (T p)
      _ ≤ (C * ‖w 1‖) * (C * ‖w 0‖) :=
          mul_le_mul (h2 1) (h2 0) (norm_nonneg _) (mul_nonneg hC0 (norm_nonneg _))
      _ = K * (c * ‖w 1‖ * ‖w 0‖) := by
          simp only [K]
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hu p) (by positivity)

end StatementNotions.CurveArea
