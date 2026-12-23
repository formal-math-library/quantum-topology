/-
The volume of a frame in the coordinates of time and disc.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.LayerCurvature
import Canon.Lemmas.Manifold.FrameVolumeImage
import Canon.Lemmas.Manifold.FrameJacobianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The volume in coordinates of time and disc

Where a map from time and disc has non-zero Jacobian in the frame it is open, and where it is
moreover injective it carries Lebesgue measure times the absolute Jacobian to the volume of the
frame.

## Main results

* `FarTopology.InstantonClosed.Casson.isOpen_image_of_jacobian_ne_zero`: the map is open.
* `FarTopology.InstantonClosed.Casson.setIntegral_image_eq`: the integrals.
-/

noncomputable section

open InstantonFloer.Closed Module MeasureTheory Set Filter
open scoped Manifold ContDiff Quaternion Topology ENNReal

namespace FarTopology.InstantonClosed.Casson

/-- Time and disc as the model space, keeping the volume. -/
theorem exists_coordEquiv :
    ∃ T : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin 2),
      MeasurePreserving T volume volume ∧ ∀ i, T (EuclideanSpace.single i 1) = layerVec i := by
  let T₀ : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => (x 0, WithLp.toLp 2 fun j => x j.succ)
      invFun := fun p => WithLp.toLp 2 (Fin.cons p.1 fun j => p.2 j)
      map_add' := fun x y => by simp [Prod.ext_iff]; rfl
      map_smul' := fun c x => by simp [Prod.ext_iff]; rfl
      left_inv := fun x => by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
      right_inv := fun p => by simp }
  refine ⟨T₀.toContinuousLinearEquiv, ?_, fun i => ?_⟩
  · have h := ((MeasurePreserving.id (volume : Measure ℝ)).prod
      (PiLp.volume_preserving_toLp (Fin 2))).comp
      ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).comp
        (PiLp.volume_preserving_ofLp (Fin 3)))
    have he : ⇑T₀.toContinuousLinearEquiv = Prod.map id (WithLp.toLp 2) ∘
        ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0) ∘ WithLp.ofLp := by
      funext x
      simp [T₀, MeasurableEquiv.piFinSuccAbove]
      rfl
    rw [he, Measure.volume_eq_prod]
    exact h
  · fin_cases i <;> simp [T₀, layerVec] <;> ext j <;> fin_cases j <;> simp

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {φ : ℝ × EuclideanSpace ℝ (Fin 2) → M}
  (T : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin 2))
  (hT : ∀ i, T (EuclideanSpace.single i 1) = layerVec i)
  (hφ : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ φ)
include hT hφ

/-- The map read in the coordinates of a chart: its determinant is the Jacobian times that of the
frame. -/
theorem det_fderiv_extChartAt_comp {x₀ : M} {z : EuclideanSpace ℝ (Fin 3)}
    (hz : φ (T z) ∈ (extChartAt (𝓡 3) x₀).source) :
    (fderiv ℝ (extChartAt (𝓡 3) x₀ ∘ φ ∘ T) z).det = layerJacobian e φ (T z) *
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det (fun i =>
        Manifold.chartVectorField (e.toFun i) x₀ (extChartAt (𝓡 3) x₀ (φ (T z)))) := by
  set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis with hb
  have hbs : ∀ j, b j = EuclideanSpace.single j 1 := fun j => by
    rw [hb, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  have hm : MDifferentiableAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) φ (T z) :=
    (hφ (T z)).mdifferentiableAt (by simp)
  have hmT : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) T z := T.differentiableAt.mdifferentiableAt
  set x := φ (T z) with hx
  set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    tangentCoordChange (𝓡 3) x x₀ x with hL
  set G := fderiv ℝ (extChartAt (𝓡 3) x₀ ∘ φ ∘ T) z with hG
  have hGe : ∀ v, G v = L (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) φ (T z) (T v)) :=
    fun v => by
    have hfd := Manifold.hasFDerivAt_extChartAt_comp (E := EuclideanSpace ℝ (Fin 3)) (𝓡 3)
      (g := φ ∘ T) (z := z) (hm.comp z hmT) (c := x₀) hz
    rw [mfderiv_comp z hm hmT, mfderiv_eq_fderiv, T.fderiv] at hfd
    set D : ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) φ (T z)
    have hfd' : HasFDerivAt (extChartAt (𝓡 3) x₀ ∘ φ ∘ T)
        (L.comp (D.comp (T : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 2)))) z := hfd
    exact congrArg (fun f : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => f v)
      hfd'.fderiv
  set W : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i =>
    Manifold.chartVectorField (e.toFun i) x₀ (extChartAt (𝓡 3) x₀ x) with hW
  have hWL : ∀ i, L (e.toFun i x) = W i := fun i => by
    have h := Manifold.tangentCoordChange_apply_eq_chartVectorField (I := 𝓡 3) (e.toFun i) x₀
      ((extChartAt (𝓡 3) x₀).map_source hz)
    rw [(extChartAt (𝓡 3) x₀).left_inv hz] at h
    exact h
  set J : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun a i => layerCoeff e φ (T z) (layerVec i) a
  have hcol : ∀ j, G (b j) = ∑ i, J i j • W i := fun j => by
    have hexp : mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) φ (T z) (layerVec j) =
        ∑ i, J i j • e.toFun i x :=
      (Module.Basis.sum_repr (e.isFrame.toBasisAt (Set.mem_univ x)) _).symm.trans
        (Finset.sum_congr rfl fun i _ => by
          rw [e.isFrame.toBasisAt_coe]
          exact congrArg (· • e.toFun i x)
            (e.isFrame.coeff_apply_of_mem (Set.mem_univ x) (fun _ => _) i).symm)
    rw [hGe, hbs, hT]
    refine (congrArg L hexp).trans ?_
    refine (map_sum L (fun i => (show EuclideanSpace ℝ (Fin 3) from J i j • e.toFun i x))
      Finset.univ).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [← hWL]
    exact L.map_smul (J i j) _
  have hmat : b.toMatrix (fun j => G (b j)) = b.toMatrix W * J := by
    ext k j
    simp only [Basis.toMatrix_apply, Matrix.mul_apply, hcol, map_sum, map_smul,
      Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h := Basis.det_comp b (G : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) b
  rw [Basis.det_self, mul_one, Basis.det_apply] at h
  change G.det = _
  rw [ContinuousLinearMap.det, ← h, show layerJacobian e φ (T z) = J.det from rfl, Basis.det_apply,
    mul_comm]
  refine (congrArg Matrix.det (?_ : _ = b.toMatrix W * J)).trans (Matrix.det_mul _ _)
  exact hmat

/-- **Openness**: the map is open where the Jacobian does not vanish. -/
theorem isOpen_image_of_jacobian_ne_zero {V : Set (ℝ × EuclideanSpace ℝ (Fin 2))} (hV : IsOpen V)
    (hJ : ∀ t ∈ V, layerJacobian e φ t ≠ 0) : IsOpen (φ '' V) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨z, rfl⟩ := T.surjective t
  set x₀ := φ (T z)
  set f := extChartAt (𝓡 3) x₀ ∘ φ ∘ T with hf
  have hx : φ (T z) ∈ (extChartAt (𝓡 3) x₀).source := mem_extChartAt_source x₀
  have hd : (fderiv ℝ f z).det ≠ 0 := by
    rw [det_fderiv_extChartAt_comp T hT hφ hx (e := e)]
    exact mul_ne_zero (hJ _ ht) (Manifold.toReal_chartDensity_eq_inv_abs_det
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis e.isFrame x₀
      ((extChartAt (𝓡 3) x₀).map_source hx)).2
  have hcd : ContDiffAt ℝ ∞ f z := by
    have h := ((contMDiffAt_extChartAt' (n := ∞) (I := 𝓡 3) (x := x₀)
      (mem_chart_source _ x₀)).comp z ((hφ.comp T.contDiff.contMDiff) z))
    exact contMDiffAt_iff_contDiffAt.1 h
  have hs : HasStrictFDerivAt f ((fderiv ℝ f z).toContinuousLinearEquivOfDetNeZero hd :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) z := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact hcd.hasStrictFDerivAt (by simp)
  have hn : map (extChartAt (𝓡 3) x₀).symm (𝓝 (extChartAt (𝓡 3) x₀ x₀)) = 𝓝 x₀ := by
    have h := map_extChartAt_symm_nhdsWithin_range (I := 𝓡 3) x₀
    rwa [ModelWithCorners.range_eq_univ, nhdsWithin_univ] at h
  have hmap : map (φ ∘ T) (𝓝 z) = 𝓝 x₀ := by
    refine Eq.trans (map_congr ?_) (show map ((extChartAt (𝓡 3) x₀).symm ∘ f) (𝓝 z) = 𝓝 x₀ from ?_)
    · filter_upwards [(hφ.continuous.comp T.continuous).continuousAt.preimage_mem_nhds
        (extChartAt_source_mem_nhds (I := 𝓡 3) x₀)] with w hw
      exact ((extChartAt (𝓡 3) x₀).left_inv hw).symm
    · rw [← Filter.map_map, hs.map_nhds_eq_of_equiv]
      exact hn
  rw [← hmap, mem_map]
  exact mem_of_superset (T.continuous.continuousAt.preimage_mem_nhds (hV.mem_nhds ht))
    fun w hw => ⟨T w, hw, rfl⟩

variable [MeasurableSpace M] [BorelSpace M] [T2Space M]

/-- **The integrals in coordinates**, over a piece whose image lies in one chart. -/
theorem setIntegral_image_eq (hTv : MeasurePreserving T volume volume)
    {W : Set (ℝ × EuclideanSpace ℝ (Fin 2))} (hW : MeasurableSet W) (hinj : InjOn φ W) {x₀ : M}
    (hsub : φ '' W ⊆ (chartAt (EuclideanSpace ℝ (Fin 3)) x₀).source) {g : M → ℝ}
    (hg : AEStronglyMeasurable g ((Manifold.frameVolume e.toFun).restrict (φ '' W))) :
    ∫ x in φ '' W, g x ∂Manifold.frameVolume e.toFun =
      ∫ t in W, |layerJacobian e φ t| * g (φ t) := by
  set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis with hb
  set ν := (finBasis ℝ (EuclideanSpace ℝ (Fin 3))).addHaar
  have hbv : b.addHaar = (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).addHaar_eq_volume
  set κ := ν.addHaarScalarFactor b.addHaar
  have hκ : 0 < κ := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have hν : ν = κ • (volume : Measure (EuclideanSpace ℝ (Fin 3))) := by
    rw [← hbv]
    exact Measure.isAddLeftInvariant_eq_smul ν b.addHaar
  have hJc : Continuous fun t => layerJacobian e φ t := by
    refine Continuous.matrix_det ?_
    exact continuous_matrix fun a i => (contDiff_layerCoeff hφ (layerVec i) a).continuous
  set d : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun t => ENNReal.ofReal |layerJacobian e φ t|
  have hdm : Measurable d := (ENNReal.continuous_ofReal.comp (continuous_abs.comp hJc)).measurable
  have hmeas : AEMeasurable φ ((volume.restrict W).withDensity d) := hφ.continuous.aemeasurable
  have heq : ((volume.restrict W).withDensity d).map φ =
      (Manifold.frameVolume e.toFun).restrict (φ '' W) := by
    refine Measure.ext fun S hS => ?_
    have hSW : MeasurableSet (φ ⁻¹' S ∩ W) := (hφ.continuous.measurable hS).inter hW
    have himg : MeasurableSet (φ '' (φ ⁻¹' S ∩ W)) :=
      hSW.image_of_continuousOn_injOn hφ.continuous.continuousOn
        (hinj.mono inter_subset_right)
    rw [Measure.map_apply_of_aemeasurable hmeas hS,
      withDensity_apply _ (hφ.continuous.measurable hS), Measure.restrict_restrict
      (hφ.continuous.measurable hS), Measure.restrict_apply hS, ← image_preimage_inter]
    have hfimg : φ '' (φ ⁻¹' S ∩ W) = (φ ∘ T) '' (T ⁻¹' (φ ⁻¹' S ∩ W)) := by
      rw [image_comp, image_preimage_eq _ T.surjective]
    have hs : MeasurableSet (T ⁻¹' (φ ⁻¹' S ∩ W)) := T.continuous.measurable hSW
    have hsub' : (φ ∘ T) '' (T ⁻¹' (φ ⁻¹' S ∩ W)) ⊆
        (chartAt (EuclideanSpace ℝ (Fin 3)) x₀).source :=
      hfimg ▸ (image_mono inter_subset_right).trans hsub
    rw [hfimg, Manifold.frameVolume_image_eq_lintegral e.toFun x₀ hs (hfimg ▸ himg)
      ((hinj.mono inter_subset_right).comp T.injective.injOn (mapsTo_preimage T _)) hsub'
      fun z _ => ((hφ (T z)).mdifferentiableAt (by simp)).comp z
        T.differentiableAt.mdifferentiableAt,
      ← hTv.setLIntegral_comp_preimage hSW hdm]
    have hpt : ∀ z ∈ T ⁻¹' (φ ⁻¹' S ∩ W),
        ENNReal.ofReal |(fderiv ℝ (extChartAt (𝓡 3) x₀ ∘ (φ ∘ T)) z).det| *
          Manifold.chartDensity e.toFun x₀ (extChartAt (𝓡 3) x₀ ((φ ∘ T) z)) =
        (κ : ℝ≥0∞)⁻¹ * d (T z) := fun z hz => by
      have hzs : φ (T z) ∈ (extChartAt (𝓡 3) x₀).source := by
        rw [extChartAt_source]
        exact hsub' ⟨z, hz, rfl⟩
      have hy := (extChartAt (𝓡 3) x₀).map_source hzs
      have hden := Manifold.toReal_chartDensity_eq_inv_abs_det b e.isFrame x₀ hy
      rw [show (finBasis ℝ (EuclideanSpace ℝ (Fin 3))).addHaar.addHaarScalarFactor b.addHaar = κ
        from rfl] at hden
      rw [det_fderiv_extChartAt_comp T hT hφ hzs (e := e), ← hb]
      simp only [Function.comp_apply]
      rw [← ENNReal.ofReal_toReal (Manifold.chartDensity_ne_top e.isFrame x₀ hy), hden.1,
        abs_mul, ← ENNReal.ofReal_mul (by positivity), mul_inv, ← mul_assoc,
        show (κ : ℝ≥0∞)⁻¹ = ENNReal.ofReal (κ : ℝ)⁻¹ by
          rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast hκ), ENNReal.ofReal_coe_nnreal],
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have := abs_ne_zero.2 hden.2
      field_simp
    rw [setLIntegral_congr_fun hs hpt, show (finBasis ℝ (EuclideanSpace ℝ (Fin 3))).addHaar =
      κ • volume from hν, Measure.restrict_smul, lintegral_smul_measure, lintegral_const_mul _
      (hdm.fun_comp T.continuous.measurable), ENNReal.smul_def, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel (by exact_mod_cast hκ.ne') ENNReal.coe_ne_top, one_mul]
  rw [← heq] at hg
  rw [← heq, integral_map hmeas hg,
    integral_withDensity_eq_integral_toReal_smul hdm (ae_of_all _ fun t => ENNReal.ofReal_lt_top)]
  simp [d, abs_nonneg]

end FarTopology.InstantonClosed.Casson

end
