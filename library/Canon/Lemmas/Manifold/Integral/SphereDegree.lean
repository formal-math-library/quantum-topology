/-
The integral of the volume form of the three-sphere pulled back to a closed three-manifold.
-/
import Canon.Lemmas.Geometry.Manifold.SphericalPeriods
import Canon.Lemmas.Manifold.Integral.FrameVolume
import Canon.Lemmas.Manifold.Integral.InteriorStokes

/-!
# The degree of a map to the three-sphere is an integer

Let `ι` be a smooth map of a closed oriented three-manifold `M` with a frame to the unit sphere of
`ℝ⁴`.  The integral over `M` of the pull-back of the three-form `ι_y det`, whose integral over the
unit sphere is `2π²`, is `2π²` times an integer.  The cones over the images of small parts of `M`
cover the unit ball with a signed multiplicity, and these add up to an integer-valued function
`N` on the ball.  By Stokes' formula on `M` the directional derivatives of `N` vanish inside the
ball, so `N` is an integer near the origin, and the integral over `M` is four times the integral
of `N` over a ball around the origin, divided by the fourth power of the radius.

## Main results

* `Manifold.exists_closedMultiplicity`: the signed multiplicity of the cone over `M`.
* `Manifold.exists_int_integral_sphereForm_eq`: the integral is `2π²` times an integer.
-/

open MeasureTheory Set Filter RadialCone Module
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Manifold

/-- The signed multiplicity of the cone over a map on a measurable part of a compact set. -/
theorem exists_coneMultiplicity_of_subset {V K S : Set (Fin 3 → ℝ)}
    {f : (Fin 3 → ℝ) → (Fin 4 → ℝ)} (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ f V) (hK : IsCompact K)
    (hKV : K ⊆ V) (hS : MeasurableSet S) (hSK : S ⊆ K) :
    ∃ N : (Fin 4 → ℝ) → ℝ, Integrable N ∧ (∀ y, ∃ n : ℤ, N y = n) ∧
      ∀ ρ : (Fin 4 → ℝ) → ℝ, Measurable ρ → (∃ C, ∀ y, |ρ y| ≤ C) →
        ∫ x in S, radial ρ (f x) * jacobian f x = ∫ y, ρ y * N y := by
  set ψ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
  have hψ : MeasurePreserving ψ := volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
  have hψv : ∀ p, ψ p = (p 0, Fin.tail p) := fun p => by
    simp [ψ, MeasurableEquiv.piFinSuccAbove]
  set D : Set (ℝ × (Fin 3 → ℝ)) := Ioo (0 : ℝ) 1 ×ˢ S
  have hD : MeasurableSet D := measurableSet_Ioo.prod hS
  have hdet : ∀ p ∈ ψ ⁻¹' D, DifferentiableAt ℝ (cone f) p ∧
      (fderiv ℝ (cone f) p).det = (ψ p).1 ^ 3 * jacobian f (ψ p).2 := fun p hp => by
    rw [mem_preimage, hψv] at hp
    rw [hψv]
    exact det_fderiv_cone hV hf (hKV (hSK hp.2))
  have hint : IntegrableOn (fun q : ℝ × (Fin 3 → ℝ) => q.1 ^ 3 * jacobian f q.2) D :=
    (ContinuousOn.integrableOn_compact (isCompact_Icc.prod hK)
      ((continuous_fst.pow 3).continuousOn.mul (((continuousOn_jacobian hV hf).mono hKV).comp
        continuous_snd.continuousOn fun q hq => hq.2))).mono_set
      (prod_mono Ioo_subset_Icc_self hSK)
  obtain ⟨N, hN, hNz, hNρ⟩ := exists_signed_multiplicity volume (ψ.measurable hD)
    (fun p hp => (hdet p hp).1) (((hψ.integrableOn_comp_preimage ψ.measurableEmbedding).2
      hint).congr_fun (fun p hp => (hdet p hp).2.symm) (ψ.measurable hD))
  refine ⟨N, hN, hNz, fun ρ hρ hC => ?_⟩
  rw [← hNρ ρ hρ hC]
  obtain ⟨C, hC⟩ := hC
  have hG : IntegrableOn (fun q : ℝ × (Fin 3 → ℝ) =>
      ρ (q.1 • f q.2) * (q.1 ^ 3 * jacobian f q.2)) D :=
    hint.bdd_mul (hρ.comp_aemeasurable (ContinuousOn.aemeasurable
      (continuous_fst.continuousOn.smul ((hf.continuousOn.mono (hSK.trans hKV)).comp
        continuous_snd.continuousOn fun q hq => hq.2)) hD)).aestronglyMeasurable
      (Eventually.of_forall fun q => (Real.norm_eq_abs _).trans_le (hC _))
  rw [setIntegral_congr_fun (ψ.measurable hD) fun p hp =>
      show ρ (cone f p) * (fderiv ℝ (cone f) p).det =
        ρ ((ψ p).1 • f (ψ p).2) * ((ψ p).1 ^ 3 * jacobian f (ψ p).2) by
      rw [(hdet p hp).2, hψv]
      rfl]
  refine Eq.trans ?_ (hψ.setIntegral_preimage_emb ψ.measurableEmbedding (fun q =>
    ρ (q.1 • f q.2) * (q.1 ^ 3 * jacobian f q.2)) D).symm
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hG
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hG]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [radial]
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall fun t => by ring)

/-- The radial integral of a measurable function is measurable. -/
theorem measurable_radial {ρ : (Fin 4 → ℝ) → ℝ} (hρ : Measurable ρ) : Measurable (radial ρ) := by
  have h : StronglyMeasurable fun q : (Fin 4 → ℝ) × ℝ => q.2 ^ 3 * ρ (q.2 • q.1) :=
    ((measurable_snd.pow_const 3).mul (hρ.comp (measurable_snd.smul measurable_fst))
      ).stronglyMeasurable
  have e : radial ρ = fun y => ∫ t in Ioc (0 : ℝ) 1, t ^ 3 * ρ (t • y) := funext fun y =>
    intervalIntegral.integral_of_le zero_le_one
  rw [e]
  exact (h.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) 1))).measurable

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {ι : M → Fin 4 → ℝ}

omit [MeasurableSpace M] [BorelSpace M] in
/-- The determinant of a smooth map and its derivatives along a smooth frame is continuous. -/
theorem continuous_sphereForm_frameDeriv
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hι : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 4 → ℝ) ∞ ι) :
    Continuous fun x => sphereForm (ι x) fun k => frameDeriv e k ι x := by
  have h : Continuous fun x =>
      (Matrix.vecCons (ι x) fun k => frameDeriv e k ι x : Fin 4 → Fin 4 → ℝ) := by
    refine continuous_pi fun j => ?_
    induction j using Fin.cases with
    | zero => exact hι.continuous
    | succ j =>
      exact continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he j).continuous hι
        (by simp)
  exact detForm.cont.comp h

/-- Every point has a neighbourhood such that the cones over its measurable parts have a signed
multiplicity. -/
theorem exists_nhds_multiplicity
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hι : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 4 → ℝ) ∞ ι) (c : M) :
    ∃ V ∈ 𝓝 c, IsOpen V ∧ ∀ P ⊆ V, MeasurableSet P →
      ∃ N : (Fin 4 → ℝ) → ℝ, Integrable N ∧ (∀ y, ∃ n : ℤ, N y = n) ∧
        ∀ ρ : (Fin 4 → ℝ) → ℝ, Measurable ρ → (∃ C, ∀ y, |ρ y| ≤ C) →
          ∫ x in P, radial ρ (ι x) * sphereForm (ι x) (fun k => frameDeriv e k ι x)
            ∂frameVolume e = ∫ y, ρ y * N y := by
  set φ := extChartAt (𝓡 3) c
  set B := (finBasis ℝ (EuclideanSpace ℝ (Fin 3))).reindex (finCongr finrank_euclideanSpace_fin)
  have hT : IsOpen φ.target := isOpen_extChartAt_target_of_boundaryless c
  set L : (Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := B.equivFunL.symm
  have hLB : ∀ k, L (Pi.single k 1) = B k := fun k => by
    refine (B.equivFun_symm_apply (Pi.single k 1)).trans ?_
    simp [Pi.single_apply]
  have hL : MeasurePreserving L volume (finBasis ℝ (EuclideanSpace ℝ (Fin 3))).addHaar := by
    refine ⟨L.continuous.measurable, ?_⟩
    rw [← addHaarMeasure_eq_volume_pi, ← Basis.parallelepiped_basisFun, ← Basis.addHaar_def,
      Basis.map_addHaar, ← Basis.addHaar_reindex _ (finCongr finrank_euclideanSpace_fin)]
    congr 1
    exact Basis.eq_of_apply_eq fun k => by
      rw [Basis.map_apply, Pi.basisFun_apply]
      exact hLB k
  set d : EuclideanSpace ℝ (Fin 3) → ℝ := fun y => B.det fun k => chartVectorField (e k) c y
  have hdens : ∀ y ∈ φ.target, (chartDensity e c y).toReal = |d y|⁻¹ := fun y hy => by
    rw [toReal_chartDensity_eq_of_basis e c hy B,
      ← Basis.addHaar_reindex _ (finCongr finrank_euclideanSpace_fin), Basis.addHaar_self]
    simp [d]
  have hd0 : d (φ c) ≠ 0 := fun h => by
    have := toReal_chartDensity_pos he c (mem_extChartAt_target (I := 𝓡 3) c)
    rw [hdens _ (mem_extChartAt_target c), h] at this
    simp at this
  obtain ⟨r, hr, hrd⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (((contDiffAt_basis_det (fun k => (contDiffOn_chartVectorField
      (contMDiff_totalSpace_of_isLocalFrameOn he k) c).contDiffAt
        (hT.mem_nhds (mem_extChartAt_target c))) B).continuousAt.mul continuousAt_const).eventually
          (lt_mem_nhds (show 0 < d (φ c) * d (φ c) from mul_self_pos.2 hd0)) |>.and
            (hT.mem_nhds (mem_extChartAt_target c)))
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ∀ y, 0 < d y * d (φ c) → |d y|⁻¹ * d y = k := by
    rcases hd0.lt_or_gt with h | h
    · exact ⟨-1, fun y hy => by
        have hy' : d y < 0 := neg_of_mul_pos_left hy h.le
        rw [abs_of_neg hy', inv_neg, neg_mul, inv_mul_cancel₀ hy'.ne]
        simp⟩
    · exact ⟨1, fun y hy => by
        have hy' : 0 < d y := pos_of_mul_pos_left hy h.le
        rw [abs_of_pos hy', inv_mul_cancel₀ hy'.ne']
        simp⟩
  set V := φ.source ∩ φ ⁻¹' Metric.ball (φ c) r
  have hV : IsOpen V := isOpen_extChartAt_preimage' c Metric.isOpen_ball
  refine ⟨V, hV.mem_nhds ⟨mem_extChartAt_source c, Metric.mem_ball_self hr⟩, hV,
    fun P hPV hP => ?_⟩
  set f : (Fin 3 → ℝ) → Fin 4 → ℝ := (ι ∘ φ.symm) ∘ L
  have hg : ContDiffOn ℝ ∞ (ι ∘ φ.symm) φ.target :=
    contMDiffOn_iff_contDiffOn.1 (hι.comp_contMDiffOn (contMDiffOn_extChartAt_symm c))
  have hf : ContDiffOn ℝ ∞ f (L ⁻¹' φ.target) :=
    hg.comp L.contDiff.contDiffOn fun x hx => hx
  have hjac : ∀ x ∈ L ⁻¹' φ.target, jacobian f x * d (L x) =
      sphereForm (ι (φ.symm (L x))) fun k => frameDeriv e k ι (φ.symm (L x)) := by
    intro x hx
    have hD : fderiv ℝ f x = (fderiv ℝ (ι ∘ φ.symm) (L x)).comp (L : (Fin 3 → ℝ) →L[ℝ] _) :=
      L.comp_right_fderiv
    have h := DFunLike.congr_fun (((sphereForm (f x)).compContinuousLinearMap
      (fderiv ℝ (ι ∘ φ.symm) (L x))).toAlternatingMap.eq_smul_basis_det B)
      fun k => chartVectorField (e k) c (L x)
    have hB : jacobian f x = sphereForm (f x) fun k => fderiv ℝ (ι ∘ φ.symm) (L x) (B k) := by
      rw [jacobian, hD]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hLB]
    rw [hB]
    refine h.symm.trans ?_
    exact congrArg (sphereForm (f x)) (funext fun k => fderiv_comp_extChartAt_symm_chartVectorField
      (e k) c hx ((hι _).mdifferentiableAt (by simp)))
  have hSm : MeasurableSet (φ.target ∩ φ.symm ⁻¹' P) :=
    measurableSet_extChartAt_target_inter_preimage c hP
  have hPr : ∀ y ∈ φ.target ∩ φ.symm ⁻¹' P, y ∈ Metric.closedBall (φ c) r := fun y hy => by
    have h := (hPV hy.2).2
    rw [mem_preimage, φ.right_inv hy.1] at h
    exact Metric.ball_subset_closedBall h
  obtain ⟨N, hN, hNz, hNρ⟩ := exists_coneMultiplicity_of_subset
    (hT.preimage L.continuous) hf
    (L.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall (φ c) r))
    (fun x hx => (hrd hx).2) (L.continuous.measurable hSm) (fun x hx => hPr _ hx)
  refine ⟨fun y => k * N y, hN.const_mul _, fun y => ?_, fun ρ hρ hC => ?_⟩
  · obtain ⟨n, hn⟩ := hNz y
    exact ⟨k * n, by simp only [hn, Int.cast_mul]⟩
  set G : M → ℝ := fun x => radial ρ (ι x) * sphereForm (ι x) fun k => frameDeriv e k ι x
  have hG : Measurable G := ((measurable_radial hρ).comp hι.continuous.measurable).mul
    (continuous_sphereForm_frameDeriv he hι).measurable
  have hPs : P ⊆ (chartAt (EuclideanSpace ℝ (Fin 3)) c).source := fun x hx => by
    simpa [φ, extChartAt_source] using (hPV hx).1
  calc ∫ x in P, G x ∂frameVolume e
      = ∫ y in φ.target, (chartDensity e c y).toReal • P.indicator G (φ.symm y)
          ∂(finBasis ℝ (EuclideanSpace ℝ (Fin 3))).addHaar := by
        rw [← inter_eq_left.2 hPs, ← Measure.restrict_restrict hP,
          frameVolume_restrict_chartAt_source, ← integral_indicator hP,
          integral_chartVolume he c (hG.indicator hP).aestronglyMeasurable,
          inter_eq_left.2 hPs]
    _ = ∫ x in L ⁻¹' (φ.target ∩ φ.symm ⁻¹' P), k * (radial ρ (f x) * jacobian f x) := by
        refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hT.measurableSet
          (inter_subset_left (t := φ.symm ⁻¹' P)) fun y hy => by
            rw [indicator_of_notMem (show φ.symm y ∉ P from fun h => hy.2 ⟨hy.1, h⟩),
              smul_zero]).trans ?_
        refine (hL.setIntegral_preimage_emb L.toHomeomorph.measurableEmbedding
          (fun y => (chartDensity e c y).toReal • P.indicator G (φ.symm y)) _).symm.trans ?_
        refine setIntegral_congr_fun (L.continuous.measurable hSm) fun x hx => ?_
        simp only [indicator_of_mem (show φ.symm (L x) ∈ P from hx.2), smul_eq_mul, G,
          ← hjac x hx.1, hdens _ hx.1, ← hk (L x) (hrd (hPr _ hx)).1]
        show _ = |d (L x)|⁻¹ * d (L x) * (radial ρ (ι (φ.symm (L x))) * jacobian f x)
        ring
    _ = ∫ y, ρ y * (k * N y) := by
        rw [integral_const_mul, hNρ ρ hρ hC, ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun y => by ring)

/-- The radial integral of a bounded function is bounded. -/
theorem abs_radial_le {ρ : (Fin 4 → ℝ) → ℝ} {C : ℝ} (hC : ∀ y, |ρ y| ≤ C) (y : Fin 4 → ℝ) :
    |radial ρ y| ≤ C := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun t => t ^ 3 * ρ (t • y)) (C := C) fun t ht => by
      rw [uIoc_of_le zero_le_one] at ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ht.1.le 3)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ht.1.le ht.2)).trans (hC _)
  rwa [sub_zero, abs_one, mul_one] at h

variable [CompactSpace M]

/-- The cone over a map of a closed manifold has a signed multiplicity. -/
theorem exists_closedMultiplicity
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hι : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 4 → ℝ) ∞ ι) :
    ∃ N : (Fin 4 → ℝ) → ℝ, Integrable N ∧ (∀ y, ∃ n : ℤ, N y = n) ∧
      ∀ ρ : (Fin 4 → ℝ) → ℝ, Measurable ρ → (∃ C, ∀ y, |ρ y| ≤ C) →
        ∫ x, radial ρ (ι x) * sphereForm (ι x) (fun k => frameDeriv e k ι x) ∂frameVolume e =
          ∫ y, ρ y * N y := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hJ := continuous_sphereForm_frameDeriv he hι
  have hint : ∀ ρ : (Fin 4 → ℝ) → ℝ, Measurable ρ → (∃ C, ∀ y, |ρ y| ≤ C) → Integrable
      (fun x => radial ρ (ι x) * sphereForm (ι x) fun k => frameDeriv e k ι x)
      (frameVolume e) := fun ρ hρ ⟨C, hC⟩ =>
    (hJ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).bdd_mul
      ((measurable_radial hρ).comp hι.continuous.measurable).aestronglyMeasurable
      (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (abs_radial_le hC (ι x)))
  let p : Set M → Prop := fun P => ∃ N : (Fin 4 → ℝ) → ℝ, Integrable N ∧
    (∀ y, ∃ n : ℤ, N y = n) ∧ ∀ ρ : (Fin 4 → ℝ) → ℝ, Measurable ρ → (∃ C, ∀ y, |ρ y| ≤ C) →
      ∫ x in P, radial ρ (ι x) * sphereForm (ι x) (fun k => frameDeriv e k ι x)
        ∂frameVolume e = ∫ y, ρ y * N y
  have hp : ∀ P S, MeasurableSet S → p (P ∩ S) → p (P \ S) → p P := by
    rintro P S hS ⟨N, hN, hNz, hNρ⟩ ⟨N', hN', hNz', hNρ'⟩
    refine ⟨fun y => N y + N' y, hN.add hN', fun y => ?_, fun ρ hρ hC => ?_⟩
    · obtain ⟨n, hn⟩ := hNz y
      obtain ⟨n', hn'⟩ := hNz' y
      exact ⟨n + n', by simp only [hn, hn', Int.cast_add]⟩
    · rw [← integral_inter_add_sdiff hS (hint ρ hρ hC).integrableOn, hNρ ρ hρ hC, hNρ' ρ hρ hC]
      obtain ⟨C, hC⟩ := hC
      have hb : ∀ N : (Fin 4 → ℝ) → ℝ, Integrable N → Integrable fun y => ρ y * N y :=
        fun N hN => hN.bdd_mul hρ.aestronglyMeasurable
          (Eventually.of_forall fun y => (Real.norm_eq_abs _).trans_le (hC y))
      rw [← integral_add (hb N hN) (hb N' hN')]
      simp only [mul_add]
  obtain ⟨S, hS, -, h⟩ := isCompact_univ.induction_on (p := fun s : Set M => ∃ S ⊇ s,
      MeasurableSet S ∧ ∀ P ⊆ S, MeasurableSet P → p P)
    ⟨∅, subset_rfl, MeasurableSet.empty, fun P hP _ => ⟨0, integrable_zero _ _ _,
      fun y => ⟨0, by simp⟩, fun ρ _ _ => by simp [subset_empty_iff.1 hP]⟩⟩
    (fun s t hst ⟨S, hS, h⟩ => ⟨S, hst.trans hS, h⟩)
    (fun s t ⟨S, hS, hSm, h⟩ ⟨T, hT, hTm, h'⟩ =>
      ⟨S ∪ T, union_subset_union hS hT, hSm.union hTm, fun P hP hPm => hp P S hSm
        (h _ inter_subset_right (hPm.inter hSm))
        (h' _ (fun x hx => (hP hx.1).resolve_left hx.2) (hPm.diff hSm))⟩)
    fun c _ => by
      obtain ⟨V, hV, hVo, h⟩ := exists_nhds_multiplicity he hι c
      exact ⟨V, mem_nhdsWithin_of_mem_nhds hV, V, subset_rfl, hVo.measurableSet, h⟩
  obtain ⟨N, hN, hNz, hNρ⟩ := h univ hS MeasurableSet.univ
  exact ⟨N, hN, hNz, by simpa only [Measure.restrict_univ] using hNρ⟩

/-- The radial integral of the indicator of a centred ball at a point of the unit sphere. -/
theorem radial_indicator_ball {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {y : Fin 4 → ℝ}
    (hy : ∑ i, y i ^ 2 = 1) :
    radial ({z : Fin 4 → ℝ | ∑ i, z i ^ 2 < r ^ 2}.indicator 1) y = r ^ 4 / 4 := by
  have h : ∀ t ∈ Ioc (0 : ℝ) 1, t ^ 3 * {z : Fin 4 → ℝ | ∑ i, z i ^ 2 < r ^ 2}.indicator 1 (t • y) =
      (Iio r).indicator (fun t => t ^ 3) t := fun t ht => by
    have hiff : t • y ∈ {z : Fin 4 → ℝ | ∑ i, z i ^ 2 < r ^ 2} ↔ t ∈ Iio r := by
      simp only [mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hy, mul_one]
      exact pow_lt_pow_iff_left₀ ht.1.le hr.le (by norm_num)
    by_cases h : t ∈ Iio r
    · simp [indicator_of_mem h, indicator_of_mem (hiff.2 h)]
    · simp [indicator_of_notMem h, indicator_of_notMem (mt hiff.1 h)]
  rw [radial, intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_fun measurableSet_Ioc h, setIntegral_indicator measurableSet_Iio,
    show Ioc (0 : ℝ) 1 ∩ Iio r = Ioo 0 r by
      ext t
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le.trans hr1.le⟩, h.2⟩⟩,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le, integral_pow]
  ring

variable [T2Space M]

/-- **The degree of a map of a closed three-manifold to the three-sphere is an integer.** -/
theorem exists_int_integral_sphereForm_eq (o : Orientation (𝓡 3) M)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hι : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 4 → ℝ) ∞ ι) (hS : ∀ x, ∑ i, ι x i ^ 2 = 1) :
    ∃ m : ℤ, ∫ x, sphereForm (ι x) (fun k => frameDeriv e k ι x) ∂frameVolume e =
      2 * π ^ 2 * m := by
  obtain ⟨N, hN, hNz, hNρ⟩ := exists_closedMultiplicity he hι
  obtain ⟨m, hm⟩ := exists_ae_eq_intCast hN hNz fun ρ hρ hsupp hzero v => by
    let g : (Fin 4 → ℝ) → ℝ := fun y => fderiv ℝ ρ y v
    have hg : Continuous g := (hρ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hgc : HasCompactSupport g := hsupp.fderiv_apply ℝ v
    obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hgc
    rw [← hNρ g hg.measurable ⟨C, fun y => by simpa using hC y⟩]
    obtain ⟨θ, hθ, hdθ⟩ := exists_extDeriv_eq_coneForm_sub hρ v
    have hθs := (isSmoothForm_self_iff θ).2 hθ
    have hform : extDeriv (𝓡 3) (pullback (𝓡 3) 𝓘(ℝ, (Fin 4 → ℝ)) ι (coordForm θ)) =
        pullback (𝓡 3) 𝓘(ℝ, (Fin 4 → ℝ)) ι (coordForm (coneForm g)) := by
      rw [extDeriv_pullback (I' := 𝓘(ℝ, (Fin 4 → ℝ))) hθs hι, extDeriv_self]
      funext x
      show (_root_.extDeriv θ (ι x)).compContinuousLinearMap _ =
        (coneForm g (ι x)).compContinuousLinearMap _
      rw [hdθ, hzero (ι x) (hS x), zero_smul, sub_zero]
    have h0 := integral_extDeriv_eq_zero o finrank_euclideanSpace_fin.symm (hθs.pullback hι)
    rw [integral_eq_integral_frameVolume_three (𝓡 3) o he ho
      (hθs.pullback hι).extDeriv.continuousInCharts, hform] at h0
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) h0
    refine congrArg (fun w => radial g (ι x) * sphereForm (ι x) w) (funext fun k => ?_)
    fin_cases k <;> rfl
  refine ⟨m, ?_⟩
  have hsub : {y : (Fin 4 → ℝ) | ∑ i, y i ^ 2 < (1 / 8 : ℝ) ^ 2} ⊆
      Metric.ball (0 : (Fin 4 → ℝ)) (1 / 4) := by
    intro y hy
    rw [mem_ball_zero_iff, pi_norm_lt_iff (by norm_num)]
    intro i
    have h1 : y i ^ 2 ≤ ∑ j, y j ^ 2 :=
      Finset.single_le_sum (f := fun j => y j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    exact abs_lt_of_sq_lt_sq (h1.trans_lt (lt_trans hy (by norm_num))) (by norm_num)
  have hms : MeasurableSet {y : (Fin 4 → ℝ) | ∑ i, y i ^ 2 < (1 / 8 : ℝ) ^ 2} :=
    (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have h := hNρ _ (measurable_one.indicator hms) ⟨1, fun y =>
    (norm_indicator_le_norm_self (1 : (Fin 4 → ℝ) → ℝ) y).trans (norm_one (α := ℝ)).le⟩
  have he : ∫ y, {y : (Fin 4 → ℝ) | ∑ i, y i ^ 2 < (1 / 8 : ℝ) ^ 2}.indicator 1 y * N y =
      ∫ y in {y : (Fin 4 → ℝ) | ∑ i, y i ^ 2 < (1 / 8 : ℝ) ^ 2}, (m : ℝ) := by
    rw [← integral_indicator hms]
    refine integral_congr_ae ?_
    filter_upwards [hm] with y hy
    by_cases hy' : y ∈ {y : (Fin 4 → ℝ) | ∑ i, y i ^ 2 < (1 / 8 : ℝ) ^ 2}
    · rw [indicator_of_mem hy', indicator_of_mem hy', hy (hsub hy'), Pi.one_apply, one_mul]
    · rw [indicator_of_notMem hy', indicator_of_notMem hy', zero_mul]
  rw [he, setIntegral_const, volume_real_ball_fin_four (by norm_num), smul_eq_mul] at h
  simp only [radial_indicator_ball (r := 1 / 8) (by norm_num) (by norm_num) (hS _)] at h
  rw [integral_const_mul] at h
  linarith

end Manifold
