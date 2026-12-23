/-
Half of the Thom density lies on each side of a hyperplane of reflection.
-/
import Canon.Lemmas.Manifold.AngularForm.Normalisation
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.PolarIntegral

/-!
# The hemisphere integral

In central coordinates of a half-space the integral of a function is that of its radial integrals.
So if the weight of an angular form is radial and its section vanishes, and a frame at a point is
carried to an isometric one by the mirror, the radial integrals of the density over the central
coordinates of a hemisphere give one half.

## Main results

* `QuantisationTheory.BVBFV.setIntegral_halfSpace_eq`: central coordinates.
* `QuantisationTheory.BVBFV.setIntegral_halfSpace_eq_half`: even functions.
* `QuantisationTheory.BVBFV.integral_hemisphere_density`: one half.
* `QuantisationTheory.BVBFV.integral_polar_hemisphere`: the same for the angular form at radius zero.
-/

open MeasureTheory Set Filter Module
open scoped Manifold ContDiff Topology RealInnerProductSpace
open AngularForm
open QuantisationTheory.BVBFV.CrossPropagator QuantisationTheory.BVBFV.SeamRegularisation

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ}

/-- **Central coordinates of a half-space.** -/
theorem setIntegral_halfSpace_eq {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) :
    ∫ x in {x | 0 < x 0}, f x =
      ∫ b : EuclideanSpace ℝ (Fin n), ∫ s in Ioi (0 : ℝ), s ^ n * f (s • polarPoint 1 b) := by
  obtain ⟨κ, hκ, hκv⟩ := exists_measurePreserving_tailHead (n := n)
  set F : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p => f (polarPoint p.2 p.1)
  have hFκ : ∀ x, F (κ x) = f x := fun x => by
    rw [hκv]
    refine congrArg f ?_
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [polarPoint]
  have hF : Integrable F ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod
      ((volume : Measure ℝ).restrict (Ioi 0))) := by
    refine (?_ :
      Integrable F ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod volume)).mono_measure
      (Measure.prod_mono le_rfl Measure.restrict_le_self)
    refine (hκ.integrable_comp_emb κ.measurableEmbedding).1 ?_
    rw [show F ∘ κ = f from funext hFκ]
    exact hf.integrable_of_hasCompactSupport hfc
  set Φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p => p.2 ^ n * f (p.2 • polarPoint 1 p.1)
  have hscale : ∀ s : ℝ, 0 < s → ∀ φ : ℝ → ℝ,
      ∫ b : EuclideanSpace ℝ (Fin n), s ^ n * φ (f (s • polarPoint 1 b)) =
        ∫ a, φ (F (a, s)) := fun s hs φ => by
    rw [integral_const_mul]
    simp only [F, smul_polarPoint, mul_one]
    rw [Measure.integral_comp_smul volume (fun a => φ (f (polarPoint s a))),
      finrank_euclideanSpace_fin, smul_eq_mul, abs_of_pos (by positivity), ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero n hs.ne'), one_mul]
  have hΦc : Continuous Φ := (continuous_snd.pow n).mul (hf.comp (continuous_snd.smul
    (continuous_const.add (seamInclusion.continuous.comp continuous_fst))))
  have hΦ : Integrable Φ ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod
      ((volume : Measure ℝ).restrict (Ioi 0))) := by
    refine (integrable_prod_iff' hΦc.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hc : HasCompactSupport fun a => f (polarPoint s a) := by
        refine HasCompactSupport.intro (K := horizontal '' tsupport f)
          (hfc.isCompact.image horizontal.continuous) fun a ha => image_eq_zero_of_notMem_tsupport
            fun h => ha ⟨_, h, horizontal_polarPoint s a⟩
      have h := ((hf.comp
        (continuous_const.add seamInclusion.continuous)).integrable_of_hasCompactSupport
          (μ := volume) hc).comp_smul (show s ≠ 0 from ne_of_gt hs)
      refine (h.const_mul (s ^ n)).congr (Eventually.of_forall fun b => ?_)
      simp [Φ, polarPoint, smul_add]
    · refine hF.norm.integral_prod_right.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      refine ((hscale s hs norm).symm.trans (integral_congr_ae (Eventually.of_forall fun b => ?_)))
      simp [Φ, abs_of_pos hs]
  have hset : {x : EuclideanSpace ℝ (Fin (n + 1)) | 0 < x 0} = κ ⁻¹' (univ ×ˢ Ioi 0) := by
    ext x
    simp [hκv]
  calc ∫ x in {x | 0 < x 0}, f x = ∫ x in κ ⁻¹' (univ ×ˢ Ioi 0), F (κ x) := by
        simp only [hset, hFκ]
    _ = ∫ p in univ ×ˢ Ioi (0 : ℝ), F p ∂(volume.prod volume) :=
        hκ.setIntegral_preimage_emb κ.measurableEmbedding F _
    _ = ∫ p, F p ∂(volume.prod (volume.restrict (Ioi 0))) := by
        rw [← Measure.prod_restrict, Measure.restrict_univ]
    _ = ∫ s in Ioi (0 : ℝ), ∫ a, F (a, s) := integral_prod_symm F hF
    _ = ∫ s in Ioi (0 : ℝ), ∫ b, Φ (b, s) :=
        setIntegral_congr_fun measurableSet_Ioi fun s hs => (hscale s hs id).symm
    _ = _ := (integral_prod_symm Φ hΦ).symm.trans (integral_prod Φ hΦ)

/-- **Half of an even function.**  A function kept by the mirror has half of its integral on
each side. -/
theorem setIntegral_halfSpace_eq_half {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hinv : ∀ b, f (mirror b) = f b) :
    ∫ x in {x | 0 < x 0}, f x = 2⁻¹ * ∫ x, f x := by
  let μ : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    { toLinearEquiv := LinearEquiv.ofInvolutive mirror.toLinearMap fun v => by
        show mirror (mirror v) = v
        refine PiLp.ext fun i => ?_
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      norm_map' := norm_mirror }
  set pos : Set (EuclideanSpace ℝ (Fin (n + 1))) := {x | 0 < x 0}
  set neg : Set (EuclideanSpace ℝ (Fin (n + 1))) := {x | x 0 < 0}
  have hneg : ∫ x in neg, f x = ∫ x in pos, f x := by
    rw [← μ.measurePreserving.setIntegral_preimage_emb μ.toMeasurableEquiv.measurableEmbedding f
      neg]
    refine setIntegral_congr_set ?_ |>.trans
      (integral_congr_ae (Eventually.of_forall fun x => ?_))
    · exact Eventually.of_forall fun x => propext (show mirror x 0 < 0 ↔ 0 < x 0 by
        rw [mirror_zero, neg_lt_zero])
    · exact hinv x
  have hzero : volume {x : EuclideanSpace ℝ (Fin (n + 1)) | x 0 = 0} = 0 := by
    refine Measure.addHaar_submodule (volume : Measure (EuclideanSpace ℝ (Fin (n + 1))))
      (LinearMap.ker (EuclideanSpace.proj (0 : Fin (n + 1)) :
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).toLinearMap) fun h => ?_
    have h1 : (normalVector : EuclideanSpace ℝ (Fin (n + 1))) ∈
        (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))) := trivial
    rw [← h] at h1
    simp at h1
  have hcompl : posᶜ =ᵐ[volume] neg := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hzero] with x hx
    exact propext ⟨fun h => lt_of_le_of_ne (not_lt.1 h) hx, fun h => not_lt.2 h.le⟩
  have hm : MeasurableSet pos :=
    measurableSet_lt measurable_const
      (EuclideanSpace.proj (0 : Fin (n + 1))).continuous.measurable
  have := integral_add_compl hm (hf.integrable_of_hasCompactSupport (μ := volume) hfc)
  have h2 : ∫ x in posᶜ, f x = ∫ x in neg, f x := setIntegral_congr_set hcompl
  linarith

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {N : ℕ}
  (A : AngularForm.Data I M N)

/-- **Half of the density in a hemisphere.** -/
theorem integral_hemisphere_density {y : M} (hs : A.s y = 0)
    (hg : ∀ a b, ‖a‖ = ‖b‖ → A.g a = A.g b)
    (T : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (hT : ∀ b, ‖derivAt I A.e y (T (mirror b))‖ = ‖derivAt I A.e y (T b)‖) :
    |(T : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))).det| *
        ∫ b : EuclideanSpace ℝ (Fin n), ∫ s in Ioi (0 : ℝ),
          s ^ n * A.density y (s • T (polarPoint 1 b)) = 2⁻¹ := by
  set E := EuclideanSpace ℝ (Fin (n + 1))
  set f : E → ℝ := fun b => A.density y (T b)
  have hf : Continuous f := (A.continuous_density y).comp T.continuous
  have hfc : HasCompactSupport f :=
    (A.hasCompactSupport_density y).comp_homeomorph T.toHomeomorph
  -- the mirror keeps the density
  have hinv : ∀ b, f (mirror b) = f b := fun b => by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [weight]
    congr 1
    refine hg _ _ ?_
    have hd : (A.jet y).2.2.1 = 0 := hs
    have hperp : ∀ v : E, ⟪derivAt I A.e y v, normalPart (A.jet y) x⟫ = 0 :=
      fun v => (real_inner_comm _ _).trans (inner_sub_rangeProj (A.derivAt_mem_immersive y) x v)
    simp only [hd, sub_zero]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_add_sq_real, norm_add_sq_real, hperp, hperp, hT]
  have hhalf : ∫ x in {x : E | 0 < x 0}, f x = 2⁻¹ * ∫ x, f x :=
    setIntegral_halfSpace_eq_half hf hfc hinv
  have htot : |(T : E →ₗ[ℝ] E).det| * ∫ x, f x = 1 := by
    have hdet : (T : E →ₗ[ℝ] E).det ≠ 0 := T.toLinearEquiv.isUnit_det'.ne_zero
    have h1 : ∫ x, f x = |(T : E →ₗ[ℝ] E).det|⁻¹ * ∫ x, A.density y x := by
      rw [show ∫ x, f x = ∫ z, A.density y z ∂(Measure.map (T : E →ₗ[ℝ] E) volume) from
          (T.toHomeomorph.measurableEmbedding.integral_map (A.density y)).symm,
        Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure E)) hdet,
        integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv, smul_eq_mul]
    have h2 : ∫ x, A.density y x = 1 :=
      (integral_density A.contDiff_g A.support_g (δ := A.jet y) (A.derivAt_mem_immersive y)).trans
        A.integral_g
    rw [h1, h2, mul_one, mul_inv_cancel₀ (abs_ne_zero.2 hdet)]
  calc _ = |(T : E →ₗ[ℝ] E).det| * ∫ x in {x : E | 0 < x 0}, f x := by
        rw [setIntegral_halfSpace_eq hf hfc]
        simp [f]
    _ = _ := by rw [hhalf, ← mul_assoc, mul_comm _ (2⁻¹ : ℝ), mul_assoc, htot, mul_one]

/-- The determinant of a vector of height one and the seam vectors. -/
theorem det_polarPoint_seamFrame (b : EuclideanSpace ℝ (Fin n)) :
    (stdBasis (n + 1)).det
      (Fin.cons (polarPoint 1 b) fun i => seamInclusion (EuclideanSpace.single i 1)) = 1 := by
  classical
  set e := stdBasis (n + 1)
  set v : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) :=
    Fin.cons (polarPoint 1 b) fun i => seamInclusion (EuclideanSpace.single i 1)
  have hv : ∀ i j, e.toMatrix v i j = v j i := fun i j => by
    simp [e, stdBasis, Basis.toMatrix_apply]
  rw [Basis.det_apply, Matrix.det_of_isLowerTriangular _ fun i j hij => ?_]
  · refine Finset.prod_eq_one fun i _ => ?_
    rw [hv]
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [v, polarPoint]
  · rw [hv]
    replace hij : i < j := hij
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
    · exact absurd hij (Fin.not_lt_zero _)
    · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
      · simp [v]
      · simp [v, Fin.succ_lt_succ_iff.1 hij |>.ne]

/-- **The angular form over a hemisphere at radius zero**: one half, up to the signs of the chart
and of the frame. -/
theorem integral_polar_hemisphere {y : M} (hs : A.s y = 0)
    (hg : ∀ a b, ‖a‖ = ‖b‖ → A.g a = A.g b)
    (T : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (hT : ∀ b, ‖derivAt I A.e y (T (mirror b))‖ = ‖derivAt I A.e y (T b)‖) :
    ∫ b : EuclideanSpace ℝ (Fin n), A.polar y
        ((0 : ℝ), extChartAt I y y, derivAt I A.e y (T (polarPoint 1 b)))
        (fun i => ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin (n + 1))),
          derivAt I A.e y (T (seamInclusion (EuclideanSpace.single i 1))))) =
      A.chartSign y *
        ((T : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))).det /
          |(T : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))).det|) *
        2⁻¹ := by
  set δ := (T : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))).det with hδ
  have hdet : δ ≠ 0 := T.toLinearEquiv.isUnit_det'.ne_zero
  have key : ∀ b : EuclideanSpace ℝ (Fin n), A.polar y
      ((0 : ℝ), extChartAt I y y, derivAt I A.e y (T (polarPoint 1 b)))
      (fun i => ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin (n + 1))),
        derivAt I A.e y (T (seamInclusion (EuclideanSpace.single i 1))))) =
      A.chartSign y * δ *
        ∫ s in Ioi (0 : ℝ), s ^ n * A.density y (s • T (polarPoint 1 b)) := fun b => by
    rw [A.polar_zero_apply y (v := T (polarPoint 1 b))
      ((map_ne_zero_iff T T.injective).2 (norm_pos_iff.1 (norm_polarPoint_pos one_pos b)))
      fun i => T (seamInclusion (EuclideanSpace.single i 1))]
    have h : (stdBasis (n + 1)).det (Fin.cons (T (polarPoint 1 b)) fun i =>
        T (seamInclusion (EuclideanSpace.single i 1))) = δ := by
      rw [show (Fin.cons (T (polarPoint 1 b)) fun i =>
          T (seamInclusion (EuclideanSpace.single i 1))) =
          (T : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) ∘
            Fin.cons (polarPoint 1 b) fun i => seamInclusion (EuclideanSpace.single i 1) from
          funext fun i => Fin.cases rfl (fun j => rfl) i,
        Basis.det_comp, det_polarPoint_seamFrame, mul_one]
    rw [h]
    ring
  simp only [key]
  rw [integral_const_mul, ← integral_hemisphere_density A hs hg T hT, ← hδ]
  have := abs_ne_zero.2 hdet
  field_simp

end QuantisationTheory.BVBFV

end
