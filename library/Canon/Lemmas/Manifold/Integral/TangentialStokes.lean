/-
Stokes' theorem for forms that vanish on the vectors tangent to the boundary.
-/
import Canon.Lemmas.CircleFibration.ForwardCone
import Canon.Lemmas.Manifold.Integral.HalfSpaceBoundaryTerm
import Canon.Lemmas.Manifold.Integral.InteriorStokes
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Stokes' theorem for forms tangentially zero on the boundary

`Manifold.integral_extDeriv_eq_wall_integral_of_subset_source`: the boundary term of Stokes'
theorem for a form with support in one chart.

`Manifold.integral_extDeriv_eq_zero_of_tangential`: on a compact oriented manifold with boundary
the integral of `dη` is zero when `η` vanishes on vectors tangent to the boundary.
-/

open scoped Manifold ContDiff Topology
open Module MeasureTheory Set Function Filter

noncomputable section

namespace Manifold

/-- The signs of the images of two bases under a linear map differ by a constant. -/
theorem frameSign_comp_basis_eq_mul {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [Fintype ι] [DecidableEq ι] (o : _root_.Orientation ℝ V ι)
    (fb b : Basis ι ℝ V) (R : V →ₗ[ℝ] V) (hR : LinearMap.det R ≠ 0) :
    frameSign o (⇑R ∘ ⇑b) =
      SignType.sign (LinearMap.det (fb.equiv b (Equiv.refl _)).toLinearMap) *
        frameSign o (⇑R ∘ ⇑fb) := by
  set T := (fb.equiv b (Equiv.refl _)).toLinearMap
  have hT : LinearMap.det T ≠ 0 := (LinearEquiv.isUnit_det' _).ne_zero
  have h1 : ⇑R ∘ ⇑b = ⇑(R ∘ₗ T) ∘ ⇑fb := by
    funext i
    simp [T, Basis.equiv_apply]
  rw [h1, frameSign_comp_basis o fb R hR,
    frameSign_comp_basis o fb (R ∘ₗ T) (by rw [LinearMap.det_comp]; exact mul_ne_zero hR hT),
    LinearMap.det_comp, sign_mul]
  push_cast
  ring

/-- The integral over a half-space of a partial derivative of a compactly supported function,
which vanishes on the wall if the direction is the normal one, is zero. -/
theorem setIntegral_fderiv_single_eq_zero {d : ℕ} [NeZero d] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [μ.IsAddHaarMeasure] {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : ContDiffOn ℝ 1 f {z | 0 ≤ z 0}) {C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsCompact C)
    (h0 : ∀ z, 0 ≤ z 0 → z ∉ C → f z = 0) (j : Fin d)
    (hj : j = 0 → ∀ z, z 0 = 0 → f z = 0) :
    ∫ z in {z : EuclideanSpace ℝ (Fin d) | 0 < z 0},
      fderiv ℝ f z (EuclideanSpace.single j 1) ∂μ = 0 := by
  set Hs : Set (EuclideanSpace ℝ (Fin d)) := {z | 0 ≤ z 0}
  set O : Set (EuclideanSpace ℝ (Fin d)) := {z | 0 < z 0}
  have hproj : Continuous fun z : EuclideanSpace ℝ (Fin d) => z 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin d)).continuous
  have hO : IsOpen O := isOpen_lt continuous_const hproj
  have hOH : O ⊆ Hs := fun z hz => show (0 : ℝ) ≤ z 0 from le_of_lt hz
  have hHc : IsClosed Hs := isClosed_le continuous_const hproj
  have hHv : Convex ℝ Hs :=
    (convex_Ici (0 : ℝ)).linear_preimage
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin d)).toLinearMap
  have hnhds : ∀ z ∈ O, Hs ∈ 𝓝 z := fun z hz => mem_of_superset (hO.mem_nhds hz) hOH
  have hHu : UniqueDiffOn ℝ Hs := by
    refine uniqueDiffOn_convex hHv ⟨EuclideanSpace.single 0 1, ?_⟩
    exact (hO.subset_interior_iff.2 hOH) (by simp [O])
  -- a bound for the derivative
  have hcd := hf.continuousOn_fderivWithin hHu le_rfl
  obtain ⟨L, hL⟩ := (hC.inter_right hHc).exists_bound_of_continuousOn (hcd.mono inter_subset_right)
  have hd0 : ∀ z ∈ Hs, z ∉ C → fderivWithin ℝ f Hs z = 0 := fun z hz hzC => by
    have hev : f =ᶠ[𝓝[Hs] z] fun _ => (0 : F) := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (hC.isClosed.isOpen_compl.mem_nhds hzC)] with y hy hyC
      exact h0 y hy hyC
    rw [hev.fderivWithin_eq (h0 z hz hzC), fderivWithin_const_apply]
  have hLb : ∀ z ∈ Hs, ‖fderivWithin ℝ f Hs z‖ ≤ max L 0 := fun z hz => by
    by_cases hzC : z ∈ C
    · exact (hL z ⟨hzC, hz⟩).trans (le_max_left _ _)
    · rw [hd0 z hz hzC, norm_zero]; exact le_max_right _ _
  have hfz : j = 0 → ∀ z ∈ Hs, ‖f z‖ ≤ max L 0 * z 0 := fun hj0 z hz => by
    have hz' : z - z 0 • EuclideanSpace.single (0 : Fin d) (1 : ℝ) ∈ Hs := by simp [Hs]
    have h := hHv.norm_image_sub_le_of_norm_fderivWithin_le
      (fun y hy => hf.differentiableOn one_ne_zero y hy) hLb hz' hz
    rw [hj hj0 (z - z 0 • EuclideanSpace.single (0 : Fin d) (1 : ℝ)) (by simp), sub_zero, sub_sub_cancel, norm_smul,
      PiLp.norm_single, norm_one, mul_one, Real.norm_of_nonneg (show (0 : ℝ) ≤ z 0 from hz)] at h
    exact h
  -- the cut-offs
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv_one.continuousOn
  let φ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun m z =>
    Real.smoothTransition (((m : ℝ) + 1) * z 0 - 1)
  have hφ0 : ∀ (m : ℕ) z, ((m : ℝ) + 1) * z 0 ≤ 1 → φ m z = 0 := fun m z hz =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hφd : ∀ m z, HasFDerivAt (φ m) (deriv Real.smoothTransition (((m : ℝ) + 1) * z 0 - 1) •
      (((m : ℝ) + 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin d))) z := fun m z => by
    exact ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
      |>.comp_hasFDerivAt z
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin d)).hasFDerivAt.const_mul ((m : ℝ) + 1)).sub_const 1)
  have hφc : ∀ m, ContDiff ℝ 1 (φ m) := fun m =>
    (Real.smoothTransition.contDiff (n := 1)).comp
      ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin d)).contDiff).sub contDiff_const)
  let g : ℕ → EuclideanSpace ℝ (Fin d) → F := fun m z => φ m z • f z
  have hfat : ∀ z ∈ O, ContDiffAt ℝ 1 f z := fun z hz =>
    hf.contDiffAt (hnhds z hz)
  have hgz : ∀ m z, z 0 ≤ 0 → g m =ᶠ[𝓝 z] fun _ => 0 := fun m z hz => by
    have : ∀ᶠ y in 𝓝 z, ((m : ℝ) + 1) * y 0 < 1 :=
      ((continuous_const.mul hproj).continuousAt.eventually_lt_const
        ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hz).trans_lt one_pos))
    exact this.mono fun y hy => by simp [g, hφ0 m y hy.le]
  have hg : ∀ m, ContDiff ℝ 1 (g m) := fun m => contDiff_iff_contDiffAt.2 fun z => by
    rcases le_or_gt (z 0) 0 with hz | hz
    · exact contDiffAt_const.congr_of_eventuallyEq (hgz m z hz)
    · exact (hφc m).contDiffAt.smul (hfat z hz)
  have hgs : ∀ m, HasCompactSupport (g m) := fun m => HasCompactSupport.intro hC fun z hz => by
    rcases le_or_gt 0 (z 0) with hz0 | hz0
    · simp [g, h0 z hz0 hz]
    · simp [g, hφ0 m z ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hz0.le).trans zero_le_one)]
  set u : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
  have hgd : ∀ m, ∀ z ∈ O, fderiv ℝ (g m) z u = φ m z • fderiv ℝ f z u +
      (deriv Real.smoothTransition (((m : ℝ) + 1) * z 0 - 1) * (((m : ℝ) + 1) * u 0)) • f z := by
    intro m z hz
    rw [((hφd m z).fun_smul ((hfat z hz).differentiableAt one_ne_zero).hasFDerivAt).fderiv]
    simp
  have hint : ∀ m, ∫ z in O, fderiv ℝ (g m) z u ∂μ = 0 := fun m => by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_]
    · have hi : Integrable (fun z => fderiv ℝ (g m) z u) μ :=
        (((hg m).continuous_fderiv one_ne_zero).clm_apply continuous_const)
          |>.integrable_of_hasCompactSupport ((hgs m).fderiv_apply ℝ u)
      have key := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := μ)
        (f := fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ)) (g := g m) (v := u) (by simp)
        (by simpa using hi)
        (by simpa using (hg m).continuous.integrable_of_hasCompactSupport (hgs m))
        (fun _ _ => differentiableAt_const _) fun x _ => (hg m).differentiable one_ne_zero x
      simpa using key
    · rw [(hgz m z (not_lt.1 hz)).fderiv_eq]
      simp
  have hfd : ∀ z ∈ O, fderiv ℝ f z = fderivWithin ℝ f Hs z := fun z hz =>
    (fderivWithin_of_mem_nhds (hnhds z hz)).symm
  -- dominated convergence
  let K : ℝ := max L 0 * ‖u‖ + max B 0 * (2 * max L 0)
  have hlim : Tendsto (fun m => ∫ z in O, fderiv ℝ (g m) z u ∂μ) atTop
      (𝓝 (∫ z in O, fderiv ℝ f z u ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (C.indicator fun _ => K)
      (fun m => (((hg m).continuous_fderiv one_ne_zero).clm_apply
        continuous_const).aestronglyMeasurable) ?_ (fun m => ?_) ?_
    · exact ((integrableOn_const hC.measure_lt_top.ne).integrable_indicator hC.measurableSet).restrict
    · refine (ae_restrict_iff' hO.measurableSet).2 (Eventually.of_forall fun z hz => ?_)
      have hzH : z ∈ Hs := hOH hz
      rw [hgd m z hz]
      by_cases hzC : z ∈ C
      · rw [indicator_of_mem hzC]
        have h1 : ‖φ m z • fderiv ℝ f z u‖ ≤ max L 0 * ‖u‖ := by
          rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
          refine (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans ?_
          rw [hfd z hz]
          exact ((fderivWithin ℝ f Hs z).le_opNorm u).trans
            (mul_le_mul_of_nonneg_right (hLb z hzH) (norm_nonneg _))
        refine (norm_add_le _ _).trans (add_le_add h1 ?_)
        set t := ((m : ℝ) + 1) * z 0 - 1
        by_cases hj0 : j = 0
        · by_cases ht : t ∈ Icc (0 : ℝ) 1
          · have hu : u 0 = 1 := by simp [u, hj0]
            rw [norm_smul, hu, mul_one, norm_mul, Real.norm_of_nonneg (show (0 : ℝ) ≤ m + 1 by positivity),
              mul_assoc]
            refine mul_le_mul ((hB t ht).trans (le_max_left _ _)) ?_ (by positivity)
              (le_max_right _ _)
            calc ((m : ℝ) + 1) * ‖f z‖ ≤ ((m : ℝ) + 1) * (max L 0 * z 0) :=
                  mul_le_mul_of_nonneg_left (hfz hj0 z hzH) (by positivity)
              _ = max L 0 * (((m : ℝ) + 1) * z 0) := by ring
              _ ≤ max L 0 * 2 := mul_le_mul_of_nonneg_left
                  (by have := ht.2; simp only [t] at this; linarith) (le_max_right _ _)
              _ = 2 * max L 0 := mul_comm _ _
          · have hd : deriv Real.smoothTransition t = 0 := by
              have hev : ∃ c : ℝ, Real.smoothTransition =ᶠ[𝓝 t] fun _ => c := by
                rcases lt_or_gt_of_ne (show t ≠ 0 from fun h => ht ⟨h.ge, h ▸ zero_le_one⟩) with h | h
                · exact ⟨0, eventually_of_mem (Iio_mem_nhds h) fun y hy =>
                    Real.smoothTransition.zero_of_nonpos (le_of_lt hy)⟩
                · have h1 : 1 < t := not_le.1 fun h1 => ht ⟨h.le, h1⟩
                  exact ⟨1, eventually_of_mem (Ioi_mem_nhds h1) fun y hy =>
                    Real.smoothTransition.one_of_one_le (le_of_lt hy)⟩
              obtain ⟨c, hc⟩ := hev
              rw [hc.deriv_eq, deriv_const]
            rw [hd, zero_mul, zero_smul, norm_zero]
            positivity
        · have hu : u 0 = 0 := by simp [u, Ne.symm hj0]
          rw [hu, mul_zero, mul_zero, zero_smul, norm_zero]
          positivity
      · have hd : fderiv ℝ f z = 0 := (hfd z hz).trans (hd0 z hzH hzC)
        rw [indicator_of_notMem hzC, hd, h0 z hzH hzC]
        simp
    · refine (ae_restrict_iff' hO.measurableSet).2 (Eventually.of_forall fun z hz => ?_)
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / z 0)
      filter_upwards [eventually_ge_atTop N] with m hm
      have h2 : 2 < ((m : ℝ) + 1) * z 0 := by
        rw [div_lt_iff₀ hz] at hN
        have : (N : ℝ) ≤ m := Nat.cast_le.2 hm
        nlinarith [show (0 : ℝ) < z 0 from hz]
      have hd : deriv Real.smoothTransition (((m : ℝ) + 1) * z 0 - 1) = 0 := by
        have he : Real.smoothTransition =ᶠ[𝓝 (((m : ℝ) + 1) * z 0 - 1)] fun _ => 1 :=
          eventually_of_mem (Ioi_mem_nhds (by linarith : (1 : ℝ) < ((m : ℝ) + 1) * z 0 - 1))
            fun y hy => Real.smoothTransition.one_of_one_le (le_of_lt hy)
        rw [he.deriv_eq, deriv_const]
      rw [hgd m z hz, show φ m z = 1 from Real.smoothTransition.one_of_one_le (by linarith), hd,
        zero_mul, zero_smul, add_zero, one_smul]
  simp only [hint] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

variable {k : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace (k + 1)) M] [IsManifold (𝓡∂ (k + 1)) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Stokes' theorem for a form with support in one chart: the integral of its exterior derivative
is minus the integral, over the wall of the chart, of its coefficient on the tangential coordinate
frame, with the sign of the coordinate frame for the orientation. -/
theorem integral_extDeriv_eq_wall_integral_of_subset_source
    (o : Orientation (𝓡∂ (k + 1)) M)
    {η : (x : M) → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin k]→L[ℝ] F}
    (hη : IsSmoothForm (𝓡∂ (k + 1)) η)
    {c : M} {K : Set M} (hK : IsCompact K) (hKc : K ⊆ (extChartAt (𝓡∂ (k + 1)) c).source)
    (h0 : ∀ x ∉ K, η x = 0) :
    integral (𝓡∂ (k + 1)) o (extDeriv (𝓡∂ (k + 1)) η) =
      -∫ y in wallInclusion k ⁻¹' (extChartAt (𝓡∂ (k + 1)) c).target,
        frameSign (o.toFun ((extChartAt (𝓡∂ (k + 1)) c).symm (wallInclusion k y)))
            (fun i => tangentCoordChange (𝓡∂ (k + 1)) c
              ((extChartAt (𝓡∂ (k + 1)) c).symm (wallInclusion k y))
              ((extChartAt (𝓡∂ (k + 1)) c).symm (wallInclusion k y))
              (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1)) •
          η ((extChartAt (𝓡∂ (k + 1)) c).symm (wallInclusion k y)) (fun i : Fin k =>
            tangentCoordChange (𝓡∂ (k + 1)) c
              ((extChartAt (𝓡∂ (k + 1)) c).symm (wallInclusion k y))
              ((extChartAt (𝓡∂ (k + 1)) c).symm (wallInclusion k y))
              (EuclideanSpace.single i.succ 1)) := by
  classical
  set e := extChartAt (𝓡∂ (k + 1)) c
  set U := interior e.target
  have hUt : U ⊆ e.target := interior_subset
  have hrange : ∀ z ∈ U, range (𝓡∂ (k + 1)) ∈ 𝓝 z := fun z hz =>
    mem_of_superset (mem_interior_iff_mem_nhds.1 hz) (extChartAt_target_subset_range c)
  have hUpos : ∀ z ∈ U, 0 < z 0 := fun z hz => by
    have h := interior_mono (extChartAt_target_subset_range c) hz
    rw [interior_range_modelWithCornersEuclideanHalfSpace] at h
    exact h
  have hg : ∀ z ∈ U, MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) (𝓡∂ (k + 1)) e.symm z :=
    fun z hz => (mdifferentiableWithinAt_extChartAt_symm (hUt hz)).mdifferentiableAt (hrange z hz)
  have hDg : ∀ z ∈ U, mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) (𝓡∂ (k + 1)) e.symm z =
      tangentCoordChange (𝓡∂ (k + 1)) c (e.symm z) (e.symm z) := fun z hz => by
    have hs : e.symm z ∈ (chartAt (EuclideanHalfSpace (k + 1)) c).source := by
      rw [← extChartAt_source (𝓡∂ (k + 1)) c]; exact e.map_target (hUt hz)
    have h := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := (𝓡∂ (k + 1))) hs
    rw [e.right_inv (hUt hz)] at h
    rw [← h, mfderivWithin_of_mem_nhds (hrange z hz)]
  have hd0 : ∀ x ∉ K, extDeriv (𝓡∂ (k + 1)) η x = 0 := fun x hx => by
    rw [extDeriv_congr_of_eqOn hK.isClosed.isOpen_compl (η' := 0) h0 hx]
    have h := Manifold.extDeriv_smul (I := (𝓡∂ (k + 1))) (0 : ℝ)
      (0 : (x : M) → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin k]→L[ℝ] F)
    rw [zero_smul, zero_smul] at h
    exact congrFun h x
  have hfr : k + 1 = finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) := finrank_euclideanSpace_fin.symm
  set b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))))) ℝ
      (EuclideanSpace ℝ (Fin (k + 1))) :=
    (EuclideanSpace.basisFun (Fin (k + 1)) ℝ).toBasis.reindex (finCongr hfr)
  have hbi : ∀ i, b (Fin.cast hfr i) = EuclideanSpace.single i (1 : ℝ) := fun i => by
    simp [b, Basis.reindex_apply, EuclideanSpace.basisFun_apply]
  have hwall : b.addHaar {z : EuclideanSpace ℝ (Fin (k + 1)) | z 0 = 0} = 0 := by
    refine MeasureTheory.Measure.addHaar_submodule b.addHaar (LinearMap.ker
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (k + 1))).toLinearMap) fun h => ?_
    have h1 : EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ) ∈ (⊤ : Submodule ℝ _) := trivial
    rw [← h, LinearMap.mem_ker] at h1
    simp at h1
  rw [integral_eq_setIntegral_of_null (𝓡∂ (k + 1)) o hη.extDeriv.continuousInCharts hfr b
    isOpen_interior.measurableSet hg (e.symm.injOn.mono hUt) fun x => ?_]
  swap
  · refine measure_mono_null (fun y hy => ?_) hwall
    by_contra hy0
    have hyK : (extChartAt (𝓡∂ (k + 1)) x).symm y ∈ K := by
      by_contra h
      exact hy.2.1 (hd0 _ h)
    have hys := (extChartAt (𝓡∂ (k + 1)) x).map_target hy.1
    have hnb : (extChartAt (𝓡∂ (k + 1)) x).symm y ∉ (𝓡∂ (k + 1)).boundary M := fun hb => hy0 (by
      have h := (isBoundaryPoint_iff_extChartAt_apply_zero hys).1 hb
      rwa [(extChartAt (𝓡∂ (k + 1)) x).right_inv hy.1] at h)
    exact hy.2.2 ⟨_, mem_interior_target (hKc hyK) hnb, e.left_inv (hKc hyK)⟩
  set ε : EuclideanSpace ℝ (Fin (k + 1)) → ℝ := fun z =>
    frameSign (o.toFun (e.symm z)) (fun i => tangentCoordChange (𝓡∂ (k + 1)) c (e.symm z) (e.symm z) (b i))
  set β := formInChartB (𝓡∂ (k + 1)) c η
  set Hs : Set (EuclideanSpace ℝ (Fin (k + 1))) := {z | 0 ≤ z 0}
  have hHs : Hs = range (𝓡∂ (k + 1)) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
  have hC : IsCompact (e '' K) := hK.image_of_continuousOn ((continuousOn_extChartAt c).mono hKc)
  have hβ0 : ∀ z ∈ e.target, z ∉ e '' K → β z = 0 := fun z hz hzC => by
    have : e.symm z ∉ K := fun h => hzC ⟨_, h, e.right_inv hz⟩
    show ContinuousAlternatingMap.compContinuousLinearMap (η (e.symm z)) _ = 0
    rw [h0 _ this]
    rfl
  set γ := e.target.indicator fun z => ε z • β z with hγdef
  have hγ0 : ∀ z ∉ e '' K, γ z = 0 := fun z hz => by
    by_cases hzt : z ∈ e.target
    · rw [hγdef, indicator_of_mem hzt, hβ0 z hzt hz, smul_zero]
    · exact indicator_of_notMem hzt _
  have hεev : ∀ z ∈ e.target, ∀ᶠ y in 𝓝[Hs] z, ε y = ε z ∧ y ∈ e.target := fun z hz => by
    have h1 : e.target ∈ 𝓝[Hs] z := by
      have := extChartAt_target_mem_nhdsWithin' (I := (𝓡∂ (k + 1))) (e.map_target hz)
      rw [e.right_inv hz, ← hHs] at this
      exact this
    have h2 : ContinuousWithinAt e.symm Hs z :=
      ((continuousOn_extChartAt_symm c) z hz).mono_of_mem_nhdsWithin h1
    have h3 : ∀ᶠ x in 𝓝 (e.symm z), frameSign (o.toFun x)
        (fun i => tangentCoordChange (𝓡∂ (k + 1)) c x x (b i)) = frameSign (o.toFun (e.symm z))
          (fun i => tangentCoordChange (𝓡∂ (k + 1)) c (e.symm z) (e.symm z) (b i)) := by
      set fb := finBasis ℝ (EuclideanSpace ℝ (Fin (k + 1)))
      set σ : ℝ := ((SignType.sign (LinearMap.det (fb.equiv b (Equiv.refl _)).toLinearMap)) : ℝ)
      have key : ∀ x ∈ e.source, frameSign (o.toFun x)
          (fun i => tangentCoordChange (𝓡∂ (k + 1)) c x x (b i)) =
            σ * frameSign (o.toFun x) (chartFrame (𝓡∂ (k + 1)) c x) := by
        intro x hx
        have : FiniteDimensional ℝ (TangentSpace (𝓡∂ (k + 1)) x) :=
          inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin (k + 1))))
        exact frameSign_comp_basis_eq_mul (V := TangentSpace (𝓡∂ (k + 1)) x) (o.toFun x) fb b
          (show EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) from
            tangentCoordChange (𝓡∂ (k + 1)) c x x).toLinearMap
          (det_tangentCoordChange_ne_zero' (𝓡∂ (k + 1)) hx (mem_extChartAt_source x))
      filter_upwards [frameSign_chartFrame_eventuallyEq (𝓡∂ (k + 1)) o (e.map_target hz),
        (isOpen_extChartAt_source c).mem_nhds (e.map_target hz)] with x hx hxs
      rw [key x hxs, key _ (e.map_target hz), hx]
    filter_upwards [h2.eventually h3, h1] with y hy hyt
    exact ⟨hy, hyt⟩
  have hγd : ContDiffOn ℝ 1 γ Hs := fun z hz => by
    by_cases hzt : z ∈ e.target
    · have hβ : ContDiffWithinAt ℝ 1 β Hs z :=
        (((hη c) z hzt).of_le (by simp)).mono_of_mem_nhdsWithin
          ((hεev z hzt).mono fun y hy => hy.2)
      refine (hβ.const_smul (ε z)).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [hεev z hzt] with y hy
        rw [hγdef, indicator_of_mem hy.2]
        show ε y • β y = ε z • β y
        rw [hy.1]
      · rw [hγdef, indicator_of_mem hzt]
    · have hzC : z ∉ e '' K := fun h => hzt ((image_subset_iff.2 fun x hx =>
        e.map_source (hKc hx)) h)
      exact contDiffWithinAt_const.congr_of_eventuallyEq
        (eventually_of_mem (nhdsWithin_le_nhds (hC.isClosed.isOpen_compl.mem_nhds hzC))
          fun y hy => hγ0 y hy)
        (hγ0 z hzC)
  set v : Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 1)) := fun i => EuclideanSpace.single i 1
  have hfi : ∀ i : Fin (k + 1), ContDiffOn ℝ 1 (fun z => γ z (i.removeNth v)) Hs := fun i =>
    (ContinuousAlternatingMap.apply ℝ _ F (i.removeNth v)).contDiff.comp_contDiffOn hγd
  have hval : ∀ z ∈ U, ε z • extDeriv (𝓡∂ (k + 1)) η (e.symm z) (fun i =>
      tangentCoordChange (𝓡∂ (k + 1)) c (e.symm z) (e.symm z) (v i)) =
      ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) •
        fderiv ℝ (fun y => γ y (i.removeNth v)) z (v i) := by
    intro z hz
    have hzH : Hs ∈ 𝓝 z := by rw [hHs]; exact hrange z hz
    have hβ : DifferentiableAt ℝ β z :=
      ((hη c).contDiffAt (mem_interior_iff_mem_nhds.1 hz)).differentiableAt (by simp)
    have hloc : γ =ᶠ[𝓝 z] fun y => ε z • β y := by
      have h := hεev z (hUt hz)
      rw [nhdsWithin_eq_nhds.2 hzH] at h
      filter_upwards [h] with y hy
      rw [hγdef, indicator_of_mem hy.2]
      show ε y • β y = ε z • β y
      rw [hy.1]
    rw [← _root_.extDeriv_apply ((hγd.contDiffAt hzH).differentiableAt one_ne_zero) v]
    have h1 : _root_.extDeriv γ z = ε z • _root_.extDeriv β z := by
      rw [hloc.extDeriv_eq]
      simp only [_root_.extDeriv]
      erw [fderiv_const_smul hβ (ε z)]
      exact map_smul (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ
        (EuclideanSpace ℝ (Fin (k + 1))) F) (ε z) (fderiv ℝ β z)
    rw [h1, ContinuousAlternatingMap.smul_apply]
    congr 1
    refine (congrArg (fun f : EuclideanSpace ℝ (Fin (k + 1)) [⋀^Fin (k + 1)]→L[ℝ] F => f v)
      (formInChart_extDeriv hη c (hUt hz))).trans ?_
    show extDerivWithin β (range (𝓡∂ (k + 1))) z v = _
    rw [extDerivWithin, fderivWithin_of_mem_nhds (hrange z hz)]
    rfl
  rw [setIntegral_congr_fun isOpen_interior.measurableSet
    (g := fun z => ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) •
      fderiv ℝ (fun y => γ y (i.removeNth v)) z (v i)) fun z hz => ?_]
  swap
  · rw [hDg z hz]
    simp only [hbi]
    exact hval z hz
  set O : Set (EuclideanSpace ℝ (Fin (k + 1))) := {z | 0 < z 0}
  have hOo : IsOpen O := isOpen_lt continuous_const
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (k + 1))).continuous
  have hHu : UniqueDiffOn ℝ Hs := hHs ▸ (𝓡∂ (k + 1)).uniqueDiffOn
  have hz0 : ∀ i : Fin (k + 1), ∀ z ∈ Hs, z ∉ e '' K →
      fderivWithin ℝ (fun y => γ y (i.removeNth v)) Hs z = 0 := fun i z hz hzC => by
    have hev : (fun y => γ y (i.removeNth v)) =ᶠ[𝓝[Hs] z] fun _ => (0 : F) :=
      eventually_of_mem (nhdsWithin_le_nhds (hC.isClosed.isOpen_compl.mem_nhds hzC)) fun y hy => by
        show γ y _ = 0
        rw [hγ0 y hy]; rfl
    rw [hev.fderivWithin_eq (by rw [hγ0 z hzC]; rfl), fderivWithin_const_apply]
  have hint : ∀ i : Fin (k + 1), IntegrableOn
      (fun z => (-1 : ℤ) ^ (i : ℕ) • fderiv ℝ (fun y => γ y (i.removeNth v)) z (v i)) O b.addHaar := by
    intro i
    have hc : ContinuousOn (fun z => fderivWithin ℝ (fun y => γ y (i.removeNth v)) Hs z (v i)) Hs :=
      ((hfi i).continuousOn_fderivWithin hHu le_rfl).clm_apply continuousOn_const
    have h1 : IntegrableOn (fun z => fderivWithin ℝ (fun y => γ y (i.removeNth v)) Hs z (v i))
        (e '' K) b.addHaar :=
      (hc.mono (image_subset_iff.2 fun x hx => by
        show (0 : ℝ) ≤ e x 0
        exact zero_le_extChartAt_apply_zero c x)).integrableOn_compact hC
    have h2 : IntegrableOn (fun z => fderivWithin ℝ (fun y => γ y (i.removeNth v)) Hs z (v i))
        Hs b.addHaar := IntegrableOn.of_forall_sdiff_eq_zero h1
      (hHs ▸ (𝓡∂ (k + 1)).isClosed_range.measurableSet) fun z hz => by rw [hz0 i z hz.1 hz.2]; rfl
    have h3 : IntegrableOn (fun z => fderiv ℝ (fun y => γ y (i.removeNth v)) z (v i)) O b.addHaar :=
      (h2.mono_set fun z hz => show (0 : ℝ) ≤ z 0 from le_of_lt hz).congr_fun (fun z hz => by
        have hn : Hs ∈ 𝓝 z :=
          mem_of_superset (hOo.mem_nhds hz) fun y hy => show (0 : ℝ) ≤ y 0 from le_of_lt hy
        show fderivWithin ℝ (fun y => γ y (i.removeNth v)) Hs z (v i) = _
        rw [fderivWithin_of_mem_nhds hn]) hOo.measurableSet
    rcases neg_one_pow_eq_or ℤ (i : ℕ) with h | h <;> simp only [h, one_smul, neg_smul]
    exacts [h3, h3.neg]
  rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hOo.measurableSet hUpos fun z hz => ?_]
  · rw [integral_finsetSum _ fun i _ => hint i, Fin.sum_univ_succ, Finset.sum_eq_zero (f := fun i : Fin k =>
      ∫ z in O, (-1 : ℤ) ^ (i.succ : ℕ) •
        fderiv ℝ (fun y => γ y (i.succ.removeNth v)) z (v i.succ) ∂b.addHaar) fun i _ => ?_, add_zero]
    · have hvol : b.addHaar = volume :=
        (Basis.addHaar_reindex _ _).trans (EuclideanSpace.basisFun (Fin (k + 1)) ℝ).addHaar_eq_volume
      simp only [Fin.val_zero, pow_zero, one_smul]
      rw [hvol, setIntegral_halfSpace_fderiv_single_zero (hfi 0) hC fun z _ hzC => by
        rw [hγ0 z hzC]; rfl, neg_inj]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := wallInclusion k ⁻¹' e.target)
        fun y hy => by
          rw [hγdef, indicator_of_notMem (show wallInclusion k y ∉ e.target from hy)]; rfl]
      have hmT : MeasurableSet (wallInclusion k ⁻¹' e.target) :=
        (wallInclusion k).continuous.measurable (measurableSet_extChartAt_target (𝓡∂ (k + 1)) c)
      refine setIntegral_congr_fun hmT fun y hy => ?_
      rw [hγdef, indicator_of_mem (show wallInclusion k y ∈ e.target from hy)]
      show ε (wallInclusion k y) • β (wallInclusion k y) _ = _
      rw [formInChart_apply]
      simp [ε, v, b, Basis.reindex_apply, EuclideanSpace.basisFun_apply, Fin.removeNth_zero,
        Fin.tail]
      rfl
    · have h0' : ∫ z in O, fderiv ℝ (fun y => γ y (i.succ.removeNth v)) z (v i.succ) ∂b.addHaar = 0 :=
        setIntegral_fderiv_single_eq_zero (hfi i.succ) hC (fun z _ hzC => by rw [hγ0 z hzC]; rfl)
          i.succ fun hi => absurd hi (Fin.succ_ne_zero i)
      rcases neg_one_pow_eq_or ℤ (i.succ : ℕ) with h | h <;> simp only [h, one_smul, neg_smul,
        integral_neg, h0', neg_zero]
  · refine Finset.sum_eq_zero fun i _ => ?_
    have hzH : z ∈ Hs := show (0 : ℝ) ≤ z 0 from le_of_lt hz.1
    have hzC : z ∉ e '' K := by
      rintro ⟨x, hx, rfl⟩
      refine hz.2 (mem_interior_target (hKc hx) fun hb => ?_)
      exact (ne_of_gt (show (0 : ℝ) < e x 0 from hz.1))
        ((isBoundaryPoint_iff_extChartAt_apply_zero (hKc hx)).1 hb)
    have hn : Hs ∈ 𝓝 z :=
      mem_of_superset (hOo.mem_nhds hz.1) fun y hy => show (0 : ℝ) ≤ y 0 from le_of_lt hy
    rw [← fderivWithin_of_mem_nhds hn, hz0 i z hzH hzC]
    simp

/-- Stokes' theorem for a tangentially zero form with support in one chart. -/
theorem integral_extDeriv_eq_zero_of_tangential_of_subset_source
    (o : Orientation (𝓡∂ (k + 1)) M)
    {η : (x : M) → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin k]→L[ℝ] F}
    (hη : IsSmoothForm (𝓡∂ (k + 1)) η)
    (hb : ∀ x ∈ (𝓡∂ (k + 1)).boundary M, ∀ v : Fin k → EuclideanSpace ℝ (Fin (k + 1)),
      (∀ i, v i 0 = 0) → η x v = 0)
    {c : M} {K : Set M} (hK : IsCompact K) (hKc : K ⊆ (extChartAt (𝓡∂ (k + 1)) c).source)
    (h0 : ∀ x ∉ K, η x = 0) :
    integral (𝓡∂ (k + 1)) o (extDeriv (𝓡∂ (k + 1)) η) = 0 := by
  rw [integral_extDeriv_eq_wall_integral_of_subset_source o hη hK hKc h0, neg_eq_zero]
  refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
  have hs := (extChartAt (𝓡∂ (k + 1)) c).map_target hy
  have hbd : (𝓡∂ (k + 1)).IsBoundaryPoint ((extChartAt (𝓡∂ (k + 1)) c).symm (wallInclusion k y)) := by
    rw [isBoundaryPoint_iff_extChartAt_apply_zero hs, (extChartAt (𝓡∂ (k + 1)) c).right_inv hy]
    exact wallInclusion_apply_zero y
  rw [hb _ hbd _ fun i => Circle.tangentCoordChange_symm_apply_zero hs hbd
    (by simp [Fin.succ_ne_zero, eq_comm (a := (0 : Fin (k + 1)))]), smul_zero]

/-- **Stokes' theorem for forms that vanish on the vectors tangent to the boundary.** -/
theorem integral_extDeriv_eq_zero_of_tangential (o : Orientation (𝓡∂ (k + 1)) M)
    {η : (x : M) → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin k]→L[ℝ] F}
    (hη : IsSmoothForm (𝓡∂ (k + 1)) η)
    (hb : ∀ x ∈ (𝓡∂ (k + 1)).boundary M, ∀ v : Fin k → EuclideanSpace ℝ (Fin (k + 1)),
      (∀ i, v i 0 = 0) → η x v = 0) :
    integral (𝓡∂ (k + 1)) o (extDeriv (𝓡∂ (k + 1)) η) = 0 := by
  classical
  set ρ := (chartPartition (𝓡∂ (k + 1)) M).1
  set S := (ρ.locallyFinite.finite_nonempty_of_compact).toFinset
  set ζ : M → (x : M) → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin k]→L[ℝ] F := fun c x => ρ c x • η x
  have hζ : ∀ c, IsSmoothForm (𝓡∂ (k + 1)) (ζ c) := fun c =>
    IsSmoothForm.bilinear_comp (ContinuousLinearMap.lsmul ℝ ℝ) (ρ c).contMDiff hη
  have hone : ∀ c, integral (𝓡∂ (k + 1)) o (extDeriv (𝓡∂ (k + 1)) (ζ c)) = 0 := fun c => by
    refine integral_extDeriv_eq_zero_of_tangential_of_subset_source o (hζ c) (c := c)
      (fun x hx w hw => ?_) ((isClosed_tsupport (ρ c)).isCompact)
      (chartPartition_isSubordinate (𝓡∂ (k + 1)) c) fun x hx => ?_
    · show ρ c x • η x w = 0
      rw [hb x hx w hw, smul_zero]
    · show ρ c x • η x = 0
      rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  have hsum : ∀ T : Finset M, IsSmoothForm (𝓡∂ (k + 1)) (∑ c ∈ T, ζ c) ∧
      integral (𝓡∂ (k + 1)) o (extDeriv (𝓡∂ (k + 1)) (∑ c ∈ T, ζ c)) = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨by simpa using isSmoothForm_zero, ?_⟩
      have h := Manifold.extDeriv_smul (I := (𝓡∂ (k + 1))) (0 : ℝ)
        (0 : (x : M) → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin k]→L[ℝ] F)
      rw [zero_smul, zero_smul] at h
      rw [Finset.sum_empty, h]
      rw [Manifold.integral]
      split_ifs
      · refine finsum_eq_zero_of_forall_eq_zero fun c => ?_
        refine setIntegral_eq_zero_of_forall_eq_zero fun y _ => ?_
        exact smul_zero _
      · rfl
    | insert c T hc ih =>
      rw [Finset.sum_insert hc]
      refine ⟨(hζ c).add ih.1, ?_⟩
      have h : extDeriv (𝓡∂ (k + 1)) (ζ c + ∑ d ∈ T, ζ d) =
          fun x => extDeriv (𝓡∂ (k + 1)) (ζ c) x + extDeriv (𝓡∂ (k + 1)) (∑ d ∈ T, ζ d) x :=
        funext fun x => extDeriv_add_apply ((hζ c).differentiableWithinAt x)
          (ih.1.differentiableWithinAt x)
      rw [h, integral_add_of_continuousInCharts (𝓡∂ (k + 1)) o (hζ c).extDeriv.continuousInCharts
        ih.1.extDeriv.continuousInCharts finrank_euclideanSpace_fin.symm, hone c, ih.2, add_zero]
  have htot : η = ∑ c ∈ S, ζ c := by
    funext x
    rw [Finset.sum_apply]
    show η x = ∑ c ∈ S, ρ c x • η x
    have hone' : ∑ᶠ c, ρ c x = 1 := ρ.sum_eq_one (mem_univ x)
    rw [← Finset.sum_smul, ← finsum_eq_sum_of_support_subset (s := S) _ (fun c hc =>
      (Set.Finite.mem_toFinset _).2 ⟨x, hc⟩), hone', one_smul]
  rw [htot]
  exact (hsum S).2

end Manifold
