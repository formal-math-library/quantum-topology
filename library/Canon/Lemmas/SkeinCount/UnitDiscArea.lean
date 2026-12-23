/-
The area of the unit disc.
-/
import Canon.Geometry.Manifold.TwoFormPullback
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.FlatKahlerPlane
import Canon.Lemmas.Manifold.Integral.Continuity
import Canon.Lemmas.Manifold.Integral.Properties
import Canon.Lemmas.Manifold.Integral.SupportParametrization
import Canon.Lemmas.SkeinCount.DiscModel
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The area of the unit disc

The closed unit disc has the area `π`: off its boundary it is parametrised by the upper half-plane,
through the inverse Cayley transform, whose image is the open disc.

## Main results

* `SkeinsOnBranes.Disc.integral_area`: the integral of `dx ∧ dy` over the closed unit disc.
-/

noncomputable section

open Canon.Models.CayleyDisc MeasureTheory Metric Module Set
open Manifold.FlatKahlerPlane (area area_apply symplectic)
open scoped Manifold ContDiff Real

namespace SkeinsOnBranes.Disc

/-- The open half-plane. -/
def openHalf : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | 0 < v 0}

theorem isOpen_openHalf : IsOpen openHalf :=
  isOpen_lt continuous_const (by fun_prop)

theorem im_planeEquiv (v : EuclideanSpace ℝ (Fin 2)) : (planeEquiv v).im = v 0 := by
  rw [planeEquiv_apply, planeCoord_apply]

/-- The inverse Cayley transform in the coordinates of the half-plane. -/
def cayleyPlane (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planeEquiv.symm (invCayley true (planeEquiv v))

/-- The coordinates are an isometry. -/
theorem norm_planeEquiv (v : EuclideanSpace ℝ (Fin 2)) : ‖planeEquiv v‖ = ‖v‖ := by
  rw [planeEquiv_apply, planeCoord_apply, Complex.norm_eq_sqrt_sq_add_sq, EuclideanSpace.norm_eq,
    Fin.sum_univ_two]
  simp [add_comm]

/-- The image is the open disc. -/
theorem image_cayleyPlane : cayleyPlane '' openHalf = ball 0 1 := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    have h0 : 0 < (planeEquiv v).im := (im_planeEquiv v).symm ▸ hv
    rw [mem_ball_zero_iff, ← norm_planeEquiv, cayleyPlane, ContinuousLinearEquiv.apply_symm_apply,
      norm_invCayley, div_lt_one (norm_pos_iff.2 (add_I_ne_zero h0.le)),
      ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
    simp [Complex.normSq_apply]
    nlinarith
  · intro hx
    have h1 : ‖planeEquiv x‖ < 1 := by rwa [norm_planeEquiv, ← mem_ball_zero_iff]
    have hne : planeEquiv x ≠ centre true := fun h => by
      rw [h, norm_centre] at h1
      exact lt_irrefl _ h1
    refine ⟨planeEquiv.symm (cayley true (planeEquiv x)), ?_, ?_⟩
    · show 0 < (planeEquiv.symm (cayley true (planeEquiv x))) 0
      rw [← im_planeEquiv, ContinuousLinearEquiv.apply_symm_apply, im_cayley]
      exact div_pos (by nlinarith [norm_nonneg (planeEquiv x)])
        (pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hne.symm)) 2)
    · rw [cayleyPlane, ContinuousLinearEquiv.apply_symm_apply, invCayley_cayley hne,
        ContinuousLinearEquiv.symm_apply_apply]

/-- The inverse Cayley transform is injective on the half-plane. -/
theorem injOn_cayleyPlane : InjOn cayleyPlane openHalf := fun v hv w hw h => by
  have h' := congrArg (cayley true) (planeEquiv.symm.injective h)
  have h0 {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ openHalf) : 0 ≤ (planeEquiv v).im :=
    ((im_planeEquiv v).symm ▸ hv : (0 : ℝ) < _).le
  rwa [(cayley_invCayley (add_I_ne_zero (h0 hv))).2, (cayley_invCayley (add_I_ne_zero (h0 hw))).2,
    planeEquiv.injective.eq_iff] at h'

/-- The factor by which the inverse Cayley transform stretches at `v`. -/
def slope (v : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  centre true * (2 * Complex.I) / (planeEquiv v + Complex.I) ^ 2

theorem hasFDerivAt_cayley {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ openHalf) :
    HasFDerivAt (fun v => invCayley true (planeEquiv v))
      ((((ContinuousLinearMap.toSpanSingleton ℂ (slope v)).restrictScalars ℝ : ℂ →L[ℝ] ℂ)).comp
        (planeEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)) v := by
  have h0 : 0 < (planeEquiv v).im := (im_planeEquiv v).symm ▸ hv
  exact ((hasDerivAt_invCayley (add_I_ne_zero h0.le)).hasFDerivAt.restrictScalars ℝ).comp v
    planeEquiv.hasFDerivAt

/-- A chart covers the half-plane. -/
theorem extChartAt_target (p : Surface) : (extChartAt (𝓡∂ 2) p).target = {v | 0 ≤ v 0} := by
  rw [_root_.extChartAt_target, chartAt_eq, chart_target, preimage_univ, univ_inter,
    range_modelWithCornersEuclideanHalfSpace]

theorem val_extChartAt_symm (p : Surface) {v : EuclideanSpace ℝ (Fin 2)} (hv : 0 ≤ v 0) :
    val ((extChartAt (𝓡∂ 2) p).symm v) = invCayley (index p) (planeEquiv v) :=
  writtenInExtChartAt_val p (range_modelWithCornersEuclideanHalfSpace 2 ▸ hv)

/-- The disc parametrised by the half-plane. -/
def param (v : EuclideanSpace ℝ (Fin 2)) : Surface :=
  (extChartAt (𝓡∂ 2) middle).symm v

theorem val_param {v : EuclideanSpace ℝ (Fin 2)} (hv : 0 ≤ v 0) :
    val (param v) = invCayley true (planeEquiv v) := by
  rw [param, val_extChartAt_symm _ hv, index_middle]

theorem mdifferentiableAt_param {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ openHalf) :
    MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) param v := by
  refine ((contMDiffOn_extChartAt_symm (n := ∞) middle).contMDiffAt ?_).mdifferentiableAt (by simp)
  rw [extChartAt_target]
  exact Filter.mem_of_superset (isOpen_openHalf.mem_nhds hv) fun w hw => (show 0 < w 0 from hw).le

/-- The parametrisation covers the open disc. -/
theorem mem_image_param {p : Surface} (hp : ‖val p‖ < 1) : p ∈ param '' openHalf := by
  have hx : planeEquiv.symm (val p) ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rwa [mem_ball_zero_iff, ← norm_planeEquiv, ContinuousLinearEquiv.apply_symm_apply]
  obtain ⟨v, hv, h⟩ := image_cayleyPlane.symm.subset hx
  exact ⟨v, hv, val_injective ((val_param (le_of_lt hv)).trans (planeEquiv.symm.injective h))⟩

/-- The pulled back area of two vectors of the half-plane. -/
theorem area_param {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ openHalf)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    Manifold.pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, ℂ) val symplectic.toFun (param v)
      ![mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) param v x,
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) param v y] =
      Complex.normSq (slope v) * (x 1 * y 0 - x 0 * y 1) := by
  have h1 : HasFDerivAt (val ∘ param) _ v := (hasFDerivAt_cayley hv).congr_of_eventuallyEq <|
    Filter.eventuallyEq_of_mem (isOpen_openHalf.mem_nhds hv) fun w hw => val_param (le_of_lt hw)
  have h2 (x : EuclideanSpace ℝ (Fin 2)) : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) val (param v)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) param v x) = planeEquiv x * slope v :=
    (DFunLike.congr_fun (((contMDiff_val.mdifferentiable (by simp)) _).hasMFDerivAt.comp v
      (mdifferentiableAt_param hv).hasMFDerivAt).mfderiv x).symm.trans
        (DFunLike.congr_fun h1.hasMFDerivAt.mfderiv x)
  refine Eq.trans (congrArg area (a₂ := ![planeEquiv x * slope v, planeEquiv y * slope v])
    (funext (Fin.forall_fin_two.2 ⟨h2 x, h2 y⟩))) ?_
  simp only [area_apply, planeEquiv_apply, planeCoord_apply, Complex.mul_re, Complex.mul_im,
    Complex.normSq_apply]
  ring

/-- The pulled back area is non-negative on positive bases. -/
theorem area_nonneg (p : Surface)
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)))
    (hb : b.orientation = boundaryFrame.orientation) :
    0 ≤ Manifold.pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, ℂ) val symplectic.toFun p
      fun i => b (Fin.cast finrank_euclideanSpace_fin.symm i) := by
  have h2 : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  let f := (Manifold.pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, ℂ) val symplectic.toFun
    p).toAlternatingMap.domDomCongr (finCongr h2.symm)
  have h1 : f ⇑b = f ⇑boundaryFrame * boundaryFrame.det ⇑b :=
    DFunLike.congr_fun (f.eq_smul_basis_det boundaryFrame) ⇑b
  refine (mul_nonneg ?_ ((boundaryFrame.orientation_eq_iff_det_pos b).1 hb.symm).le).trans_eq h1.symm
  refine (Complex.normSq_nonneg (scale (index p) (val p))).trans_eq (Eq.symm ?_)
  refine Eq.trans (congrArg area (a₂ := ![scale (index p) (val p) * 1,
    scale (index p) (val p) * Complex.I]) (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))) ?_
  · refine (mfderiv_val p _).trans (congrArg _ (Eq.trans (congrArg planeEquiv ?_)
      planeEquiv_single_one))
    exact (Basis.reindex_apply _ _ _).trans (EuclideanSpace.basisFun_apply _ _ 1)
  · refine (mfderiv_val p _).trans (congrArg _ (Eq.trans (congrArg planeEquiv ?_)
      planeEquiv_single_zero))
    exact (Basis.reindex_apply _ _ _).trans (EuclideanSpace.basisFun_apply _ _ 0)
  · rw [area_apply, Complex.normSq_apply]
    simp

/-- The area stretched by the parametrisation. -/
theorem integral_normSq_slope : ∫ v in openHalf, Complex.normSq (slope v) = π := by
  have hv : volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = π := by
    rw [Measure.real, InnerProductSpace.volume_ball_of_dim_even (k := 1) (by simp)]
    simp [Real.pi_nonneg]
  have h := integral_image_eq_integral_abs_det_fderiv_smul (f := cayleyPlane) volume
    isOpen_openHalf.measurableSet (fun v hv =>
      (planeEquiv.symm.hasFDerivAt.comp v (hasFDerivAt_cayley hv)).hasFDerivWithinAt)
    injOn_cayleyPlane fun _ => (1 : ℝ)
  rw [image_cayleyPlane] at h
  refine (setIntegral_congr_fun isOpen_openHalf.measurableSet fun v _ => ?_).trans
    (h.symm.trans ((setIntegral_const 1).trans ?_))
  · have e : (((planeEquiv.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
        (((ContinuousLinearMap.toSpanSingleton ℂ (slope v)).restrictScalars ℝ).comp
          (planeEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ))) :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
        (planeEquiv.symm.toLinearEquiv : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∘ₗ
          (((ContinuousLinearMap.toSpanSingleton ℂ (slope v)).restrictScalars ℝ : ℂ →L[ℝ] ℂ) :
            ℂ →ₗ[ℝ] ℂ) ∘ₗ
            (planeEquiv.symm.toLinearEquiv.symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ) :=
      LinearMap.ext fun _ => rfl
    show _ = |LinearMap.det _| • (1 : ℝ)
    rw [e, LinearMap.det_conj, det_mul_complex, smul_eq_mul, mul_one,
      abs_of_nonneg (Complex.normSq_nonneg _)]
    simp
  · rw [hv, smul_eq_mul, mul_one]

/-- **The area of the unit disc.** -/
theorem integral_area : Manifold.integral (𝓡∂ 2) orientation
    (Manifold.pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, ℂ) val symplectic.toFun) = π := by
  have hα : Manifold.ContinuousInCharts (𝓡∂ 2)
      (Manifold.pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, ℂ) val symplectic.toFun) :=
    (((Manifold.isSmoothForm_self_iff (E := ℂ) fun _ => area).2 contDiff_const).pullback
      contMDiff_val).continuousInCharts
  have h2 : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).reindex (finCongr h2.symm)
  rw [Manifold.integral_eq_setIntegral_of_null (𝓡∂ 2) orientation hα h2.symm
    b.toBasis isOpen_openHalf.measurableSet (fun v hv => mdifferentiableAt_param hv)
    ?_ ?_, b.addHaar_eq_volume]
  · refine (setIntegral_congr_fun isOpen_openHalf.measurableSet fun v hv => ?_).trans
      integral_normSq_slope
    have key : Manifold.pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, ℂ) val symplectic.toFun (param v) (fun i =>
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) param v (b (finCongr h2.symm i))) =
          -Complex.normSq (slope v) := by
      refine Eq.trans (congrArg _ (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)))
        ((area_param hv (b (finCongr h2.symm 0)) (b (finCongr h2.symm 1))).trans ?_)
      simp [b]
    refine (Manifold.frameSign_mul_eq_abs (V := EuclideanSpace ℝ (Fin 2)) (by simp) rfl
      boundaryFrame.orientation ((Manifold.pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, ℂ) val symplectic.toFun
        (param v)).toAlternatingMap.domDomCongr (finCongr h2.symm))
      (area_nonneg _) fun i => mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) param v (b i)).trans ?_
    exact (congrArg abs key).trans (by rw [abs_neg, abs_of_nonneg (Complex.normSq_nonneg _)])
  · exact fun v hv w hw h => injOn_cayleyPlane hv hw (congrArg planeEquiv.symm
      ((val_param (le_of_lt hv)).symm.trans ((congrArg val h).trans (val_param (le_of_lt hw)))))
  · intro p
    rw [b.addHaar_eq_volume]
    let f : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
    refine measure_mono_null (t := LinearMap.ker f.toLinearMap) (fun v hv => ?_)
      (Measure.addHaar_submodule _ _ fun h => ?_)
    · obtain ⟨h0, -, h1⟩ := hv
      rw [extChartAt_target] at h0
      refine le_antisymm (not_lt.1 fun h => h1 (mem_image_param ?_)) h0
      have h2 := image_cayleyPlane.subset (mem_image_of_mem _ (show v ∈ openHalf from h))
      rw [val_extChartAt_symm p h0, norm_invCayley]
      rwa [mem_ball_zero_iff, ← norm_planeEquiv, cayleyPlane,
        ContinuousLinearEquiv.apply_symm_apply, norm_invCayley] at h2
    · have : f (EuclideanSpace.single 0 1) = 0 := LinearMap.mem_ker.1 (h ▸ Submodule.mem_top)
      simp [f] at this

end SkeinsOnBranes.Disc
