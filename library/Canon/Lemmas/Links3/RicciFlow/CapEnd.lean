/-
The curvature of the cylindrical end of the standard cap.
-/
import Canon.Lemmas.Links3.RicciFlow.IndexNotation
import Canon.Lemmas.Riemannian.Surgery.Necks.SurgeryCap
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.CapManifold
import Canon.Published3.Riemannian.PullbackMetric

/-!
# The end of the standard cap

Outside the unit ball the standard cap is the round cylinder of scalar curvature one. Its scalar
curvature is constant there, and its Ricci tensor has the eigenvalues `0`, `1/2`, `1/2`.

* `Published3.RicciFlow.pullbackMetric_cap`: dilations pull the end back to the cylinder.
* `Published3.RicciFlow.scalarCurvatureAt_cap`, `gradientNormSqAt_cap`, `laplaceBeltrami_cap`,
  `ricciNormSqAt_cap`.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Bundle Riemannian.Coord Filter

namespace Published3.RicciFlow

set_option maxSynthPendingDepth 3

open _root_.Riemannian.StandardCap (capMetric capCoord isMetricOn_capCoord)
open _root_.Riemannian.Surgery (cylinder cylinder_apply capCoord_eq_cylinder)
open _root_.Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {x : Space 3}

/-- The coordinate expression of the standard cap. -/
theorem chartMetric_cap (x : Space 3) :
    chartMetric (capMetric 3).inner (chartAt (Space 3) x) = capCoord :=
  funext fun y => _root_.Riemannian.StandardCap.isLocalMetric_capCoord.chartMetric_metric
    (chart_mem_atlas _ x) (by simp only [chartAt_self_eq]; trivial)

/-- Near a point outside the unit ball the cap is the cylinder. -/
theorem capCoord_eventuallyEq (hx : 1 < ‖x‖) : capCoord =ᶠ[𝓝 x] (cylinder : Space 3 → _) := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with z hz
  exact capCoord_eq_cylinder (le_of_lt hz)

/-- A dilation pulls the end of the cap back to the cylinder. -/
theorem pullbackMetric_cap {c : ℝ} (hx : 1 ≤ ‖c • x‖) :
    Riemannian.pullbackMetric (capMetric 3) (fun z : Space 3 => c • z) x = cylinder x := by
  have hd : mfderiv (𝓡 3) (𝓡 3) (fun z : Space 3 => c • z) x =
      c • ContinuousLinearMap.id ℝ (Space 3) := by
    rw [mfderiv_eq_fderiv]
    exact ((hasFDerivAt_id x).const_smul c).fderiv
  have hn := one_pos.trans_le hx
  rw [norm_smul, Real.norm_eq_abs] at hn
  have hc : |c| ≠ 0 := (pos_of_mul_pos_left hn (norm_nonneg x)).ne'
  have h0 : ‖x‖ ≠ 0 := (pos_of_mul_pos_right hn (abs_nonneg c)).ne'
  ext u v
  change (capMetric 3).inner (c • x) (mfderiv (𝓡 3) (𝓡 3) (fun z : Space 3 => c • z) x u)
    (mfderiv (𝓡 3) (𝓡 3) (fun z : Space 3 => c • z) x v) = _
  rw [hd]
  change capCoord (c • x) (c • u) (c • v) = _
  rw [capCoord_eq_cylinder hx, cylinder_apply, cylinder_apply, norm_smul, Real.norm_eq_abs,
    real_inner_smul_left, real_inner_smul_right]
  field_simp
  rw [sq_abs]

/-- Outside the unit ball the Ricci tensor of the cap is that of the cylinder. -/
private theorem ric_cap (hx : 1 < ‖x‖) (i j : Fin 3) :
    ric capCoord i j x = ric (cylinder : Space 3 → _) i j x := by
  simp only [ric, riem, _root_.Riemannian.LocalModels.curvature_congr (capCoord_eventuallyEq hx)]

/-- Outside the unit ball the inverse of the metric tensor is that of the cylinder. -/
private theorem ginv_cap (hx : 1 < ‖x‖) (i j : Fin 3) :
    ginv capCoord i j x = if i = j then ‖x‖ ^ 2 / 2 else 0 := by
  have h0 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (one_pos.trans hx).ne'
  have hgram : gram capCoord x = (2 / ‖x‖ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    simp [gram, capCoord_eq_cylinder hx.le, cylinder_apply, Matrix.one_apply,
      EuclideanSpace.inner_single_left]
  have hinv : (gram capCoord x)⁻¹ = (‖x‖ ^ 2 / 2) • 1 := Matrix.inv_eq_right_inv (by
    rw [hgram, smul_mul_smul_comm, one_mul, show (2 / ‖x‖ ^ 2) * (‖x‖ ^ 2 / 2) = (1 : ℝ) by
      field_simp, one_smul])
  rw [ginv, hinv]
  simp [Matrix.one_apply]

/-- Outside the unit ball the scalar curvature of the cap is one. -/
theorem scalarCurvatureAt_cap (hx : 1 < ‖x‖) :
    Riemannian.scalarCurvatureAt (capMetric 3) x = 1 := by
  have h0 : x ≠ 0 := norm_pos_iff.1 (one_pos.trans hx)
  rw [← scal_eq_scalarCurvatureAt, _root_.Riemannian.Global.scal, _root_.Riemannian.Global.chartG,
    chartMetric_cap]
  change scal capCoord x = 1
  rw [← _root_.Riemannian.Surgery.scal_cylinder h0]
  have hg (i j : Fin 3) : ginv capCoord i j x = ginv (cylinder : Space 3 → _) i j x := by
    rw [ginv, ginv, gram, gram, capCoord_eq_cylinder hx.le]
  simp only [scal, hg, ric_cap hx]

/-- Near a point outside the unit ball the scalar curvature is constant. -/
theorem scalarCurvatureAt_cap_eventuallyEq (hx : 1 < ‖x‖) :
    Riemannian.scalarCurvatureAt (capMetric 3) =ᶠ[𝓝 x] fun _ => 1 := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with z hz
  exact scalarCurvatureAt_cap hz

/-- Outside the unit ball the gradient of the scalar curvature vanishes. -/
theorem gradientNormSqAt_cap (hx : 1 < ‖x‖) :
    Riemannian.gradientNormSqAt (capMetric 3)
      (Riemannian.scalarCurvatureAt (capMetric 3)) x = 0 := by
  rw [Riemannian.gradientNormSqAt, chartAt_self_eq]
  change fderiv ℝ (Riemannian.scalarCurvatureAt (capMetric 3)) x _ = 0
  rw [(scalarCurvatureAt_cap_eventuallyEq hx).fderiv_eq]
  simp

/-- Outside the unit ball the Laplacian of the scalar curvature vanishes. -/
theorem laplaceBeltrami_cap (hx : 1 < ‖x‖) :
    Riemannian.laplaceBeltrami (capMetric 3)
      (Riemannian.scalarCurvatureAt (capMetric 3)) x = 0 := by
  have h := scalarCurvatureAt_cap_eventuallyEq hx
  rw [Riemannian.laplaceBeltrami, chartAt_self_eq]
  change Riemannian.laplacian _ (Riemannian.scalarCurvatureAt (capMetric 3)) x = 0
  simp only [Riemannian.laplacian, Riemannian.hessian, h.fderiv_eq, h.fderiv.fderiv_eq]
  simp

/-- Outside the unit ball the squared norm of the Ricci tensor is one half. -/
theorem ricciNormSqAt_cap (hx : 1 < ‖x‖) : Riemannian.ricciNormSqAt (capMetric 3) x = 1 / 2 := by
  have h0 : x ≠ 0 := norm_pos_iff.1 (one_pos.trans hx)
  have hs : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h0)
  rw [← ricNormSq_eq_ricciNormSqAt, _root_.Riemannian.Global.ricNormSq,
    _root_.Riemannian.Global.chartG, chartMetric_cap]
  change tensorInner capCoord (ric capCoord) (ric capCoord) x = 1 / 2
  have hsum : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [tensorInner, ginv_cap hx, ric_cap hx, ← _root_.Riemannian.Global.ricci_eq_ric,
    _root_.Riemannian.Neck.ricci_cylinder h0, ite_mul, mul_ite, zero_mul, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp [Fin.sum_univ_three, EuclideanSpace.inner_single_right]
  rw [hsum] at hs ⊢
  field_simp
  ring

end Published3.RicciFlow
