/-
Restricting a chart of a surface to a round ball and reparametrising it onto the plane.
-/
import Canon.Lemmas.Skein.SignedHeight.BaseSign
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The chart of a surface over a round ball, onto the plane

Fibre charts (`Skein.Fibred.IsFibreChart`) live over charts of the surface onto the whole plane.
To obtain such a chart from a chart `e` of the surface whose image contains the round ball
`ball c r`, restrict `e` to the preimage of the ball and compose it with the radial
diffeomorphism of the ball onto the plane (the inverse of `OpenPartialHomeomorph.univBall c r`).
The result, `Skein.SignedHeight.ballChart e c r`, is smooth if `e` is, and the change of charts
from `e` preserves the orientation of the plane.

## Main results

* `Skein.SignedHeight.ballChart_source`, `ballChart_target`: the domain is the preimage of the
  ball, and the chart is onto the plane.
* `Skein.SignedHeight.IsSmoothChart.ballChart`: the chart is smooth.
* `Skein.SignedHeight.det_fderiv_univBall_symm_pos`: the radial diffeomorphism of a ball onto the
  plane has positive Jacobian determinant.
* `Skein.SignedHeight.baseSign_ballChart`: the change of charts from `e` has sign `1`.
* `Skein.SignedHeight.ballChart_zero_apply`, `norm_ballChart_zero_le_iff`: for the ball around
  the origin the chart is `y ↦ (√(r² - ‖e y‖²))⁻¹ • e y`, and it maps the preimage of the closed
  unit disc onto a round closed disc.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

noncomputable section

namespace Skein.SignedHeight

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H' F] {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}

/-! ### The radial diffeomorphism of a ball onto the plane -/

/-- The radial diffeomorphism of the plane onto a ball, in terms of the one onto the unit
ball. -/
theorem univBall_apply (c : EuclideanSpace ℝ (Fin 2)) (hr : 0 < r)
    (w : EuclideanSpace ℝ (Fin 2)) :
    OpenPartialHomeomorph.univBall c r w = r • OpenPartialHomeomorph.univUnitBall w + c := by
  unfold OpenPartialHomeomorph.univBall
  split_ifs
  rfl

/-- The radial diffeomorphism of a ball onto the plane, in terms of the one of the unit ball. -/
theorem univBall_symm_apply (c : EuclideanSpace ℝ (Fin 2)) (hr : 0 < r)
    (v : EuclideanSpace ℝ (Fin 2)) :
    (OpenPartialHomeomorph.univBall c r).symm v =
      OpenPartialHomeomorph.univUnitBall.symm (r⁻¹ • (v - c)) := by
  unfold OpenPartialHomeomorph.univBall
  split_ifs
  rfl

/-- The differential at the origin of the radial diffeomorphism of the plane onto a ball is the
homothety of ratio the radius. -/
theorem hasFDerivAt_univBall_zero (c : EuclideanSpace ℝ (Fin 2)) (hr : 0 < r) :
    HasFDerivAt (OpenPartialHomeomorph.univBall c r : EuclideanSpace ℝ (Fin 2) → _)
      (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 0 := by
  have ha : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 2) => (√(1 + ‖w‖ ^ 2))⁻¹) 0 := by
    have h1 : ContDiff ℝ 1 fun w : EuclideanSpace ℝ (Fin 2) => 1 + ‖w‖ ^ 2 :=
      contDiff_const.add (contDiff_norm_sq ℝ)
    have h2 : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 2) => √(1 + ‖w‖ ^ 2)) 0 :=
      (h1.differentiable (by simp) 0).sqrt (by simp)
    exact h2.inv (by simp)
  have h3 := ha.hasFDerivAt.smul (hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin 2)))
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    Real.sqrt_one, inv_one, one_smul, id_eq, ContinuousLinearMap.smulRight_zero, add_zero] at h3
  have h4 : (OpenPartialHomeomorph.univBall c r : EuclideanSpace ℝ (Fin 2) → _) =
      fun w => r • ((√(1 + ‖w‖ ^ 2))⁻¹ • w) + c := by
    funext w
    rw [univBall_apply c hr, OpenPartialHomeomorph.univUnitBall_apply]
  rw [h4]
  exact (h3.const_smul r).add_const c

/-- The product of the Jacobian determinants of the radial diffeomorphism of a ball onto the
plane and of its inverse at corresponding points is `1`. -/
theorem det_fderiv_univBall_symm_mul (c : EuclideanSpace ℝ (Fin 2)) (hr : 0 < r)
    (w : EuclideanSpace ℝ (Fin 2)) :
    (fderiv ℝ (OpenPartialHomeomorph.univBall c r).symm
        (OpenPartialHomeomorph.univBall c r w)).det *
      (fderiv ℝ (OpenPartialHomeomorph.univBall c r) w).det = 1 := by
  have hw : OpenPartialHomeomorph.univBall c r w ∈ ball c r := by
    rw [← OpenPartialHomeomorph.univBall_target c hr]
    exact (OpenPartialHomeomorph.univBall c r).map_source
      (by rw [OpenPartialHomeomorph.univBall_source]; trivial)
  have h1 : DifferentiableAt ℝ (OpenPartialHomeomorph.univBall c r).symm
      (OpenPartialHomeomorph.univBall c r w) :=
    ((OpenPartialHomeomorph.contDiffOn_univBall_symm (n := 1)).contDiffAt
      (isOpen_ball.mem_nhds hw)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (OpenPartialHomeomorph.univBall c r) w :=
    (OpenPartialHomeomorph.contDiff_univBall (n := 1)).differentiable (by simp) w
  have h3 : (OpenPartialHomeomorph.univBall c r).symm ∘ (OpenPartialHomeomorph.univBall c r) =
      id := by
    funext w
    exact (OpenPartialHomeomorph.univBall c r).left_inv
      (by rw [OpenPartialHomeomorph.univBall_source]; trivial)
  have h4 := fderiv_comp w h1 h2
  rw [h3, fderiv_id] at h4
  have h5 := congrArg ContinuousLinearMap.det h4
  rw [show (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).det = 1 from LinearMap.det_id]
    at h5
  rw [h5]
  exact (LinearMap.det_comp _ _).symm

/-- **The radial diffeomorphism of a ball onto the plane preserves orientation**: its Jacobian
determinant is positive. -/
theorem det_fderiv_univBall_symm_pos (hr : 0 < r) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ ball c r) : 0 < (fderiv ℝ (OpenPartialHomeomorph.univBall c r).symm v).det := by
  set f : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun v => (fderiv ℝ (OpenPartialHomeomorph.univBall c r).symm v).det with hf
  have hcont : ContinuousOn f (ball c r) :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      ((OpenPartialHomeomorph.contDiffOn_univBall_symm (n := 1)).continuousOn_fderiv_of_isOpen
        isOpen_ball (by simp))
  have hne : ∀ u ∈ ball c r, f u ≠ 0 := by
    intro u hu h0
    have hu' : u ∈ (OpenPartialHomeomorph.univBall c r).target := by
      rw [OpenPartialHomeomorph.univBall_target c hr]; exact hu
    have h1 := det_fderiv_univBall_symm_mul c hr ((OpenPartialHomeomorph.univBall c r).symm u)
    rw [(OpenPartialHomeomorph.univBall c r).right_inv hu'] at h1
    simp only [hf] at h0
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hc : 0 < f c := by
    have h1 := det_fderiv_univBall_symm_mul c hr 0
    rw [OpenPartialHomeomorph.univBall_apply_zero, (hasFDerivAt_univBall_zero c hr).fderiv] at h1
    have h2 : (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).det = r ^ 2 := by
      rw [ContinuousLinearMap.det]
      simp [LinearMap.det_smul]
    rw [h2] at h1
    have h3 : 0 < f c * r ^ 2 := by
      simp only [hf]; rw [h1]; exact one_pos
    exact (pos_iff_pos_of_mul_pos h3).2 (by positivity)
  by_contra hneg
  have hle : f v ≤ 0 := not_lt.1 hneg
  have hpre : IsPreconnected (ball c r) := (convex_ball c r).isPreconnected
  have h0 : (0 : ℝ) ∈ f '' ball c r :=
    hpre.intermediate_value hv (mem_ball_self hr) hcont ⟨hle, hc.le⟩
  obtain ⟨u, hu, hu0⟩ := h0
  exact hne u hu hu0

/-! ### The chart over a ball -/

/-- The chart `e` of the surface restricted to the preimage of the ball `ball c r` of the plane
and followed by the radial diffeomorphism of the ball onto the plane. -/
def ballChart (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)) :=
  e.trans (OpenPartialHomeomorph.univBall c r).symm

omit [ChartedSpace H' F] in
/-- The domain of the chart over a ball is the preimage of the ball. -/
theorem ballChart_source (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (c : EuclideanSpace ℝ (Fin 2)) (hr : 0 < r) :
    (ballChart e c r).source = e.source ∩ e ⁻¹' ball c r := by
  rw [ballChart, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    OpenPartialHomeomorph.univBall_target c hr]

omit [ChartedSpace H' F] in
/-- The chart over a ball contained in the image of the chart `e` is onto the plane. -/
theorem ballChart_target (hr : 0 < r) (hsub : ball c r ⊆ e.target) :
    (ballChart e c r).target = univ := by
  rw [ballChart, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
    OpenPartialHomeomorph.univBall_source, univ_inter, eq_univ_iff_forall]
  intro v
  have h1 : OpenPartialHomeomorph.univBall c r v ∈ ball c r := by
    rw [← OpenPartialHomeomorph.univBall_target c hr]
    exact (OpenPartialHomeomorph.univBall c r).map_source
      (by rw [OpenPartialHomeomorph.univBall_source]; trivial)
  exact hsub h1

omit [ChartedSpace H' F] in
/-- The chart over a ball is the chart `e` followed by the radial diffeomorphism. -/
theorem ballChart_apply (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (y : F) :
    ballChart e c r y = (OpenPartialHomeomorph.univBall c r).symm (e y) :=
  rfl

/-- The chart over a ball of a smooth chart is smooth. -/
theorem IsSmoothChart.ballChart (he : IsSmoothChart J e) (c : EuclideanSpace ℝ (Fin 2))
    (hr : 0 < r) : IsSmoothChart J (ballChart e c r) := by
  constructor
  · intro y hy
    rw [ballChart_source e c hr] at hy
    have h1 : ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e y :=
      he.1.contMDiffAt (e.open_source.mem_nhds hy.1)
    have h2 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (OpenPartialHomeomorph.univBall c r).symm (e y) :=
      (OpenPartialHomeomorph.contDiffOn_univBall_symm.contDiffAt
        (isOpen_ball.mem_nhds hy.2)).contMDiffAt
    exact (h2.comp y h1).contMDiffWithinAt
  · intro v hv
    have hv' : OpenPartialHomeomorph.univBall c r v ∈ e.target := by
      rw [Skein.SignedHeight.ballChart, OpenPartialHomeomorph.trans_target] at hv
      exact hv.2
    have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ e.symm
        (OpenPartialHomeomorph.univBall c r v) :=
      he.2.contMDiffAt (e.open_target.mem_nhds hv')
    have h2 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (OpenPartialHomeomorph.univBall c r) v :=
      OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffAt
    exact (h1.comp v h2).contMDiffWithinAt

omit [ChartedSpace H' F] in
/-- The change of charts from a chart to its chart over a ball has sign `1`. -/
theorem baseSign_ballChart (hr : 0 < r) {y : F} (hy : y ∈ (ballChart e c r).source) :
    baseSign e (ballChart e c r) y = 1 := by
  rw [ballChart_source e c hr] at hy
  have h1 : (fun v => ballChart e c r (e.symm v)) =ᶠ[𝓝 (e y)]
      (OpenPartialHomeomorph.univBall c r).symm := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hy.1)] with v hv
    rw [ballChart_apply, e.right_inv hv]
  rw [baseSign, h1.fderiv_eq, Real.sign_of_pos (det_fderiv_univBall_symm_pos hr hy.2)]

omit [ChartedSpace H' F] in
/-- The chart over a ball around the origin, in terms of the chart `e`. -/
theorem ballChart_zero_apply (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (hr : 0 < r) (y : F) : ballChart e 0 r y = (√(r ^ 2 - ‖e y‖ ^ 2))⁻¹ • e y := by
  rw [ballChart_apply, univBall_symm_apply 0 hr, sub_zero,
    OpenPartialHomeomorph.univUnitBall_symm_apply, smul_smul, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hr]
  congr 1
  have h1 : 1 - (r⁻¹ * ‖e y‖) ^ 2 = (r ^ 2 - ‖e y‖ ^ 2) / r ^ 2 := by
    field_simp
  rw [h1, Real.sqrt_div' _ (sq_nonneg r), Real.sqrt_sq hr.le, inv_div, div_mul_eq_mul_div,
    mul_inv_cancel₀ hr.ne', one_div]

omit [ChartedSpace H' F] in
/-- The chart over a ball around the origin of radius `r > 1` maps the preimage of the closed
unit disc onto the round closed disc of radius `(√(r² - 1))⁻¹`. -/
theorem norm_ballChart_zero_le_iff (hr : 1 < r) {y : F} (hy : ‖e y‖ < r) :
    ‖ballChart e 0 r y‖ ≤ (√(r ^ 2 - 1))⁻¹ ↔ ‖e y‖ ≤ 1 := by
  have hr0 : 0 < r := by linarith
  have ha0 : 0 ≤ ‖e y‖ := norm_nonneg _
  have hs : 0 < r ^ 2 - ‖e y‖ ^ 2 := by nlinarith
  have ht : 0 < r ^ 2 - 1 := by nlinarith
  rw [ballChart_zero_apply e hr0, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (Real.sqrt_nonneg _), inv_mul_le_iff₀ (Real.sqrt_pos.2 hs),
    le_mul_inv_iff₀ (Real.sqrt_pos.2 ht), Real.le_sqrt (by positivity) hs.le, mul_pow,
    Real.sq_sqrt ht.le]
  constructor
  · intro h
    have h1 : ‖e y‖ ^ 2 ≤ 1 := by nlinarith
    nlinarith
  · intro h
    have h1 : ‖e y‖ ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg r)]

end Skein.SignedHeight
