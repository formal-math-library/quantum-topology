import Canon.Other.Proofs.Lemmas.Manifold.ChernSimons
import Canon.Other.Proofs.Lemmas.Manifold.ChernSimonsWinding.Radial

/-!
# The pure gauge form of `SU(2)` in stereographic coordinates

The density of `g⁻¹ dg` is natural under smooth maps of three-space, and that of the stereographic
parametrisation of the unit quaternions is `32 / (1 + |t| ^ 2) ^ 3`, in particular not zero.

## Main statements

* `Canon.chernSimonsDensity_pureGauge_comp`
* `Canon.density_stereoPoint_ne_zero`
-/

noncomputable section

open Filter Matrix
open scoped Topology ContDiff

namespace Canon

/-- The density of a composite is that of the outer map times the Jacobian. -/
theorem chernSimonsDensity_pureGauge_comp {n : ℕ}
    {G : (Fin 3 → ℝ) → Matrix (Fin n) (Fin n) ℂ} (hG : ∀ i j, ContDiff ℝ 2 fun z ↦ G z i j)
    {φ : (Fin 3 → ℝ) → Fin 3 → ℝ} {t : Fin 3 → ℝ} (hφ : ContDiffAt ℝ 2 φ t) :
    chernSimonsDensity (pureGauge fun z ↦ G (φ z)) t =
      (fderiv ℝ φ t).det * chernSimonsDensity (pureGauge G) (φ t) := by
  let b : (Fin 3 → ℝ) → (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ := fun z ↦
    { toFun := pureGauge G z
      map_add' := fun u v ↦ by
        ext i j
        simp [pureGauge, matrixDeriv, Matrix.mul_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        ext i j
        simp [pureGauge, matrixDeriv, Matrix.mul_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  refine ChernSimonsForm.density_comp b φ t hφ (fun v i j ↦ ?_) _ ?_
  · simp only [b, LinearMap.coe_mk, AddHom.coe_mk, pureGauge, matrixDeriv, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply]
    exact DifferentiableAt.fun_sum fun k _ ↦
      (((hG k i).differentiable (by simp)) _).star.mul
        ((((hG k j).fderiv_right (m := 1) (by decide)).differentiable (by decide) _).clm_apply
          (differentiableAt_const v))
  · filter_upwards [(hφ.eventually (by decide)).mono
      fun z hz ↦ hz.differentiableAt (by decide)] with z hz v
    show pureGauge (fun y ↦ G (φ y)) z v = pureGauge G (φ z) (fderiv ℝ φ z v)
    simp only [pureGauge, matrixDeriv]
    congr 1
    ext i j
    exact (congrArg (fun L ↦ L v)
      ((((hG i j).differentiable (by simp)) (φ z)).hasFDerivAt.comp z hz.hasFDerivAt).fderiv :)

/-- The stereographic coordinate of a point of the sphere, projected from `1`. -/
def stereoCoord (q : EuclideanSpace ℝ (Fin 4)) : Fin 3 → ℝ := fun i ↦ q i.succ / (1 - q 0)

theorem contDiff_stereoPoint : ContDiff ℝ ∞ stereoPoint := by
  have h : ∀ t : Fin 3 → ℝ, 1 + ∑ i, t i ^ 2 ≠ 0 := fun t ↦ by positivity
  have hs : ContDiff ℝ ∞ fun t : Fin 3 → ℝ ↦ ∑ i, t i ^ 2 := by fun_prop
  have hb : ContDiff ℝ ∞ fun t : Fin 3 → ℝ ↦ 2 / (1 + ∑ i, t i ^ 2) :=
    contDiff_const.div (contDiff_const.add hs) h
  refine (contDiff_piLp 2).2 fun i ↦ ?_
  fin_cases i
  exacts [(hs.sub contDiff_const).div (contDiff_const.add hs) h, hb.mul (contDiff_apply ..),
    hb.mul (contDiff_apply ..), hb.mul (contDiff_apply ..)]

theorem contDiffAt_stereoCoord {q : EuclideanSpace ℝ (Fin 4)} (h : q 0 ≠ 1) :
    ContDiffAt ℝ ∞ stereoCoord q := by
  have hc : ∀ l, ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 4) ↦ z l) q := fun l ↦
    (EuclideanSpace.proj (𝕜 := ℝ) l).contDiff.contDiffAt
  exact contDiffAt_pi.2 fun i ↦
    (hc i.succ).div (contDiffAt_const.sub (hc 0)) (sub_ne_zero.2 (Ne.symm h))

theorem stereoPoint_zero_ne_one (t : Fin 3 → ℝ) : stereoPoint t 0 ≠ 1 := by
  have : 0 < 1 + ∑ i, t i ^ 2 := by positivity
  simp [stereoPoint, div_eq_one_iff_eq this.ne']
  linarith

theorem stereoCoord_stereoPoint (t : Fin 3 → ℝ) : stereoCoord (stereoPoint t) = t := by
  have h : 0 < 1 + ∑ i, t i ^ 2 := by positivity
  have e : 1 - stereoPoint t 0 = 2 / (1 + ∑ i, t i ^ 2) := by
    simp [stereoPoint]
    field_simp
    ring
  funext i
  fin_cases i <;> simp [stereoCoord, e] <;> simp [stereoPoint] <;> field_simp

theorem stereoPoint_stereoCoord {q : EuclideanSpace ℝ (Fin 4)}
    (hq : q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (h : q 0 ≠ 1) :
    stereoPoint (stereoCoord q) = q := by
  have hB := mem_sphere_iff_sq.1 hq
  have h1 : 1 - q 0 ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  have e : 1 + ∑ i, stereoCoord q i ^ 2 = 2 / (1 - q 0) := by
    simp [stereoCoord, Fin.sum_univ_three, imaginarySq] at hB ⊢
    field_simp
    linear_combination hB
  have e' : ∑ i, stereoCoord q i ^ 2 = 2 / (1 - q 0) - 1 := by linarith
  ext i
  simp only [stereoPoint, e']
  fin_cases i <;> simp [stereoCoord] <;> field_simp
  ring

/-- The density of the stereographic parametrisation is nowhere zero. -/
theorem density_stereoPoint_ne_zero (t : Fin 3 → ℝ) :
    chernSimonsDensity (pureGauge fun z ↦ suTwoOfVector (stereoPoint z)) t ≠ 0 := by
  -- a cap of radius four is everything, so its collapse is the identity
  have hc : ∀ r : ℝ, -1 < r → capCutoff 4 ((r - 1) / (1 + r)) = 0 := fun r hr ↦ by
    have h : (r - 1) / (1 + r) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    rw [capCutoff, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)), zero_div]
  have hpt : (fun z ↦ suTwoOfVector (capCollapse 4 1 (stereoPoint z))) =
      fun z ↦ suTwoOfVector (stereoPoint z) := funext fun z ↦ by
    have hz : (0 : ℝ) ≤ ∑ i, z i ^ 2 := by positivity
    have := hc _ (show -1 < ∑ i, z i ^ 2 by linarith)
    congr 1
    conv_rhs => rw [← capCollapse_zero 4 (stereoPoint z)]
    simp [capCollapse, stereoPoint, this]
  set r := ∑ i, t i ^ 2 with hr
  have hr0 : 0 ≤ r := by positivity
  have hA : radialScalar 4 =ᶠ[𝓝 r] fun x ↦ (x - 1) / (1 + x) :=
    eventually_of_mem (Ioi_mem_nhds (by linarith : -1 < r)) fun x hx ↦ by
      simp [radialScalar, collapseScalar, hc x hx]
  have hβ : radialFactor 4 =ᶠ[𝓝 r] fun x ↦ 2 / (1 + x) :=
    eventually_of_mem (Ioi_mem_nhds (by linarith : -1 < r)) fun x hx ↦ by
      simp [radialFactor, collapseFactor, hc x hx]
  have h1 : 1 + r ≠ 0 := by positivity
  have dA : deriv (radialScalar 4) r = 2 / (1 + r) ^ 2 := by
    rw [hA.deriv_eq, (((hasDerivAt_id' r).sub_const 1).fun_div
      ((hasDerivAt_id' r).const_add 1) h1).deriv]
    simp
    field_simp
    ring
  have dβ : deriv (radialFactor 4) r = -2 / (1 + r) ^ 2 := by
    rw [hβ.deriv_eq, ((hasDerivAt_const r (2 : ℝ)).fun_div
      ((hasDerivAt_id' r).const_add 1) h1).deriv]
    simp
  rw [← hpt, density_capCollapse_stereoPoint (by norm_num), ← hr, dA, dβ, hA.self_of_nhds,
    hβ.self_of_nhds]
  have h2 : 0 < 1 + r := by positivity
  refine ne_of_gt (lt_of_lt_of_eq (show 0 < 32 / (1 + r) ^ 3 by positivity) ?_)
  field_simp
  ring

end Canon

end
