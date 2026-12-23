import Canon.Other.Proofs.Lemmas.Knot.CableSurface.Tube
import Canon.Other.Proofs.Lemmas.Knot.Seifert.Twist
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# A lift of the tube about the pattern

In the coordinates `(exp (i t), x + i y)` the framed tube about the pattern is covered by a smooth
map of space of positive Jacobian: a turn, a map of the plane, a turn and a stretch by `q`.

## Main results

* `Canon.CableSurface.exists_lift_framedPatternMap`
-/

noncomputable section

open Set Filter Topology Real
open scoped ContDiff

namespace Canon.CableSurface

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable (p : ℤ) (q : ℕ)

/-- The map of the plane of each fibre. -/
private def fibreMap (z : ℂ) : ℂ := root q (1 + squeeze z / 2) / 2

private theorem mem_slitPlane (z : ℂ) : 1 + squeeze z / 2 ∈ Complex.slitPlane := by
  refine mem_slitPlane_of_norm_sub_one ?_
  rw [add_sub_cancel_left, norm_div, Complex.norm_ofNat, div_lt_one two_pos]
  exact norm_squeeze_lt z

private theorem contDiff_squeeze : ContDiff ℝ ∞ squeeze := by
  have h : ContDiff ℝ ∞ fun z : ℂ => 2 / Real.sqrt (3 + ‖z‖ ^ 2) :=
    contDiff_const.div ((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun z => by positivity)
      fun z => by positivity
  exact (Complex.ofRealCLM.contDiff.comp h).mul contDiff_id

private theorem contDiff_fibreMap : ContDiff ℝ ∞ (fibreMap q) :=
    contDiff_iff_contDiffAt.2 fun z => by
  have h : ContDiffAt ℝ ∞ (root q) (1 + squeeze z / 2) :=
    ((AnalyticAt.cpow analyticAt_id analyticAt_const (mem_slitPlane z) :
      AnalyticAt ℂ (root q) (1 + squeeze z / 2)).contDiffAt).restrict_scalars ℝ
  exact (h.comp z (contDiff_const.add (contDiff_squeeze.div_const 2)).contDiffAt).div_const 2

/-- The map of the plane preserves orientation. -/
private theorem det_fderiv_fibreMap_pos (hq : 1 ≤ q) (z : ℂ) :
    0 < (fderiv ℝ (fibreMap q) z).det := by
  have hne : ∀ z, (fderiv ℝ (fibreMap q) z).det ≠ 0 := fun z => by
    let k : ℂ → ℂ := fun y => unsqueeze (2 * ((2 * y) ^ q - 1))
    have hk : ∀ z, k (fibreMap q z) = z := fun z => by
      simp only [k, fibreMap, mul_div_cancel₀ _ (two_ne_zero' ℂ), root_pow q hq,
        add_sub_cancel_left, unsqueeze_squeeze]
    have hy : 0 < 4 - ‖2 * ((2 * fibreMap q z) ^ q - 1)‖ ^ 2 := by
      simp only [fibreMap, mul_div_cancel₀ _ (two_ne_zero' ℂ), root_pow q hq,
        add_sub_cancel_left]
      nlinarith [norm_squeeze_lt z, norm_nonneg (squeeze z)]
    have hin : ContDiffAt ℝ 1 (fun y : ℂ => 2 * ((2 * y) ^ q - 1)) (fibreMap q z) :=
      contDiffAt_const.mul (((contDiffAt_const.mul contDiffAt_id).pow q).sub contDiffAt_const)
    have hkd : DifferentiableAt ℝ k (fibreMap q z) := by
      refine ContDiffAt.differentiableAt (n := 1) ?_ one_ne_zero
      refine (Complex.ofRealCLM.contDiff.contDiffAt.comp _ ?_).mul hin
      exact contDiffAt_const.div ((contDiffAt_const.sub (hin.norm_sq ℝ)).sqrt hy.ne')
        (Real.sqrt_pos.2 hy).ne'
    have h := fderiv_comp z hkd ((contDiff_fibreMap q).differentiable (by simp) z)
    rw [show k ∘ fibreMap q = id from funext hk, fderiv_id] at h
    intro h0
    have h1 := (LinearMap.det_comp (fderiv ℝ k (fibreMap q z) : ℂ →ₗ[ℝ] ℂ)
      (fderiv ℝ (fibreMap q) z : ℂ →ₗ[ℝ] ℂ)).symm.trans
        (congrArg (fun L : ℂ →L[ℝ] ℂ => LinearMap.det (L : ℂ →ₗ[ℝ] ℂ)) h.symm)
    rw [show LinearMap.det (fderiv ℝ (fibreMap q) z : ℂ →ₗ[ℝ] ℂ) = 0 from h0, mul_zero,
      ContinuousLinearMap.coe_id, LinearMap.det_id] at h1
    exact zero_ne_one h1
  have h0 : 0 < (fderiv ℝ (fibreMap q) 0).det := by
    have hs : HasFDerivAt squeeze ((2 / Real.sqrt 3) • ContinuousLinearMap.id ℝ ℂ) 0 := by
      have hc : DifferentiableAt ℝ (fun z : ℂ => ((2 / Real.sqrt (3 + ‖z‖ ^ 2) : ℝ) : ℂ)) 0 :=
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.div
          ((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun z => by positivity)
          fun z => by positivity)).differentiable (n := 1) one_ne_zero) 0
      refine (hc.hasFDerivAt.mul (hasFDerivAt_id (0 : ℂ))).congr_fderiv ?_
      ext v
      simp
    have hφ : HasDerivAt (fun y : ℂ => root q (1 + y / 2) / 2) (((1 / (4 * q) : ℝ) : ℂ)) 0 := by
      refine (((((hasDerivAt_id (0 : ℂ)).div_const 2).const_add 1).cpow_const
        (c := (q : ℂ)⁻¹) (by simp [Complex.one_mem_slitPlane])).div_const 2).congr_deriv ?_
      simp
      ring
    rw [← squeeze_of_zero] at hφ
    have h : HasFDerivAt (fibreMap q)
        ((1 / (4 * q) * (2 / Real.sqrt 3) : ℝ) • ContinuousLinearMap.id ℝ ℂ) 0 := by
      refine ((hφ.hasFDerivAt.restrictScalars ℝ).comp 0 hs).congr_fderiv ?_
      ext v
      simp
      ring
    rw [h.fderiv, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
      ContinuousLinearMap.coe_id, LinearMap.det_smul, LinearMap.det_id, mul_one,
      Complex.finrank_real_complex]
    have : (0 : ℝ) < q := by exact_mod_cast hq
    positivity
  by_contra hz
  have hcont : Continuous fun z => (fderiv ℝ (fibreMap q) z).det :=
    ContinuousLinearMap.continuous_det.comp ((contDiff_fibreMap q).continuous_fderiv (by simp))
  obtain ⟨w, hw⟩ := intermediate_value_univ z 0 hcont ⟨not_lt.1 hz, h0.le⟩
  exact hne w hw
where
  squeeze_of_zero : squeeze 0 = 0 := by simp [squeeze]

/-- Space as the line times the plane. -/
private def lineTimesPlane : E ≃L[ℝ] ℝ × ℂ := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun u => (u 0, ⟨u 1, u 2⟩)
    invFun := fun a => !₂[a.1, a.2.re, a.2.im]
    left_inv := fun u => by ext j; fin_cases j <;> simp
    right_inv := fun a => by simp
    map_add' := fun u v => Prod.ext (by simp) (Complex.ext (by simp) (by simp))
    map_smul' := fun c u => Prod.ext (by simp) (Complex.ext (by simp) (by simp)) }

private theorem lineTimesPlane_apply (u : E) : lineTimesPlane u = (u 0, (circlePlane u).2) := rfl

private theorem circlePlane_symm (t : ℝ) (w : ℂ) :
    circlePlane (lineTimesPlane.symm (t, w)) = (Circle.exp t, w) := by
  have h := lineTimesPlane.apply_symm_apply (t, w)
  rw [lineTimesPlane_apply, Prod.mk.injEq] at h
  exact Prod.ext (congrArg Circle.exp h.1) h.2

/-- A product map of the line and the plane, in the coordinates of space. -/
private theorem det_fderiv_conj {f₁ : ℝ → ℝ} {f₂ : ℂ → ℂ} {u : E} {a : ℝ}
    (h₁ : HasDerivAt f₁ a (u 0)) (h₂ : DifferentiableAt ℝ f₂ (circlePlane u).2) :
    (fderiv ℝ (fun x => lineTimesPlane.symm (f₁ (lineTimesPlane x).1, f₂ (lineTimesPlane x).2))
      u).det = a * (fderiv ℝ f₂ (circlePlane u).2).det := by
  have h : HasFDerivAt (fun x => lineTimesPlane.symm (f₁ (lineTimesPlane x).1,
      f₂ (lineTimesPlane x).2))
      ((lineTimesPlane.symm : ℝ × ℂ →L[ℝ] E).comp
        (((a • ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ f₂ (circlePlane u).2)).comp
          (lineTimesPlane : E →L[ℝ] ℝ × ℂ))) u := by
    refine lineTimesPlane.symm.hasFDerivAt.comp u
      ((HasFDerivAt.prodMap (f := f₁) (f₂ := f₂) (lineTimesPlane u) ?_ ?_).comp u
        lineTimesPlane.hasFDerivAt)
    · refine h₁.hasFDerivAt.congr_fderiv ?_
      ext
      simp
    · exact h₂.hasFDerivAt
  rw [h.fderiv, ContinuousLinearMap.det]
  refine (LinearMap.det_conj
    ((a • ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ f₂ (circlePlane u).2) :
      ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) lineTimesPlane.symm.toLinearEquiv).trans ?_
  rw [ContinuousLinearMap.coe_prodMap, LinearMap.det_prodMap, ContinuousLinearMap.toLinearMap_smul,
    LinearMap.det_smul, Module.finrank_self, pow_one, ContinuousLinearMap.coe_id, LinearMap.det_id,
    mul_one]

/-- The framed tube about the pattern has a lift of positive Jacobian. -/
theorem exists_lift_framedPatternMap (hq : 1 ≤ q) : ∃ G : E → E, ContDiff ℝ ∞ G ∧
    (∀ u, framedPatternMap p q (circlePlane u) = circlePlane (G u)) ∧
      ∀ u, 0 < (fderiv ℝ G u).det := by
  let φ₁ : ℝ → ℝ := fun θ => ((-(p * q) : ℤ) : ℝ) * θ
  let φ₂ : ℝ → ℝ := fun θ => (p : ℝ) * θ
  let H : E → E := fun x =>
    lineTimesPlane.symm ((lineTimesPlane x).1, fibreMap q (lineTimesPlane x).2)
  let A : E → E := fun x =>
    lineTimesPlane.symm ((q : ℝ) * (lineTimesPlane x).1, id (lineTimesPlane x).2)
  have hφ₁ : ContDiff ℝ ∞ φ₁ := contDiff_const.mul contDiff_id
  have hφ₂ : ContDiff ℝ ∞ φ₂ := contDiff_const.mul contDiff_id
  have hH : ContDiff ℝ ∞ H := lineTimesPlane.symm.contDiff.comp
    ((contDiff_fst.comp lineTimesPlane.contDiff).prodMk
      ((contDiff_fibreMap q).comp (contDiff_snd.comp lineTimesPlane.contDiff)))
  have hA : ContDiff ℝ ∞ A := lineTimesPlane.symm.contDiff.comp
    ((contDiff_const.mul (contDiff_fst.comp lineTimesPlane.contDiff)).prodMk
      (contDiff_snd.comp lineTimesPlane.contDiff))
  have hT₁ := contDiff_axisTurn hφ₁
  have hT₂ := contDiff_axisTurn hφ₂
  refine ⟨A ∘ axisTurn φ₂ ∘ H ∘ axisTurn φ₁, hA.comp (hT₂.comp (hH.comp hT₁)), fun u => ?_,
    fun u => ?_⟩
  · have h1 := circlePlane_axisTurn φ₁ u
    have hH' : ∀ x, circlePlane (H x) = ((circlePlane x).1, fibreMap q (circlePlane x).2) :=
      fun x => circlePlane_symm _ _
    have hH0 : ∀ x, H x 0 = x 0 := fun x => by simp [H, lineTimesPlane]
    simp only [Function.comp_apply, A]
    rw [circlePlane_symm, lineTimesPlane_apply, id, circlePlane_axisTurn, hH', h1]
    simp only [hH0, axisTurn, circlePlane_apply, PiLp.toLp_apply, Matrix.cons_val_zero]
    simp only [framedPatternMap, tubeMap, shear, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk,
      fibreMap, φ₁, φ₂, Circle.exp_natCast_mul, Circle.exp_intCast_mul, zpow_natCast]
    refine Prod.ext rfl ?_
    simp only [mul_div_assoc, mul_comm ((Circle.exp (u 0) ^ (-(p * q)) : Circle) : ℂ)]
  · have hd : ∀ {f g : E → E}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ∀ x,
        (fderiv ℝ (f ∘ g) x).det = (fderiv ℝ f (g x)).det * (fderiv ℝ g x).det := by
      intro f g hf hg x
      rw [fderiv_comp x (hf.differentiable (by simp) _) (hg.differentiable (by simp) _)]
      exact LinearMap.det_comp _ _
    rw [hd hA (hT₂.comp (hH.comp hT₁)), hd hT₂ (hH.comp hT₁), hd hH hT₁,
      det_fderiv_axisTurn hφ₁, det_fderiv_axisTurn hφ₂, one_mul, mul_one]
    refine mul_pos ?_ ?_
    · rw [det_fderiv_conj (f₁ := fun t => (q : ℝ) * t) (f₂ := id)
        (by simpa using (hasDerivAt_id _).const_mul (q : ℝ)) differentiableAt_id, fderiv_id,
        ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id, mul_one]
      exact_mod_cast hq
    · rw [det_fderiv_conj (f₁ := fun t => t) (hasDerivAt_id _)
        ((contDiff_fibreMap q).differentiable (by simp) _), one_mul]
      exact det_fderiv_fibreMap_pos q hq _

end Canon.CableSurface

end
