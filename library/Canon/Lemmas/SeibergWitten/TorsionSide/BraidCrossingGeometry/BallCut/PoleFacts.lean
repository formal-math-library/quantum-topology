/-
The charts at the poles are oriented coordinates along the turns.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold3.SolidTorusOrientation
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.PoleChart
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.TurnCurve
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Properties of the charts at the poles

The chart at the pole of sign `τ` is injective with bijective differential, its orientation is
that of `- s` for both poles, and its axis is the turn of sign `τ` with the parameter
`v = - 2 x / (1 + x ^ 2)`.

## Main results

* `SeibergWitten.TorsionSide.BallCut.contDiff_poleChart`, `BallCut.poleChart_injective`,
  `BallCut.isLocalDiffeomorphAt_poleChart`: it is a chart.
* `SeibergWitten.TorsionSide.BallCut.det_fderiv_poleChart_zero`,
  `BallCut.det_fderiv_poleChart_mul_neg`: its orientation.
* `SeibergWitten.TorsionSide.BallCut.poleChart_axis`: its axis.
-/

open Complex Filter Set
open scoped ContDiff Topology Manifold

noncomputable section

namespace SeibergWitten.TorsionSide.BallCut

variable {τ s : ℝ}

/-- The square root in the point over `X` is positive. -/
theorem sqrt_one_add_sizeSq_pos (X : ℝ × ℂ) : 0 < √(1 + sizeSq X) :=
  Real.sqrt_pos.2 (by simp only [sizeSq]; positivity)

theorem contDiff_sizeSq : ContDiff ℝ ∞ sizeSq :=
  (contDiff_fst.pow 2).add ((contDiff_norm_sq ℝ).comp contDiff_snd)

theorem contDiff_polePoint : ContDiff ℝ ∞ (polePoint τ s) :=
  ((contDiff_const.add contDiff_sizeSq).sqrt fun X =>
    (Real.sqrt_pos.1 (sqrt_one_add_sizeSq_pos X)).ne').inv
      (fun X => (sqrt_one_add_sizeSq_pos X).ne') |>.smul
    (((ofRealCLM.contDiff.comp (contDiff_const.mul (imCLM.contDiff.comp contDiff_snd))).add
      contDiff_const).prodMk ((ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)).add
        ((ofRealCLM.contDiff.comp (reCLM.contDiff.comp contDiff_snd)).mul contDiff_const)))

theorem contDiff_poleChart (hs : s = 1 ∨ s = -1) : ContDiff ℝ ∞ (poleChart τ s) :=
  contDiff_iff_contDiffAt.2 fun X =>
    (contDiffAt_ofBall (polePoint_fst_re_lt hs X)).comp X contDiff_polePoint.contDiffAt

theorem poleChart_zero (hτ : τ = 1 ∨ τ = -1) : poleChart τ s 0 = (τ, 0) := by
  rcases hτ with rfl | rfl <;> simp [poleChart, polePoint, sizeSq, ofBall]

/-- The three quotients which give back the point of `ℝ × ℂ`. -/
def poleCoord (τ s : ℝ) (v : ℂ × ℂ) : ℝ × ℂ :=
  (τ * v.1.im)⁻¹ • (-τ * v.2.re, ((v.2.im : ℝ) : ℂ) + ((s * v.1.re : ℝ) : ℂ) * I)

theorem poleCoord_polePoint (hτ : τ = 1 ∨ τ = -1) (hs : s = 1 ∨ s = -1) (X : ℝ × ℂ) :
    poleCoord τ s (polePoint τ s X) = X := by
  have hR : √(1 + sizeSq X) ≠ 0 := (sqrt_one_add_sizeSq_pos X).ne'
  rcases hτ with rfl | rfl <;> rcases hs with rfl | rfl <;>
    refine Prod.ext ?_ (Complex.ext ?_ ?_) <;>
    simp [poleCoord, polePoint] <;> field_simp

theorem poleChart_injective (hτ : τ = 1 ∨ τ = -1) (hs : s = 1 ∨ s = -1) :
    Function.Injective (poleChart τ s) := fun X Y h => by
  have h' := congrArg toBall h
  rw [toBall_poleChart hτ hs, toBall_poleChart hτ hs] at h'
  rw [← poleCoord_polePoint hτ hs X, h', poleCoord_polePoint hτ hs Y]

theorem bijective_fderiv_poleChart (hτ : τ = 1 ∨ τ = -1) (hs : s = 1 ∨ s = -1) (X : ℝ × ℂ) :
    Function.Bijective (fderiv ℝ (poleChart τ s) X) := by
  have hne : τ * (polePoint τ s X).1.im ≠ 0 := by
    have hR := (sqrt_one_add_sizeSq_pos X).ne'
    rcases hτ with rfl | rfl <;> simp [polePoint, hR]
  have hc : DifferentiableAt ℝ (poleCoord τ s) (toBall (poleChart τ s X)) := by
    rw [toBall_poleChart hτ hs]
    have hd : ContDiffAt ℝ ∞ (poleCoord τ s) (polePoint τ s X) :=
      ((contDiff_const.mul (imCLM.contDiff.comp contDiff_fst)).contDiffAt.inv hne).smul
        ((contDiff_const.mul (reCLM.contDiff.comp contDiff_snd)).prodMk
          ((ofRealCLM.contDiff.comp (imCLM.contDiff.comp contDiff_snd)).add
            ((ofRealCLM.contDiff.comp (contDiff_const.mul (reCLM.contDiff.comp contDiff_fst))).mul
              contDiff_const))).contDiffAt
    exact hd.differentiableAt (by simp)
  have hf : DifferentiableAt ℝ (poleChart τ s) X :=
    (contDiff_poleChart hs).differentiable (by simp) X
  have hg : DifferentiableAt ℝ (fun p => poleCoord τ s (toBall p)) (poleChart τ s X) :=
    hc.comp _ (contDiff_toBall.differentiable (by simp) _)
  have hid : (fun p => poleCoord τ s (toBall p)) ∘ poleChart τ s = id := funext fun Y => by
    simp only [Function.comp_apply, toBall_poleChart hτ hs, poleCoord_polePoint hτ hs, id]
  have hi : Function.Injective (fderiv ℝ (poleChart τ s) X) := by
    have h := fderiv_comp X hg hf
    rw [hid, fderiv_id] at h
    exact fun a b hab => by
      have ha := congrArg (fun T : ℝ × ℂ →L[ℝ] ℝ × ℂ => T a) h
      have hb := congrArg (fun T : ℝ × ℂ →L[ℝ] ℝ × ℂ => T b) h
      simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, hab] at ha hb
      rw [ha, ← hb]
  exact ⟨hi, LinearMap.surjective_of_injective (f := (fderiv ℝ (poleChart τ s) X).toLinearMap) hi⟩

theorem isLocalDiffeomorphAt_poleChart (hτ : τ = 1 ∨ τ = -1) (hs : s = 1 ∨ s = -1) (X : ℝ × ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (poleChart τ s) X :=
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall fun _ => (contDiff_poleChart hs).contMDiff.contMDiffAt)
    (by rw [mfderiv_eq_fderiv]; exact bijective_fderiv_poleChart hτ hs X)

/-- The determinant at the centre. -/
theorem det_fderiv_poleChart_zero (hτ : τ = 1 ∨ τ = -1) (hs : s = 1 ∨ s = -1) :
    (fderiv ℝ (poleChart τ s) 0).det = -4 * s := by
  have hτ2 : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  set ℓ : ℝ × ℂ →L[ℝ] ℂ := ofRealCLM.comp (-τ • ContinuousLinearMap.fst ℝ ℝ ℂ) +
    I • ofRealCLM.comp (reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) with hℓ
  have hS : HasFDerivAt (fun X : ℝ × ℂ => √(1 + sizeSq X)) (0 : ℝ × ℂ →L[ℝ] ℝ) 0 := by
    have hsq : HasFDerivAt sizeSq (0 : ℝ × ℂ →L[ℝ] ℝ) 0 := by
      refine ((hasFDerivAt_fst.pow 2).add hasFDerivAt_snd.norm_sq).congr_fderiv ?_
      ext <;> simp
    exact ((hsq.const_add 1).sqrt (by simp [sizeSq])).congr_fderiv (by simp)
  -- the first coordinate
  have hden : ∀ X : ℝ × ℂ, √(1 + sizeSq X) - s * X.2.im ≠ 0 := fun X => by
    have hlt := polePoint_fst_re_lt (τ := τ) hs X
    have hpos := sqrt_one_add_sizeSq_pos X
    simp [polePoint, inv_mul_lt_iff₀ hpos] at hlt
    exact (sub_pos.2 hlt).ne'
  have hfst : (fun X => (poleChart τ s X).1) =
      fun X : ℝ × ℂ => τ * (√(1 + sizeSq X) - s * X.2.im)⁻¹ := funext fun X => by
    have hpos := sqrt_one_add_sizeSq_pos X
    simp [poleChart, polePoint, ofBall]
    field_simp [hden X]
  have h1 : HasFDerivAt (fun X => (poleChart τ s X).1)
      ((τ * s) • imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) 0 := by
    rw [hfst]
    have hi : HasFDerivAt (fun X : ℝ × ℂ => √(1 + sizeSq X) - s * X.2.im)
        (0 - s • imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) 0 :=
      hS.sub ((imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt.const_smul s)
    refine (((hasDerivAt_inv (hden 0)).comp_hasFDerivAt 0 hi).const_mul τ).congr_fderiv ?_
    ext <;> simp [sizeSq, mul_assoc]
  -- the second coordinate
  set G : ℝ × ℂ → ℝ := fun X =>
    √(4 * levelRatio (13 - 4 * ((1 - (polePoint τ s X).1.re) +
      (polePoint τ s X).1.im ^ 2 / (1 - (polePoint τ s X).1.re))) /
        (1 - (polePoint τ s X).1.re)) * (√(1 + sizeSq X))⁻¹ with hG
  have hsnd : (fun X => (poleChart τ s X).2) = fun X : ℝ × ℂ => G X • ℓ X := funext fun X => by
    simp [poleChart, polePoint, ofBall, G, ℓ]
    ring
  have hG0 : G 0 = 2 := by
    have hk : levelRatio 5 = 1 := by
      simp [levelRatio, Real.smoothTransition.zero_of_nonpos (show (5 : ℝ) - 7 ≤ 0 by norm_num),
        Real.smoothTransition.zero_of_nonpos (show (5 : ℝ) - 10 ≤ 0 by norm_num)]
    norm_num [G, polePoint, sizeSq, sq, hτ2, hk]
  have hGd : DifferentiableAt ℝ G 0 := by
    have hv : ContDiff ℝ ∞ fun X : ℝ × ℂ => (polePoint τ s X).1 := contDiff_polePoint.fst
    have hre : ContDiff ℝ ∞ fun X : ℝ × ℂ => 1 - (polePoint τ s X).1.re :=
      contDiff_const.sub (reCLM.contDiff.comp hv)
    have hpos : 0 < 1 - (polePoint τ s 0).1.re := sub_pos.2 (polePoint_fst_re_lt hs 0)
    have hq : 13 - 4 * ((1 - (polePoint τ s 0).1.re) +
        (polePoint τ s 0).1.im ^ 2 / (1 - (polePoint τ s 0).1.re)) < 13 := by
      have := div_nonneg (sq_nonneg (polePoint τ s 0).1.im) hpos.le
      linarith
    have hk : ContDiffAt ℝ ∞ (fun X : ℝ × ℂ => levelRatio (13 - 4 *
        ((1 - (polePoint τ s X).1.re) +
          (polePoint τ s X).1.im ^ 2 / (1 - (polePoint τ s X).1.re)))) 0 :=
      ContDiffAt.comp (g := levelRatio) 0 (contDiffAt_levelRatio hq)
        (contDiffAt_const.sub (contDiffAt_const.mul (hre.contDiffAt.add
          (((imCLM.contDiff.comp hv).contDiffAt.pow 2).div hre.contDiffAt hpos.ne'))))
    exact ((((contDiffAt_const.mul hk).div hre.contDiffAt hpos.ne').sqrt
      (div_pos (mul_pos four_pos (levelRatio_pos hq)) hpos).ne').differentiableAt
        (by simp)).mul (hS.differentiableAt.inv (sqrt_one_add_sizeSq_pos 0).ne')
  have h2 : HasFDerivAt (fun X => (poleChart τ s X).2) ((2 : ℝ) • ℓ) 0 := by
    rw [hsnd]
    refine (hGd.hasFDerivAt.smul ℓ.hasFDerivAt).congr_fderiv ?_
    rw [hG0, map_zero, ContinuousLinearMap.smulRight_zero, add_zero]
  have hD : HasFDerivAt (poleChart τ s)
      (((τ * s) • imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).prod ((2 : ℝ) • ℓ)) 0 :=
    h1.prodMk h2
  rw [hD.fderiv, ContinuousLinearMap.det, Manifold3.det_eq_det_matrix, Matrix.det_fin_three]
  simp [Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
    Manifold3.realComplexBasis_two, Manifold3.realComplexBasis_repr_zero,
    Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two, ℓ]
  linear_combination 4 * s * hτ2

/-- The orientation is that of `- s` everywhere. -/
theorem det_fderiv_poleChart_mul_neg (hτ : τ = 1 ∨ τ = -1) (hs : s = 1 ∨ s = -1) (X : ℝ × ℂ) :
    (fderiv ℝ (poleChart τ s) X).det * s < 0 := by
  have hc : Continuous fun Y => (fderiv ℝ (poleChart τ s) Y).det * s :=
    (ContinuousLinearMap.continuous_det.comp
      ((contDiff_poleChart hs).continuous_fderiv (by simp))).mul continuous_const
  have hne : ∀ Y, (fderiv ℝ (poleChart τ s) Y).det * s ≠ 0 := fun Y => by
    refine mul_ne_zero ?_ (by rcases hs with rfl | rfl <;> norm_num)
    exact (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective
      (fderiv ℝ (poleChart τ s) Y : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ)
      (bijective_fderiv_poleChart hτ hs Y))).ne_zero
  by_contra h
  obtain ⟨Y, hY⟩ := intermediate_value_univ 0 X hc
    (show (0 : ℝ) ∈ Icc ((fderiv ℝ (poleChart τ s) 0).det * s)
        ((fderiv ℝ (poleChart τ s) X).det * s) from
      ⟨by rw [det_fderiv_poleChart_zero hτ hs]; rcases hs with rfl | rfl <;> norm_num,
        not_lt.1 h⟩)
  exact hne Y hY

/-- The profile at the parameter of a point of the axis. -/
theorem turnSq_axis {e x : ℝ} (he : 0 < e) (he4 : e ≤ 1 / 5) (hx : x ^ 2 ≤ 1)
    (hxe : (-2 * x / (1 + x ^ 2)) ^ 2 ≤ e) :
    turnSq e ((-2 * x / (1 + x ^ 2)) ^ 2) = 1 / (1 + x ^ 2) := by
  have h1 : 0 < 1 + x ^ 2 := by positivity
  rw [turnSq_of_le he he4 hxe,
    show 1 - (-2 * x / (1 + x ^ 2)) ^ 2 = ((1 - x ^ 2) / (1 + x ^ 2)) ^ 2 by field_simp; ring,
    Real.sqrt_sq (div_nonneg (sub_nonneg.2 hx) h1.le)]
  field_simp
  ring

/-- **The axis is the turn**, run with decreasing parameter. -/
theorem poleChart_axis (hτ : τ = 1 ∨ τ = -1) {e x : ℝ} (he : 0 < e) (he4 : e ≤ 1 / 5)
    (hx : x ^ 2 ≤ 1) (hxe : (-2 * x / (1 + x ^ 2)) ^ 2 ≤ e) :
    poleChart τ s (x, 0) = (τ * √(turnSq e ((-2 * x / (1 + x ^ 2)) ^ 2)),
      ((τ * ((-2 * x / (1 + x ^ 2)) / √(turnSq e ((-2 * x / (1 + x ^ 2)) ^ 2))) : ℝ) : ℂ)) := by
  rw [turnSq_axis he he4 hx hxe]
  set v := -2 * x / (1 + x ^ 2) with hv
  have h1 : 0 < 1 + x ^ 2 := by positivity
  have hD : (0 : ℝ) < 1 / (1 + x ^ 2) := by positivity
  have hWD : v ^ 2 ≤ 2 * (1 / (1 + x ^ 2)) := by
    rw [hv]
    field_simp
    nlinarith
  refine Eq.trans ?_ (ofBall_toBall _)
  rw [toBall_turn hD rfl hWD hτ, poleChart]
  congr 1
  have hsd : √(1 / (1 + x ^ 2)) = (√(1 + x ^ 2))⁻¹ := by rw [one_div, Real.sqrt_inv]
  have hr : √(1 + x ^ 2) ≠ 0 := (Real.sqrt_pos.2 h1).ne'
  have hnum : 4 * (1 / (1 + x ^ 2)) * (1 / (1 + x ^ 2) - 1) + v ^ 2 = 0 := by
    rw [hv]
    field_simp
    ring
  have hratio : (8 * (1 / (1 + x ^ 2)) - v ^ 2) /
      (4 * (1 / (1 + x ^ 2)) * (1 + 1 / (1 + x ^ 2))) = 1 := by
    rw [div_eq_one_iff_eq (by positivity), hv]
    field_simp
    ring
  rw [hnum, hratio, hsd, Real.sqrt_one]
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
    simp [polePoint, sizeSq]
  · ring
  · have hr2 : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt h1.le
    rw [hv]
    field_simp
    rw [hr2]

/-- Near the centre the axis is the turn. -/
theorem eventually_poleChart_axis (hτ : τ = 1 ∨ τ = -1) {e : ℝ} (he : 0 < e) (he4 : e ≤ 1 / 5) :
    ∀ᶠ x : ℝ in 𝓝 0, poleChart τ s (x, 0) = (τ * √(turnSq e ((-2 * x / (1 + x ^ 2)) ^ 2)),
      ((τ * ((-2 * x / (1 + x ^ 2)) / √(turnSq e ((-2 * x / (1 + x ^ 2)) ^ 2))) : ℝ) : ℂ)) := by
  have hc : Continuous fun x : ℝ => (-2 * x / (1 + x ^ 2)) ^ 2 :=
    ((continuous_const.mul continuous_id).div (continuous_const.add (continuous_pow 2))
      fun x => (by positivity : (0 : ℝ) < 1 + x ^ 2).ne').pow 2
  filter_upwards [(hc.tendsto' 0 0 (by simp)).eventually (eventually_le_nhds he),
    ((continuous_pow 2).tendsto' (0 : ℝ) 0 (by simp)).eventually
      (eventually_le_nhds (show (0 : ℝ) < 1 by norm_num))] with x hxe hx
  exact poleChart_axis hτ he he4 hx hxe

end SeibergWitten.TorsionSide.BallCut

end
