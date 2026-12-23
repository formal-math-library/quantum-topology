/-
A disc about the north pole of the sphere that is differentiable once but not twice.
-/
import Canon.Lemmas.Surface.GreatCircle
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# A disc with a bent axis

The coordinate disc about the north pole, entered by the map `(a, b) ↦ (a / 2, b / 2 + a |a| / 8)`
of the plane, is injective, continuously differentiable and preserves the orientation, but it has no
second derivative at its centre.

## Main results

* `Surface.EmbeddedSphereGraphExamples.injOn_northChart_shear`,
  `Surface.EmbeddedSphereGraphExamples.det_northChart_shear_pos`: the disc is injective and
  preserves the orientation;
* `Surface.EmbeddedSphereGraphExamples.not_contDiffAt_northChart_shear`: it is not twice
  differentiable at its centre.
-/

noncomputable section

open Set Metric Real

namespace Surface.EmbeddedSphereGraphExamples

/-- The map of the plane that bends the first axis. -/
def shear (w : ℂ) : ℂ := ⟨w.re / 2, w.im / 2 + w.re * |w.re| / 8⟩

theorem hasDerivAt_mul_abs (x : ℝ) : HasDerivAt (fun a : ℝ => a * |a|) (2 * |x|) x := by
  have h : ∀ y : ℝ, y ≠ 0 → HasDerivAt (fun a : ℝ => a * |a|) (2 * |y|) y := fun y hy => by
    rcases lt_or_gt_of_ne hy with h | h
    · have := (hasDerivAt_id y).mul (hasDerivAt_abs_neg h)
      refine this.congr_deriv ?_
      simp [abs_of_neg h]; ring
    · have := (hasDerivAt_id y).mul (hasDerivAt_abs_pos h)
      refine this.congr_deriv ?_
      simp [abs_of_pos h]; ring
  rcases eq_or_ne x 0 with rfl | hx
  · exact hasDerivAt_of_hasDerivAt_of_ne (fun y hy => h y hy) (by fun_prop)
      (Continuous.continuousAt (by fun_prop))
  · exact h x hx

theorem shear_mem {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : shear w ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff] at hw ⊢
  have hre := Complex.abs_re_le_norm w
  have him := Complex.abs_im_le_norm w
  have h := Complex.norm_le_abs_re_add_abs_im (shear w)
  have h1 : |(shear w).re| ≤ |w.re| / 2 := by simp [shear, abs_div]
  have h2 : |(shear w).im| ≤ |w.im| / 2 + |w.re| / 8 := by
    refine (abs_add_le _ _).trans (add_le_add (by simp [abs_div]) ?_)
    simp [abs_div, abs_mul]
    nlinarith [abs_nonneg w.re, abs_mul_abs_self w.re,
      mul_nonneg (abs_nonneg w.re) (show 0 ≤ 1 - |w.re| by linarith)]
  rcases le_or_gt (|w.re| * (5 / 8) + |w.im| / 2) (24 / 25) with hle | hgt
  · linarith
  · have hsq : |w.re| ^ 2 + |w.im| ^ 2 = ‖w‖ ^ 2 := by
      rw [sq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply]; ring
    nlinarith [norm_nonneg w, sq_nonneg (|w.re| * (1 / 2) - |w.im| * (5 / 8))]

theorem hasFDerivAt_shear (w : ℂ) : HasFDerivAt shear
    (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
      (((1 / 2 : ℝ) • Complex.reCLM).prod
        ((1 / 2 : ℝ) • Complex.imCLM + (|w.re| / 4) • Complex.reCLM))) w := by
  have e : shear = fun z : ℂ => Complex.equivRealProdCLM.symm
      ((1 / 2 : ℝ) * z.re, (1 / 2 : ℝ) * z.im + (1 / 8 : ℝ) * (z.re * |z.re|)) := by
    funext z; apply Complex.ext <;> simp [shear] <;> ring
  rw [e]
  have hm : HasFDerivAt (fun z : ℂ => z.re * |z.re|) ((2 * |w.re|) • Complex.reCLM) w :=
    (hasDerivAt_mul_abs w.re).comp_hasFDerivAt w Complex.reCLM.hasFDerivAt
  have := ((Complex.reCLM.hasFDerivAt (x := w)).const_mul (1 / 2 : ℝ)).prodMk
    (((Complex.imCLM.hasFDerivAt (x := w)).const_mul (1 / 2 : ℝ)).add (hm.const_mul (1 / 8 : ℝ)))
  refine (Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt.comp w
    this).congr_fderiv ?_
  refine congrArg (ContinuousLinearMap.comp _) ?_
  ext z <;> simp
  ring

/-- The disc with a bent axis is injective. -/
theorem injOn_northChart_shear : InjOn (fun w => northChart (shear w)) (ball (0 : ℂ) 1) := by
  intro a ha b hb e
  have h := injOn_northChart (shear_mem ha) (shear_mem hb) e
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [shear] at h1 h2
  rw [h1] at h2
  exact Complex.ext h1 (by linarith)

/-- The disc with a bent axis preserves the orientation. -/
theorem det_northChart_shear_pos {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    0 < Matrix.det (Matrix.of ![⇑(northChart (shear w) : EuclideanSpace ℝ (Fin 3)),
      ⇑(fderiv ℝ (fun z => (northChart (shear z) : EuclideanSpace ℝ (Fin 3))) w 1),
      ⇑(fderiv ℝ (fun z => (northChart (shear z) : EuclideanSpace ℝ (Fin 3))) w Complex.I)]) := by
  have hd : DifferentiableAt ℝ (fun z => (northChart z : EuclideanSpace ℝ (Fin 3))) (shear w) :=
    ((contDiffAt_vec_height (shear_mem hw)).congr_of_eventuallyEq
      (eventuallyEq_northChart (shear_mem hw))).differentiableAt (by simp)
  have hf := (hd.hasFDerivAt.comp w (hasFDerivAt_shear w)).fderiv
  set A := fderiv ℝ (fun z => (northChart z : EuclideanSpace ℝ (Fin 3))) (shear w) with hA
  have e1 : (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
      (((1 / 2 : ℝ) • Complex.reCLM).prod
        ((1 / 2 : ℝ) • Complex.imCLM + (|w.re| / 4) • Complex.reCLM))) 1 =
      (1 / 2 : ℝ) • (1 : ℂ) + (|w.re| / 4) • Complex.I := by
    apply Complex.ext <;> simp
  have e2 : (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
      (((1 / 2 : ℝ) • Complex.reCLM).prod
        ((1 / 2 : ℝ) • Complex.imCLM + (|w.re| / 4) • Complex.reCLM))) Complex.I =
      (1 / 2 : ℝ) • Complex.I := by
    apply Complex.ext <;> simp
  have h1 : fderiv ℝ (fun z => (northChart (shear z) : EuclideanSpace ℝ (Fin 3))) w 1 =
      A ((1 / 2 : ℝ) • (1 : ℂ) + (|w.re| / 4) • Complex.I) :=
    (DFunLike.congr_fun hf 1).trans (congrArg A e1)
  have h2 : fderiv ℝ (fun z => (northChart (shear z) : EuclideanSpace ℝ (Fin 3))) w Complex.I =
      A ((1 / 2 : ℝ) • Complex.I) :=
    (DFunLike.congr_fun hf Complex.I).trans (congrArg A e2)
  have := det_northChart_pos (shear_mem hw)
  rw [← hA] at this
  rw [h1, h2]
  rw [Matrix.det_fin_three] at this ⊢
  simp only [map_add, map_smul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul] at this ⊢
  linear_combination (1 / 4 : ℝ) * this

/-- The disc with a bent axis has no second derivative at its centre. -/
theorem not_contDiffAt_northChart_shear :
    ¬ ContDiffAt ℝ 2 (fun w => (northChart (shear w) : EuclideanSpace ℝ (Fin 3))) 0 := by
  intro h
  have h2 := (contDiffAt_euclidean.1 h) 1
  have hline : ContDiffAt ℝ 2 (fun a : ℝ => a * |a| / 16) 0 := by
    have hc : ContDiffAt ℝ 2 (fun a : ℝ => (a : ℂ)) 0 := Complex.ofRealCLM.contDiff.contDiffAt
    refine (ContDiffAt.comp (0 : ℝ) (by simpa using h2) hc).congr_of_eventuallyEq ?_
    refine Filter.eventually_of_mem (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos)
      fun a ha => ?_
    have hb : (a : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.2 ha
    show a * |a| / 16 = (northChart (shear (a : ℂ)) : EuclideanSpace ℝ (Fin 3)) 1
    rw [northChart_val (shear_mem hb)]
    simp [vec, shear]
    ring
  have hd : ContDiffAt ℝ 1 (deriv fun a : ℝ => a * |a| / 16) 0 :=
    (hline.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have he : deriv (fun a : ℝ => a * |a| / 16) = fun x => |x| / 8 := funext fun x =>
    ((hasDerivAt_mul_abs x).div_const 16).deriv.trans (by ring)
  rw [he] at hd
  have habs : DifferentiableAt ℝ (fun x : ℝ => |x|) 0 := by
    have h8 := (hd.differentiableAt (by norm_num)).const_mul 8
    refine h8.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    show |x| = 8 * (|x| / 8)
    ring
  exact not_differentiableAt_abs_zero habs

end Surface.EmbeddedSphereGraphExamples

end
