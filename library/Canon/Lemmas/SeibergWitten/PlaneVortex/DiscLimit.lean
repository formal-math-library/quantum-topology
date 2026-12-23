/-
Limits of almost vortices on a disc.
-/
import Canon.Lemmas.MeasurableRiemannMapping.UniformTransform
import Canon.Lemmas.SeibergWitten.PlaneVortex.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# Limits of almost vortices on a disc

If connections `q n` and functions `α n` on a disc converge uniformly, the curvatures converge
uniformly and `dbar (q n) (α n)` tends to zero, then the limit of the `α n` is a holomorphic
function times an exponential `exp u`.  The derivatives of `u` are given by the limits of the
connections and of the curvatures, without a loss of derivatives.

## Main results

* `SeibergWitten.PlaneVortex.contDiffOn_succ_of_wirtinger`: functions with smooth derivatives.
* `SeibergWitten.PlaneVortex.exists_eq_exp_mul`: the limit.
-/

open Complex Filter MeasureTheory Metric Set StableMappingClass.Moduli MeasurableRiemann
open scoped ComplexConjugate ContDiff Topology

noncomputable section

namespace SeibergWitten.PlaneVortex

/-- The linear map with the given Wirtinger derivatives. -/
private def form (a b : ℂ) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.mul ℝ ℂ a + (ContinuousLinearMap.mul ℝ ℂ b).comp (conjCLE : ℂ →L[ℝ] ℂ)

private theorem form_apply (a b v : ℂ) : form a b v = a * v + b * conj v := by
  simp [form]

private theorem norm_form_le (a b : ℂ) : ‖form a b‖ ≤ ‖a‖ + ‖b‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [form_apply, add_mul]
  exact (norm_add_le _ _).trans_eq (by simp)

private theorem contDiffOn_form {n : ℕ∞ω} {U : Set ℂ} {a b : ℂ → ℂ} (ha : ContDiffOn ℝ n a U)
    (hb : ContDiffOn ℝ n b U) : ContDiffOn ℝ n (fun z => form (a z) (b z)) U :=
  contDiffOn_clm_apply.2 fun v => by
    simpa only [form_apply] using (ha.mul contDiffOn_const).add (hb.mul contDiffOn_const)

/-- The Wirtinger derivatives of a function with the given derivative. -/
private theorem wirtinger_of_hasFDerivAt {u : ℂ → ℂ} {a b z : ℂ} (h : HasFDerivAt u (form a b) z) :
    wirtinger u z = a ∧ wirtingerBar u z = b :=
  eq_wirtinger_of_fderiv_apply fun v => by rw [h.fderiv, form_apply]

/-- A function with smooth derivatives is smooth. -/
private theorem contDiffOn_of_hasFDerivAt {U : Set ℂ} (hU : IsOpen U) {a b u : ℂ → ℂ}
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (hu : ∀ z ∈ U, HasFDerivAt u (form (a z) (b z)) z) : ContDiffOn ℝ ∞ u U :=
  (contDiffOn_infty_iff_fderiv_of_isOpen hU).2 ⟨fun z hz =>
    (hu z hz).differentiableAt.differentiableWithinAt,
    (contDiffOn_form ha hb).congr fun z hz => (hu z hz).fderiv⟩

/-- A function whose Wirtinger derivatives are of class `Cⁿ` is of class `Cⁿ⁺¹`. -/
theorem contDiffOn_succ_of_wirtinger {n : ℕ} {U : Set ℂ} (hU : IsOpen U) {u : ℂ → ℂ}
    (hu : DifferentiableOn ℝ u U) (h : ContDiffOn ℝ n (wirtinger u) U)
    (h' : ContDiffOn ℝ n (wirtingerBar u) U) : ContDiffOn ℝ (n + 1 : ℕ) u U := by
  rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨hu, by simp, (contDiffOn_form h h').congr fun z _ => ?_⟩
  ext v
  rw [form_apply, fderiv_apply_eq]

/-- **Primitives** on a disc. -/
private theorem exists_primitive {U : Set ℂ} (hU : IsOpen U) (hc : Convex ℝ U) {a b : ℂ → ℂ}
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (h : ∀ z ∈ U, wirtingerBar a z = wirtinger b z) :
    ∃ u : ℂ → ℂ, u 0 = 0 ∧ ∀ z ∈ U, HasFDerivAt u (form (a z) (b z)) z := by
  have hf := contDiffOn_form ha hb
  obtain ⟨u, hu⟩ := hc.exists_forall_hasFDerivAt_of_fderiv_symmetric hU
    (hf.differentiableOn (by simp)) fun z hz x y => by
      have hz' := hU.mem_nhds hz
      have hd (x v : ℂ) : fderiv ℝ (fun z => form (a z) (b z)) z x v =
          fderiv ℝ a z x * v + fderiv ℝ b z x * conj v := by
        have h1 := ((ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp z
          ((hf.contDiffAt hz').differentiableAt (by simp)).hasFDerivAt).unique
          (((((ha.contDiffAt hz').differentiableAt (by simp)).hasFDerivAt.mul_const v).add
            (((hb.contDiffAt hz').differentiableAt (by simp)).hasFDerivAt.mul_const
              (conj v))).congr_of_eventuallyEq (.of_forall fun w => form_apply (a w) (b w) v))
        have h2 := congrArg (fun L : ℂ →L[ℝ] ℂ => L x) h1
        simpa [mul_comm] using h2
      simp only [hd, fderiv_apply_eq a, fderiv_apply_eq b, h z hz]
      ring
  exact ⟨fun z => u z - u 0, sub_self _, fun z hz => (hu z hz).sub_const _⟩

section Cutoff

variable {χ : ContDiffBump (0 : ℂ)} {R : ℝ} (hR : χ.rOut < R)
include hR

/-- A function on a disc, cut off. -/
private theorem contDiff_bump_mul {n : ℕ∞} {f : ℂ → ℂ} (hf : ContDiffOn ℝ n f (ball 0 R)) :
    ContDiff ℝ n fun z => χ z * f z := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z ∈ ball (0 : ℂ) R
  · exact (ofRealCLM.contDiff.comp χ.contDiff).contDiffAt.mul
      (hf.contDiffAt (isOpen_ball.mem_nhds hz))
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    have hz' : z ∉ tsupport χ := fun h => hz
      (closedBall_subset_ball hR (χ.tsupport_eq ▸ h))
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz'] with w hw
    simp [hw]

/-- The Cauchy transforms of functions which converge uniformly on a disc. -/
private theorem tendstoUniformly_cauchyTransform {f : ℕ → ℂ → ℂ} {f' : ℂ → ℂ}
    (hf : ∀ n, ContinuousOn (f n) (ball 0 R)) (hf' : ContinuousOn f' (ball 0 R))
    (h : TendstoUniformlyOn f f' atTop (ball 0 R)) :
    TendstoUniformly (fun n => cauchyTransform fun z => χ z * f n z)
      (cauchyTransform fun z => χ z * f' z) atTop := by
  have hc {g : ℂ → ℂ} (hg : ContinuousOn g (ball 0 R)) : Continuous fun z => χ z * g z :=
    contDiff_zero.1 (contDiff_bump_mul (n := 0) hR (contDiffOn_zero.2 hg))
  have h0 (g : ℂ → ℂ) : ∀ z ∉ closedBall 0 χ.rOut, χ z * g z = 0 := fun z hz => by
    rw [χ.zero_of_le_dist (not_le.1 hz).le, ofReal_zero, zero_mul]
  refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
  set c := Real.pi⁻¹ * kernelBound χ.rOut
  have hc0 : 0 ≤ c := mul_nonneg (by positivity) (kernelBound_nonneg _)
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h (ε / (c + 1)) (by positivity)] with n hn z
  rw [dist_eq_norm]
  refine (norm_cauchyTransform_sub_le (by positivity) (hc hf') (hc (hf n)) (h0 _) (h0 _)
    (fun x hx => ?_) z).trans_lt (show c * (ε / (c + 1)) < ε from ?_)
  · rw [← mul_sub, norm_mul, norm_real, Real.norm_of_nonneg (χ.nonneg)]
    refine (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans ?_
    rw [← dist_eq_norm]
    exact (hn x (closedBall_subset_ball hR hx)).le
  · rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith

end Cutoff

/-- **A limit of functions whose `∂̄` tend to zero** is holomorphic. -/
private theorem differentiableOn_of_tendsto {ρ : ℝ} {h : ℕ → ℂ → ℂ} {h' : ℂ → ℂ}
    (hh : ∀ n, ContDiffOn ℝ ∞ (h n) (ball 0 ρ))
    (hlim : TendstoLocallyUniformlyOn h h' atTop (ball 0 ρ))
    (hbar : TendstoLocallyUniformlyOn (fun n => wirtingerBar (h n)) (fun _ => 0) atTop
      (ball 0 ρ)) : DifferentiableOn ℂ h' (ball 0 ρ) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball] at hlim hbar
  intro z hz
  rw [mem_ball_zero_iff] at hz
  obtain ⟨R, hzR, hRρ⟩ := exists_between hz
  obtain ⟨r, hzr, hrR⟩ := exists_between hzR
  obtain ⟨r', hzr', hr'⟩ := exists_between hzr
  have hs : closedBall (0 : ℂ) R ⊆ ball 0 ρ := closedBall_subset_ball hRρ
  have hs' : ball (0 : ℂ) R ⊆ ball 0 ρ := ball_subset_closedBall.trans hs
  let χ : ContDiffBump (0 : ℂ) := ⟨r', r, (norm_nonneg z).trans_lt hzr', hr'⟩
  have hR : χ.rOut < R := hrR
  have h0 (n : ℕ) := (contDiffOn_wirtinger isOpen_ball ((hh n).mono hs')).2
  have h1 := tendstoUniformly_cauchyTransform hR (fun n => (h0 n).continuousOn) continuousOn_const
    ((hbar _ hs (isCompact_closedBall 0 R)).mono ball_subset_closedBall)
  have h2 (n : ℕ) := contDiff_cauchyTransform (contDiff_bump_mul hR (h0 n))
    (χ.hasCompactSupport.comp_left (g := ((↑) : ℝ → ℂ)) ofReal_zero).mul_right
  have h3 : TendstoUniformlyOn (fun n z => h n z - cauchyTransform (fun z => χ z *
      wirtingerBar (h n) z) z) h' atTop (ball 0 r') := by
    have h4 := ((hlim _ hs (isCompact_closedBall 0 R)).mono ((ball_subset_ball (hr'.trans
      hrR).le).trans ball_subset_closedBall)).sub (h1.tendstoUniformlyOn (s := ball 0 r'))
    refine h4.congr_right fun w _ => ?_
    simp [cauchyTransform]
  refine ((h3.tendstoLocallyUniformlyOn.differentiableOn (.of_forall fun n w hw => ?_)
    isOpen_ball).differentiableAt (isOpen_ball.mem_nhds
      (mem_ball_zero_iff.2 hzr'))).differentiableWithinAt
  have h4 : DifferentiableAt ℝ (h n) w := (((hh n).mono hs').contDiffAt (isOpen_ball.mem_nhds
    (ball_subset_ball (hr'.trans hrR).le hw))).differentiableAt (by simp)
  have h5 := (h2 n).1.differentiable (by simp) w
  refine (differentiableAt_of_wirtingerBar_eq_zero (h4.sub h5) ?_).differentiableWithinAt
  have h6 := (h2 n).2 w
  rw [χ.one_of_mem_closedBall (ball_subset_closedBall hw), ofReal_one, one_mul] at h6
  rw [wirtingerBar, fderiv_sub h4 h5]
  simp only [wirtingerBar, sub_apply] at h6 ⊢
  linear_combination -h6

/-- The primitives of forms which converge uniformly on a disc. -/
private theorem exists_tendsto_primitive {ρ : ℝ} {a b u : ℕ → ℂ → ℂ} {a' b' : ℂ → ℂ}
    (ha : TendstoUniformlyOn a a' atTop (ball 0 ρ)) (hb : TendstoUniformlyOn b b' atTop (ball 0 ρ))
    (hu0 : ∀ n, u n 0 = 0)
    (hu : ∀ n, ∀ z ∈ ball 0 ρ, HasFDerivAt (u n) (form (a n z) (b n z)) z) :
    ∃ u' : ℂ → ℂ, TendstoUniformlyOn u u' atTop (ball 0 ρ) ∧
      ∀ z ∈ ball 0 ρ, HasFDerivAt u' (form (a' z) (b' z)) z := by
  have h1 : TendstoUniformlyOn (fun n z => form (a n z) (b n z)) (fun z => form (a' z) (b' z)) atTop
      (ball 0 ρ) := by
    rw [Metric.tendstoUniformlyOn_iff] at ha hb ⊢
    intro ε hε
    filter_upwards [ha (ε / 2) (half_pos hε), hb (ε / 2) (half_pos hε)] with n hn hn' z hz
    have h2 : form (a' z) (b' z) - form (a n z) (b n z) = form (a' z - a n z) (b' z - b n z) := by
      ext v
      simp only [sub_apply, form_apply]
      ring
    rw [dist_eq_norm, h2]
    refine (norm_form_le _ _).trans_lt ?_
    rw [← dist_eq_norm, ← dist_eq_norm]
    linarith [hn z hz, hn' z hz]
  have h2 := uniformCauchySeqOn_ball_of_fderiv h1.uniformCauchySeqOn hu (by
    simp only [hu0]
    exact cauchySeq_const (0 : ℂ))
  choose! u' hu' using fun z (hz : z ∈ ball (0 : ℂ) ρ) =>
    cauchySeq_tendsto_of_complete (h2.cauchySeq hz)
  exact ⟨u', h2.tendstoUniformlyOn_of_tendsto hu',
    fun z hz => hasFDerivAt_of_tendstoUniformlyOn isOpen_ball h1 hu hu' hz⟩

/-- **The limit of almost vortices on a disc** is a holomorphic function times an exponential, whose
derivatives are given by the connection and the Cauchy transform of the curvature. -/
theorem exists_eq_exp_mul {χ : ContDiffBump (0 : ℂ)} {R : ℝ} (hR : χ.rOut < R)
    {q α : ℕ → ℂ → ℂ} {q' α' F' : ℂ → ℂ} (hq : ∀ n, ContDiffOn ℝ ∞ (q n) (ball 0 R))
    (hα : ∀ n, ContDiffOn ℝ ∞ (α n) (ball 0 R)) (hq' : TendstoUniformlyOn q q' atTop (ball 0 R))
    (hα' : TendstoUniformlyOn α α' atTop (ball 0 R))
    (hF : TendstoUniformlyOn (fun n z => ((2 * (wirtinger (q n) z).im : ℝ) : ℂ)) F' atTop
      (ball 0 R))
    (hbar : TendstoUniformlyOn (fun n => dbar (q n) (α n)) (fun _ => 0) atTop (ball 0 R)) :
    ∃ u h : ℂ → ℂ, DifferentiableOn ℝ u (ball 0 χ.rIn) ∧ DifferentiableOn ℂ h (ball 0 χ.rIn) ∧
      ∀ z ∈ ball 0 χ.rIn, α' z = exp (u z) * h z ∧ wirtingerBar u z = I / 2 * q' z ∧ wirtinger u z =
        -(1 / 2) * cauchyTransform (fun w => χ w * F' w) z + I / 2 * conj (q' z) := by
  have hs : ball (0 : ℂ) χ.rIn ⊆ ball 0 R := ball_subset_ball (χ.rIn_lt_rOut.trans hR).le
  let F (n : ℕ) (z : ℂ) : ℂ := ((2 * (wirtinger (q n) z).im : ℝ) : ℂ)
  have hFs (n : ℕ) : ContDiffOn ℝ ∞ (F n) (ball 0 R) :=
    ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_const.mul
      (imCLM.contDiff.comp_contDiffOn (contDiffOn_wirtinger isOpen_ball (hq n)).1))
  let w (n : ℕ) : ℂ → ℂ := cauchyTransform fun z => χ z * F n z
  have hw (n : ℕ) := contDiff_cauchyTransform (contDiff_bump_mul hR (hFs n))
    (χ.hasCompactSupport.comp_left (g := ((↑) : ℝ → ℂ)) ofReal_zero).mul_right
  let a (n : ℕ) (z : ℂ) : ℂ := -(1 / 2) * w n z + I / 2 * conj (q n z)
  let b (n : ℕ) (z : ℂ) : ℂ := I / 2 * q n z
  have ha (n : ℕ) : ContDiffOn ℝ ∞ (a n) (ball 0 χ.rIn) :=
    (contDiff_const.mul (hw n).1).contDiffOn.add
      (contDiffOn_const.mul (conjCLE.contDiff.comp_contDiffOn ((hq n).mono hs)))
  have hb (n : ℕ) : ContDiffOn ℝ ∞ (b n) (ball 0 χ.rIn) := contDiffOn_const.mul ((hq n).mono hs)
  have hab (n : ℕ) : ∀ z ∈ ball 0 χ.rIn, wirtingerBar (a n) z = wirtinger (b n) z := fun z hz => by
    have h1 : DifferentiableAt ℝ (q n) z :=
      ((hq n).contDiffAt (isOpen_ball.mem_nhds (hs hz))).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ (fun z => conj (q n z)) z := conjCLE.differentiableAt.comp z h1
    have h3 := (hw n).1.differentiable (by simp) z
    have h4 := (hw n).2 z
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hz), ofReal_one, one_mul] at h4
    rw [(wirtinger_add (h3.const_mul _) (h2.const_mul _)).2, (wirtinger_const_mul _ h3).2,
      (wirtinger_const_mul _ h2).2, (wirtinger_conj h1).2, (wirtinger_const_mul _ h1).1, h4]
    refine Complex.ext ?_ (by simp [F])
    simp [F]
    ring
  choose u hu0 hu using fun n => exists_primitive isOpen_ball (convex_ball 0 χ.rIn) (ha n) (hb n)
    (hab n)
  have hwt := tendstoUniformly_cauchyTransform hR (fun n => (hFs n).continuousOn)
    (hF.continuousOn (.of_forall fun n => (hFs n).continuousOn)) hF
  have hat := ((ContinuousLinearMap.mul ℝ ℂ (-(1 / 2))).uniformContinuous.comp_tendstoUniformlyOn
    (hwt.tendstoUniformlyOn (s := ball 0 χ.rIn))).add
      (((ContinuousLinearMap.mul ℝ ℂ (I / 2)).comp (conjCLE : ℂ →L[ℝ] ℂ)).uniformContinuous
        |>.comp_tendstoUniformlyOn (hq'.mono hs))
  have hbt := (ContinuousLinearMap.mul ℝ ℂ (I / 2)).uniformContinuous.comp_tendstoUniformlyOn
    (hq'.mono hs)
  obtain ⟨u', hut, hu'⟩ := exists_tendsto_primitive (a := a) (b := b) hat hbt hu0 hu
  refine ⟨u', fun z => exp (-u' z) * α' z, fun z hz =>
    (hu' z hz).differentiableAt.differentiableWithinAt, ?_, fun z hz => ⟨by
      rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul], ?_, ?_⟩⟩
  rotate_left
  · exact (wirtinger_of_hasFDerivAt (hu' z hz)).2
  · exact (wirtinger_of_hasFDerivAt (hu' z hz)).1
  -- the exponentials converge
  have hu'c : ContinuousOn u' (ball 0 χ.rIn) := fun z hz =>
    (hu' z hz).continuousAt.continuousWithinAt
  have hα'c : ContinuousOn α' (ball 0 χ.rIn) :=
    (hα'.continuousOn (.of_forall fun n => (hα n).continuousOn)).mono hs
  have he : TendstoLocallyUniformlyOn (fun n z => exp (-u n z)) (fun z => exp (-u' z)) atTop
      (ball 0 χ.rIn) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
    intro K hK hKc
    exact (hut.mono hK).neg.comp_cexp (hKc.image_of_continuousOn
      (continuous_re.comp_continuousOn (hu'c.mono hK).neg)).bddAbove
  have hec : ContinuousOn (fun z => exp (-u' z)) (ball 0 χ.rIn) := hu'c.neg.cexp
  refine differentiableOn_of_tendsto (h := fun n z => exp (-u n z) * α n z) (fun n => ?_)
    (he.fun_mul₀ (hα'.mono hs).tendstoLocallyUniformlyOn hec hα'c) ?_
  · exact (contDiffOn_of_hasFDerivAt isOpen_ball (ha n) (hb n) (hu n)).neg.cexp.mul ((hα n).mono hs)
  · have h1 := he.fun_mul₀ ((ContinuousLinearMap.mul ℝ ℂ (1 / 2)).uniformContinuous
      |>.comp_tendstoUniformlyOn (hbar.mono hs)).tendstoLocallyUniformlyOn hec
        ((ContinuousLinearMap.mul ℝ ℂ (1 / 2)).continuous.comp continuous_const).continuousOn
    refine (h1.congr fun n z hz => ?_).congr_right fun z _ => by simp
    have h2 := ((hα n).contDiffAt (isOpen_ball.mem_nhds (hs hz))).differentiableAt (by simp)
    have h3 : fderiv ℝ (fun z => exp (-u n z) * α n z) z = _ :=
      ((hu n z hz).neg.cexp.mul h2.hasFDerivAt).fderiv
    refine (eq_wirtinger_of_fderiv_apply (a := exp (-u n z) * (wirtinger (α n) z - a n z * α n z))
      fun v => ?_).2.symm
    rw [h3]
    simp [form_apply, dbar, b, fderiv_apply_eq]
    ring

end SeibergWitten.PlaneVortex
