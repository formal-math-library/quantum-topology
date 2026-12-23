import Canon.Other.Proofs.Lemmas.Analysis.ParametricIntegral
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.DoubledDomain.RimCurve
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.DoubledDomain.Segments
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.HandleArc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The circles at a handle

In handle coordinates `(x, w, h)`: the lift of a point of the plane to a sheet, the rim of the
hole, and the meridian in the plane `x = 0`, with the points where it passes the plane.

## Main definitions

* `Canon.SurgeryDiagram.sheetPoint`: a lift;
* `Canon.SurgeryDiagram.meridianDisc`, `Canon.SurgeryDiagram.rimDisc`: discs in the two sides.

## Main results

* `Canon.SurgeryDiagram.meridian_zero_height`: the meridian near the plane;
* `Canon.SurgeryDiagram.exists_hasDerivAt_meridian`: there it moves to the right.
-/

noncomputable section

open Real (smoothTransition)
open Set
open scoped ContDiff Real Topology

namespace Canon.SurgeryDiagram

/-- The lift of a point over the plane to the sheet of the sign `s`. -/
def sheetPoint (s x y : ℝ) : ℝ × ℝ × ℝ := (x, s * √(potential x y), y - potential x y)

/-- The lifts lie on the surface. -/
theorem bump_sheetPoint {s x y : ℝ} (hs : s ^ 2 = 1) (hy : 0 ≤ potential x y) :
    bump (sheetPoint s x y).1 (sheetPoint s x y).2.1 (sheetPoint s x y).2.2 =
      (sheetPoint s x y).2.2 := by
  have h : (s * √(potential x y)) ^ 2 = potential x y := by
    rw [mul_pow, hs, Real.sq_sqrt hy, one_mul]
  exact bump_eq_iff.2 (by simp only [sheetPoint]; rw [h, sub_add_cancel])

/-- Off the edge and the rim the lift is smooth. -/
theorem contDiff_sheetPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : ℝ)
    {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hpos : ∀ z, 0 < potential (f z) (g z)) :
    ContDiff ℝ ∞ fun z => sheetPoint s (f z) (g z) := by
  have hp : ContDiff ℝ ∞ fun z => potential (f z) (g z) :=
    contDiff_potential.comp (hf.prodMk hg)
  exact hf.prodMk ((contDiff_const.mul (hp.sqrt fun z => (hpos z).ne')).prodMk (hg.sub hp))

/-- The flat disc in the hole. -/
def rimDisc (z : ℂ) : ℝ × ℝ × ℝ := (z.re / 2, 0, 1 + z.im / 2)

theorem contDiff_rimDisc : ContDiff ℝ ∞ rimDisc :=
  ((Complex.reCLM.contDiff.div_const 2).prodMk (contDiff_const.prodMk
    (contDiff_const.add (Complex.imCLM.contDiff.div_const 2))))

theorem holeDist_rimDisc (z : ℂ) :
    holeDist (rimDisc z).1 (rimDisc z).2.2 = ‖z‖ ^ 2 / 4 := by
  rw [Complex.sq_norm, Complex.normSq_apply, holeDist, rimDisc]
  ring

/-- The boundary of the disc in the hole is on the surface. -/
theorem bump_rimDisc_rim {z : ℂ} (hz : ‖z‖ = 1) :
    bump (rimDisc z).1 (rimDisc z).2.1 (rimDisc z).2.2 = (rimDisc z).2.2 := by
  refine bump_eq_iff.2 ?_
  rw [show (rimDisc z).2.1 = 0 from rfl, zero_pow two_ne_zero, add_zero, potential,
    holeDist_rimDisc, hz, one_pow, weight_rim, mul_zero]

/-- The disc in the hole is on the side of `bump - h` where it is not negative. -/
theorem rimDisc_side {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 ≤ bump (rimDisc z).1 (rimDisc z).2.1 (rimDisc z).2.2 - (rimDisc z).2.2 := by
  rw [bump_sub_eq (by simp [rimDisc]), show (rimDisc z).2.1 = 0 from rfl, zero_pow two_ne_zero,
    add_zero, zero_sub, Left.nonneg_neg_iff, potential]
  refine mul_nonpos_of_nonneg_of_nonpos ?_ (weight_rim ▸ monotone_weight ?_)
  · have := Complex.abs_im_le_norm z
    simp only [rimDisc]
    linarith [(abs_le.1 (this.trans hz)).1]
  · rw [holeDist_rimDisc]
    nlinarith [norm_nonneg z]

theorem exists_meridianFactor : ∃ K : ℝ → ℝ, ContDiff ℝ ∞ K ∧ (∀ y, 0 < K y) ∧
    ∀ y ∈ Icc (0 : ℝ) (1 / 2), (1 / 2 - y) * K y = weight (holeDist 0 y) := by
  set f : ℝ → ℝ := fun y => weight ((y - 1) ^ 2)
  have hf : ContDiff ℝ ∞ f := contDiff_weight.comp (by fun_prop)
  set q : ℝ → ℝ := fun y => -hadamardSlope f (1 / 2) (y - 1 / 2, 1)
  have hq : ContDiff ℝ ∞ q :=
    ((contDiff_hadamardSlope hf _).comp (by fun_prop)).neg
  have he : ∀ y, (1 / 2 - y) * q y = f y := fun y => by
    have h := smul_hadamardSlope hf (1 / 2) (y - 1 / 2) 1
    have h0 : f (1 / 2) = 0 := by norm_num [f, show ((1 : ℝ) / 4) = (1 / 2 - 1) ^ 2 by norm_num,
      weight_rim]
    rw [h0, sub_zero, smul_eq_mul, smul_eq_mul, mul_one, add_sub_cancel] at h
    simp only [q]
    linarith
  have hpos : ∀ y ∈ Icc (0 : ℝ) (1 / 2), 0 < q y := fun y hy => by
    rcases hy.2.eq_or_lt with rfl | hy'
    · have hi : HasDerivAt (fun y : ℝ => (y - 1) ^ 2) (-1) (1 / 2) :=
        (((hasDerivAt_id' (1 / 2 : ℝ)).sub_const 1).fun_pow 2).congr_deriv (by norm_num)
      have hd : HasDerivAt f (16 * -1) (1 / 2) :=
        hasDerivAt_weight_rim.comp_of_eq _ hi (by norm_num)
      simp only [q, sub_self, hadamardSlope_zero, fderiv_apply_one_eq_deriv, hd.deriv]
      norm_num
    · have h0 : 0 < (1 / 2 - y) * q y := by
        rw [he]
        exact weight_pos (by nlinarith)
      exact pos_of_mul_pos_right h0 (by linarith)
  obtain ⟨K, hK, hKpos, heq⟩ := exists_contDiff_pos_eqOn_Icc hq (by norm_num) hpos
  exact ⟨K, hK, hKpos, fun y hy => by rw [heq hy, he]; simp [f, holeDist]⟩

/-- A positive smooth function giving the potential between the edge and the hole. -/
def meridianFactor : ℝ → ℝ := exists_meridianFactor.choose

theorem meridianFactor_pos (y : ℝ) : 0 < meridianFactor y :=
  exists_meridianFactor.choose_spec.2.1 y

theorem contDiff_meridianFactor : ContDiff ℝ ∞ meridianFactor :=
  exists_meridianFactor.choose_spec.1

theorem potential_eq_meridianFactor {y : ℝ} (hy : y ∈ Icc (0 : ℝ) (1 / 2)) :
    potential 0 y = y * (1 / 2 - y) * meridianFactor y := by
  rw [potential, ← exists_meridianFactor.choose_spec.2.2 y hy, meridianFactor]
  ring

/-- The disc of the meridian, in the plane `x = 0`. -/
def meridianDisc (z : ℂ) : ℝ × ℝ × ℝ :=
  (0, -(z.im * √(meridianFactor ((1 + z.re) / 4)) / 4),
    (1 + z.re) / 4 - (z.im * √(meridianFactor ((1 + z.re) / 4)) / 4) ^ 2)

theorem contDiff_meridianDisc : ContDiff ℝ ∞ meridianDisc := by
  have hy : ContDiff ℝ ∞ fun z : ℂ => (1 + z.re) / 4 :=
    (contDiff_const.add Complex.reCLM.contDiff).div_const 4
  have hw : ContDiff ℝ ∞ fun z : ℂ => z.im * √(meridianFactor ((1 + z.re) / 4)) / 4 :=
    (Complex.imCLM.contDiff.mul ((contDiff_meridianFactor.comp hy).sqrt
      fun z => (meridianFactor_pos _).ne')).div_const 4
  exact contDiff_const.prodMk (hw.neg.prodMk (hy.sub (hw.pow 2)))

theorem injective_meridianDisc : Function.Injective meridianDisc := fun z z' e => by
  simp only [meridianDisc, Prod.mk.injEq, true_and] at e
  obtain ⟨e1, e2⟩ := e
  rw [neg_inj] at e1
  rw [e1] at e2
  have hre : z.re = z'.re := by linarith
  rw [hre] at e1
  exact Complex.ext hre (mul_right_cancel₀
    (Real.sqrt_pos.2 (meridianFactor_pos _)).ne' (by linarith))

/-- The square of `w` on the disc of the meridian against the potential. -/
theorem meridianDisc_sub {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (meridianDisc z).2.1 ^ 2 - potential 0 ((meridianDisc z).2.2 + (meridianDisc z).2.1 ^ 2) =
      (‖z‖ ^ 2 - 1) * meridianFactor ((1 + z.re) / 4) / 16 := by
  have hre := abs_le.1 ((Complex.abs_re_le_norm z).trans hz)
  simp only [meridianDisc, neg_sq, sub_add_cancel]
  rw [potential_eq_meridianFactor ⟨by linarith, by linarith⟩, div_pow, mul_pow,
    Real.sq_sqrt (meridianFactor_pos _).le, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The boundary of the disc of the meridian is on the surface. -/
theorem bump_meridianDisc_rim {z : ℂ} (hz : ‖z‖ = 1) :
    bump (meridianDisc z).1 (meridianDisc z).2.1 (meridianDisc z).2.2 = (meridianDisc z).2.2 := by
  refine bump_eq_iff.2 (sub_eq_zero.1 ?_)
  rw [show (meridianDisc z).1 = 0 from rfl, meridianDisc_sub hz.le, hz]
  norm_num

theorem sq_meridianDisc_le {z : ℂ} (hz : ‖z‖ ≤ 1) : (meridianDisc z).2.1 ^ 2 ≤ 1 / 2 := by
  have h := meridianDisc_sub hz
  have hre := abs_le.1 ((Complex.abs_re_le_norm z).trans hz)
  have hy : (meridianDisc z).2.2 + (meridianDisc z).2.1 ^ 2 = (1 + z.re) / 4 := by
    simp [meridianDisc]
  rw [hy, potential] at h
  nlinarith [mul_le_of_le_one_right (show (0 : ℝ) ≤ (1 + z.re) / 4 by linarith)
    (weight_le_one (holeDist 0 ((1 + z.re) / 4))),
    mul_nonneg (sub_nonneg.2 (pow_le_one₀ (norm_nonneg z) hz : ‖z‖ ^ 2 ≤ 1))
      (meridianFactor_pos ((1 + z.re) / 4)).le]

/-- The time at which the meridian passes the point of the plane over `w`, for `|w| ≤ 3 / 5`. -/
def meridianTime (w : ℝ) : ℝ :=
  if w ≤ 0 then Real.arccos (4 * w ^ 2 - 1) / (2 * π)
  else 1 - Real.arccos (4 * w ^ 2 - 1) / (2 * π)

theorem unitLoop_re (t : ℝ) : (RegularFunction.unitLoop t).re = Real.cos (2 * π * t) := by
  rw [RegularFunction.unitLoop, Complex.exp_ofReal_mul_I_re]

theorem unitLoop_im (t : ℝ) : (RegularFunction.unitLoop t).im = Real.sin (2 * π * t) := by
  rw [RegularFunction.unitLoop, Complex.exp_ofReal_mul_I_im]

theorem norm_unitLoop (t : ℝ) : ‖RegularFunction.unitLoop t‖ = 1 := by
  rw [RegularFunction.unitLoop, Complex.norm_exp_ofReal_mul_I]

/-- Near the edge the meridian runs in the plane. -/
theorem meridian_zero_height {w : ℝ} (hw : |w| ≤ 3 / 5) :
    meridianTime w ∈ Ioo (0 : ℝ) 1 ∧
      meridianDisc (RegularFunction.unitLoop (meridianTime w)) = (0, w, 0) := by
  have hw2 : w ^ 2 ≤ 9 / 25 := by rw [← sq_abs]; nlinarith [abs_nonneg w]
  set A := Real.arccos (4 * w ^ 2 - 1)
  have hA0 : 0 < A := Real.arccos_pos.2 (by linarith)
  have hA1 : A ≤ π := Real.arccos_le_pi _
  have hcos : Real.cos A = 4 * w ^ 2 - 1 :=
    Real.cos_arccos (by linarith [sq_nonneg w]) (by linarith)
  have hsin : 0 ≤ Real.sin A := Real.sin_nonneg_of_nonneg_of_le_pi hA0.le hA1
  have hdiv : 0 < A / (2 * π) ∧ A / (2 * π) < 1 :=
    ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith [Real.pi_pos]⟩
  have hK : (1 / 2 - w ^ 2) * meridianFactor (w ^ 2) = 1 := by
    have h := exists_meridianFactor.choose_spec.2.2 (w ^ 2) ⟨sq_nonneg w, by linarith⟩
    rw [weight_eq_one (by unfold holeDist; nlinarith)] at h
    exact h
  have hmid : 2 * π * (A / (2 * π)) = A := by field_simp
  obtain ⟨σ, hσ, hc, hs, hw', hmem⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧
      Real.cos (2 * π * meridianTime w) = Real.cos A ∧
      Real.sin (2 * π * meridianTime w) = σ * Real.sin A ∧ 0 ≤ -(σ * w) ∧
      meridianTime w ∈ Ioo (0 : ℝ) 1 := by
    by_cases h : w ≤ 0
    · refine ⟨1, one_pow 2, ?_, ?_, by linarith, ?_⟩
      · rw [meridianTime, if_pos h, hmid]
      · rw [meridianTime, if_pos h, hmid, one_mul]
      · rw [meridianTime, if_pos h]; exact hdiv
    · refine ⟨-1, by norm_num, ?_, ?_, by linarith, ?_⟩
      · rw [meridianTime, if_neg h, mul_sub, mul_one, hmid, Real.cos_two_pi_sub]
      · rw [meridianTime, if_neg h, mul_sub, mul_one, hmid, Real.sin_two_pi_sub, neg_one_mul]
      · rw [meridianTime, if_neg h]; constructor <;> linarith [hdiv.1, hdiv.2]
  refine ⟨hmem, ?_⟩
  have hv : σ * Real.sin A * √(meridianFactor (w ^ 2)) / 4 = -w := by
    have h2 : (Real.sin A * √(meridianFactor (w ^ 2)) / 4) ^ 2 = (σ * w) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (meridianFactor_pos _).le, Real.sin_sq, hcos, mul_pow,
        hσ]
      nlinarith
    have h3 := (sq_eq_sq₀ (by positivity) hw').1 (h2.trans (by ring))
    rw [show σ * Real.sin A * √(meridianFactor (w ^ 2)) / 4 =
      σ * (Real.sin A * √(meridianFactor (w ^ 2)) / 4) by ring, h3]
    nlinarith
  simp only [meridianDisc, unitLoop_re, unitLoop_im, hc, hs, hcos,
    show (1 + (4 * w ^ 2 - 1)) / 4 = w ^ 2 by ring, hv, neg_neg, neg_sq, sub_self]

/-- The coordinates of a derivative in `ℝ × ℝ × ℝ`. -/
theorem hasDerivAt_components {f : ℝ → ℝ × ℝ × ℝ} {f' : ℝ × ℝ × ℝ} {t : ℝ}
    (h : HasDerivAt f f' t) :
    HasDerivAt (fun t => (f t).1) f'.1 t ∧ HasDerivAt (fun t => (f t).2.1) f'.2.1 t ∧
      HasDerivAt (fun t => (f t).2.2) f'.2.2 t :=
  have h2 : HasDerivAt (fun t => (f t).2) f'.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h
  ⟨(ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h,
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h2,
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h2⟩

/-- The meridian passes the points of the plane from left to right. -/
theorem strictMonoOn_meridianTime : StrictMonoOn meridianTime (Icc (-(3 / 5)) (3 / 5)) := by
  intro a ha b hb hab
  have h2π : 0 < 2 * π := by positivity
  have hmem : ∀ w ∈ Icc (-(3 / 5) : ℝ) (3 / 5), 4 * w ^ 2 - 1 ∈ Icc (-1 : ℝ) 1 := fun w hw =>
    ⟨by linarith [sq_nonneg w], by nlinarith [hw.1, hw.2]⟩
  unfold meridianTime
  split_ifs with h1 h2 h2
  · gcongr ?_ / (2 * π)
    exact Real.strictAntiOn_arccos (hmem b hb) (hmem a ha) (by nlinarith)
  · have hA : Real.arccos (4 * a ^ 2 - 1) / (2 * π) ≤ 1 / 2 := by
      rw [div_le_iff₀ h2π]; linarith [Real.arccos_le_pi (4 * a ^ 2 - 1)]
    have hB : Real.arccos (4 * b ^ 2 - 1) / (2 * π) < 1 / 2 := by
      have := Real.strictAntiOn_arccos (show (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num) (hmem b hb)
        (by nlinarith [pow_pos (not_le.1 h2) 2])
      rw [Real.arccos_neg_one] at this
      rw [div_lt_iff₀ h2π]; linarith
    linarith
  · linarith
  · gcongr 1 - ?_ / (2 * π)
    exact Real.strictAntiOn_arccos (hmem a ha) (hmem b hb) (by nlinarith)

/-- Where it passes the plane the meridian moves to the right along it. -/
theorem exists_hasDerivAt_meridian {w : ℝ} (hw : |w| < 3 / 5) :
    ∃ d, 0 < d ∧ HasDerivAt (fun t => meridianDisc (RegularFunction.unitLoop t)) (0, d, 0)
      (meridianTime w) := by
  obtain ⟨-, he⟩ := meridian_zero_height hw.le
  set t₀ := meridianTime w
  set m := fun t => meridianDisc (RegularFunction.unitLoop t) with hm
  have hc : ContDiff ℝ ∞ m := contDiff_meridianDisc.comp RegularFunction.contDiff_unitLoop
  have hd := (hc.differentiable (by simp) t₀).hasDerivAt
  -- on the meridian near the plane `y = w ^ 2`
  have hnear : ∀ᶠ t in 𝓝 t₀, (m t).2.2 = 0 := by
    have hlt : (m t₀).2.2 + (m t₀).2.1 ^ 2 < 3 / 8 := by
      simp only [hm, he]
      have := sq_lt_sq.2 (show |w| < |(3 / 5 : ℝ)| by rwa [abs_of_pos (by norm_num : (0:ℝ) < 3/5)])
      linarith
    have hcont : Continuous fun t => (m t).2.2 + (m t).2.1 ^ 2 :=
      (continuous_snd.snd.comp hc.continuous).add ((continuous_snd.fst.comp hc.continuous).pow 2)
    filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds hlt)] with t ht
    have := bump_eq_iff.1 (bump_meridianDisc_rim (norm_unitLoop t))
    change (m t).2.1 ^ 2 = potential (m t).1 ((m t).2.2 + (m t).2.1 ^ 2) at this
    rw [potential_eq_self_of_le ht.le] at this
    linarith
  obtain ⟨hx1, hw1, hh1⟩ := hasDerivAt_components hd
  have hx : (deriv m t₀).1 = 0 := hx1.unique (hasDerivAt_const t₀ 0)
  have hh : (deriv m t₀).2.2 = 0 :=
    hh1.unique ((hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq hnear)
  refine ⟨(deriv m t₀).2.1, ?_, hd.congr_deriv (Prod.ext hx (Prod.ext rfl hh))⟩
  set u := 2 * π * t₀
  have hu : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t₀ :=
    ((hasDerivAt_id' t₀).const_mul (2 * π)).congr_deriv (mul_one _)
  have hcos : HasDerivAt (fun t : ℝ => (1 + Real.cos (2 * π * t)) / 4)
      (-(Real.sin u * (2 * π)) / 4) t₀ :=
    (((Real.hasDerivAt_cos u).comp t₀ hu).const_add 1).div_const 4 |>.congr_deriv (by ring)
  set k := fun t => √(meridianFactor ((1 + Real.cos (2 * π * t)) / 4))
  have hk : 0 < k t₀ := Real.sqrt_pos.2 (meridianFactor_pos _)
  -- the level along the meridian is `(1 + cos) / 4`
  have hy : 2 * w * (deriv m t₀).2.1 = -(Real.sin u * (2 * π)) / 4 := by
    have := (hh1.fun_add (hw1.fun_pow 2)).unique (hcos.congr_of_eventuallyEq
      (.of_forall fun t => by simp [hm, meridianDisc, unitLoop_re]))
    rw [hh, zero_add] at this
    simpa [hm, he] using this
  have hW : Real.sin u * k t₀ / 4 = -w := by
    have := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) he
    simp only [meridianDisc, unitLoop_re, unitLoop_im] at this
    simp only [k, u]
    linarith
  rcases eq_or_ne w 0 with rfl | hw0
  · -- at the bottom
    have hu' : u = π := by
      simp only [u, t₀, meridianTime, if_pos le_rfl]
      norm_num [Real.arccos_neg_one]
      field_simp
    have hs : DifferentiableAt ℝ k t₀ :=
      ((contDiff_meridianFactor.comp (by fun_prop : ContDiff ℝ ∞ fun t : ℝ =>
        (1 + Real.cos (2 * π * t)) / 4)).sqrt
          fun t => (meridianFactor_pos _).ne').differentiable (by simp) t₀
    have hsin : HasDerivAt (fun t => Real.sin (2 * π * t)) (Real.cos u * (2 * π)) t₀ :=
      (Real.hasDerivAt_sin u).comp t₀ hu
    have hf : HasDerivAt (fun t => -(Real.sin (2 * π * t) * k t / 4))
        (-(Real.cos u * (2 * π) * k t₀ / 4)) t₀ :=
      ((hsin.fun_mul hs.hasDerivAt).div_const 4).fun_neg.congr_deriv (by
        have h0 : Real.sin (2 * π * t₀) = 0 := (congrArg Real.sin hu').trans Real.sin_pi
        rw [h0, zero_mul, add_zero])
    rw [hw1.unique (hf.congr_of_eventuallyEq (.of_forall fun t => by
      simp [hm, k, meridianDisc, unitLoop_re, unitLoop_im])), hu', Real.cos_pi]
    have : 0 < 2 * π * k t₀ := by positivity
    linarith
  · have h1 : w * ((deriv m t₀).2.1 * k t₀ - π) = 0 := by
      have : Real.sin u * k t₀ = -(4 * w) := by linarith
      linear_combination k t₀ / 2 * hy - π / 4 * this
    have h2 := (mul_eq_zero.1 h1).resolve_left hw0
    exact pos_of_mul_pos_left (by linarith [Real.pi_pos]) hk.le

end Canon.SurgeryDiagram
