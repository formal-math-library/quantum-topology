import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.DiscLinking
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TwistedSlide
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Meridians of the inner circle and of the twisted crescent

A vertical circle through the origin is a meridian both of the inner circle of the crescent band
and of the twisted crescent, and the inner circle is a meridian of it. The outer circle is a
meridian of the twisted crescent.

## Main results

* `Canon.SurgeryExamples.isMeridian_meridianCircle_twistedCrescent`
* `Canon.SurgeryExamples.isMeridian_outer`
-/

noncomputable section

open Set Function Real Filter Metric
open scoped ContDiff Topology

namespace Canon.SurgeryExamples

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The vertical circle that meets the inner circle at its centre plane and passes through the
origin. -/
def meridianCircle (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[exp (-1) * (cos (2 * π * t) - 1), 0, exp (-1) * sin (2 * π * t)]

/-- The horizontal disc of radius `r` at height `h`. -/
def flatDisc (r h : ℝ) (z : ℂ) : EuclideanSpace ℝ (Fin 3) := !₂[r * z.re, r * z.im, h]

/-- The flat disc is smooth. -/
lemma contDiff_flatDisc (r h : ℝ) : ContDiff ℝ ∞ (flatDisc r h) :=
  contDiff_euclidean.2 fun j => by
    fin_cases j <;> simp [flatDisc]
    exacts [contDiff_const.mul Complex.reCLM.contDiff, contDiff_const.mul Complex.imCLM.contDiff,
      contDiff_const]

private lemma hasFDerivAt_apply {η : ℂ → E} (hη : ContDiff ℝ ∞ η) (z : ℂ) (j : Fin 3) :
    HasFDerivAt (fun z => η z j) ((EuclideanSpace.proj (𝕜 := ℝ) j).comp (fderiv ℝ η z)) z :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp z
    (hη.differentiable (by simp) z).hasFDerivAt

private lemma fderiv_flatDisc (r h : ℝ) (z w : ℂ) :
    fderiv ℝ (flatDisc r h) z w = !₂[r * w.re, r * w.im, 0] := by
  have hd := hasFDerivAt_apply (contDiff_flatDisc r h) z
  have h0 := hd 0
  have h1 := hd 1
  have h2 := hd 2
  simp [flatDisc] at h0 h1 h2
  ext j
  fin_cases j
  · simpa using DFunLike.congr_fun (h0.unique ((Complex.reCLM.hasFDerivAt (x := z)).const_mul r)) w
  · simpa using DFunLike.congr_fun (h1.unique ((Complex.imCLM.hasFDerivAt (x := z)).const_mul r)) w
  · simpa using DFunLike.congr_fun (h2.unique (hasFDerivAt_const h z)) w

/-- The flat disc is immersed. -/
lemma injective_fderiv_flatDisc {r : ℝ} (hr : r ≠ 0) (h : ℝ) (z : ℂ) :
    Injective (fderiv ℝ (flatDisc r h) z) := fun v w e => by
  rw [fderiv_flatDisc, fderiv_flatDisc] at e
  have e0 := congrArg (fun p : E => p 0) e
  have e1 := congrArg (fun p : E => p 1) e
  simp [hr] at e0 e1
  exact Complex.ext e0 e1

/-- The flat disc is embedded. -/
lemma injective_flatDisc {r : ℝ} (hr : r ≠ 0) (h : ℝ) : Injective (flatDisc r h) := fun v w e => by
  have e0 := congrArg (fun p : E => p 0) e
  have e1 := congrArg (fun p : E => p 1) e
  simp [flatDisc, hr] at e0 e1
  exact Complex.ext e0 e1

/-- The edge of the flat disc is the horizontal circle. -/
lemma range_circle (r h : ℝ) : range (circle r h) = flatDisc r h '' sphere 0 1 := by
  rw [← range_rimPoint, ← range_comp]
  refine congrArg range (funext fun t => ?_)
  simp only [comp_apply, flatDisc, circle, rimPoint_eq, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

private lemma norm_le_six {x : E} (h : ∀ j, |x j| ≤ 3) : ‖x‖ ≤ 6 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_le_left (by norm_num)]
  simp only [Real.norm_eq_abs]
  nlinarith [h 0, h 1, h 2, abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2)]

/-- The flat discs of the model lie in the ball of radius six. -/
lemma norm_flatDisc_le {r h : ℝ} (hr : |r| ≤ 3) (hh : |h| ≤ 3) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖flatDisc r h z‖ ≤ 6 := by
  have a := (Complex.abs_re_le_norm z).trans hz
  have b := (Complex.abs_im_le_norm z).trans hz
  refine norm_le_six fun j => ?_
  fin_cases j <;> simp [flatDisc, abs_mul, hh]
  · nlinarith [abs_nonneg r, abs_nonneg z.re]
  · nlinarith [abs_nonneg r, abs_nonneg z.im]

/-- The disc in the vertical plane that the meridian circle bounds, moved by `a`. -/
private def sideDisc (a : E) (z : ℂ) : E :=
  (!₂[exp (-1) * (z.re - 1), 0, exp (-1) * z.im] : E) + a

private lemma contDiff_sideDisc (a : E) : ContDiff ℝ ∞ (sideDisc a) := by
  refine (contDiff_euclidean.2 fun j => ?_).add contDiff_const
  fin_cases j <;> simp
  exacts [contDiff_const.mul (Complex.reCLM.contDiff.sub contDiff_const), contDiff_const,
    contDiff_const.mul Complex.imCLM.contDiff]

private lemma fderiv_sideDisc (a : E) (z w : ℂ) :
    fderiv ℝ (sideDisc a) z w = !₂[exp (-1) * w.re, 0, exp (-1) * w.im] := by
  have hd := hasFDerivAt_apply (contDiff_sideDisc a) z
  have h0 := hd 0
  have h1 := hd 1
  have h2 := hd 2
  simp [sideDisc] at h0 h1 h2
  ext j
  fin_cases j
  · simpa using DFunLike.congr_fun (h0.unique
      (((Complex.reCLM.hasFDerivAt (x := z)).sub_const 1).const_mul (exp (-1)))) w
  · simpa using DFunLike.congr_fun (h1.unique (hasFDerivAt_const (a 1) z)) w
  · simpa using DFunLike.congr_fun (h2.unique
      ((Complex.imCLM.hasFDerivAt (x := z)).const_mul (exp (-1)))) w

private lemma sideDisc_injective (a : E) : Injective (sideDisc a) := fun v w e => by
  have e := add_right_cancel e
  have e0 := congrArg (fun p : E => p 0) e
  have e1 := congrArg (fun p : E => p 2) e
  simp [exp_ne_zero] at e0 e1
  exact Complex.ext e0 e1

private lemma range_meridianCircle_add (a : E) :
    range (fun t => meridianCircle t + a) = sideDisc a '' sphere 0 1 := by
  rw [← range_rimPoint, ← range_comp]
  refine congrArg range (funext fun t => ?_)
  simp only [comp_apply, sideDisc, meridianCircle, rimPoint_eq, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- The vertical vector field in the second direction gives the meridian circle linking number
zero. -/
theorem hasPushOffLinking_meridianCircle (a : EuclideanSpace ℝ (Fin 3)) :
    HasPushOffLinking (fun t => meridianCircle t + a)
      (fun _ => EuclideanSpace.single (1 : Fin 3) 1) 0 := by
  have h := hasPushOffLinking_rim_zero (η := sideDisc a)
    (v := fun _ => EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) (contDiff_sideDisc a)
    (fun z _ v w e => by
      rw [fderiv_sideDisc, fderiv_sideDisc] at e
      have e0 := congrArg (fun p : E => p 0) e
      have e1 := congrArg (fun p : E => p 2) e
      simp [exp_ne_zero] at e0 e1
      exact Complex.ext e0 e1)
    (sideDisc_injective a).injOn contDiff_const (fun _ => rfl) fun t w e => by
      have e1 := congrArg (fun p : E => p 1) e
      simp [fderiv_sideDisc] at e1
  convert h using 2
  simp only [sideDisc, meridianCircle, rimPoint_eq, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- The meridian circle has the second coordinate vector as a framing. -/
theorem isFraming_meridianCircle (a : EuclideanSpace ℝ (Fin 3)) :
    IsFraming (fun t => meridianCircle t + a) fun _ => EuclideanSpace.single (1 : Fin 3) 1 := by
  have hs : ContDiff ℝ ∞ meridianCircle := contDiff_euclidean.2 fun j => by
    fin_cases j <;> simp [meridianCircle] <;> fun_prop
  refine ⟨contDiff_const, fun _ => rfl, fun t c e => ?_⟩
  have h := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
    ((hs.differentiable (by simp) t).hasDerivAt.add_const a)
  simp [Function.comp_def, meridianCircle] at h
  have h0 := h.unique (hasDerivAt_const t (a 1))
  have e1 := congrArg (fun p : E => p 1) e
  simp [deriv_add_const, h0] at e1

private lemma isMeridian_meridianCircle {M : Link} {i : Fin M.numComponents} {c : ℝ → E} (a : E)
    (hi : M.curve i = fun t => c t + a)
    (hk : ∀ k, k ≠ i → ∀ t, 1 < ‖M.curve k t - a‖)
    (hmid : c (1 / 2) = !₂[-exp (-1), 0, 0]) (hacross : deriv c (1 / 2) 1 ≠ 0)
    (honce : ∀ t, c t 1 = 0 → -(2 * exp (-1)) ≤ c t 0 → c t 0 ≤ 0 → c t = c (1 / 2)) :
    M.IsMeridian i fun t => meridianCircle t + a := by
  refine ⟨sideDisc a, ⟨contDiff_sideDisc a, fun z _ v w e => ?_, (sideDisc_injective a).injOn,
    ⟨1 / 2, ?_, fun z e => ?_⟩, fun z hz hz0 hm => ?_⟩, range_meridianCircle_add a⟩
  · rw [fderiv_sideDisc, fderiv_sideDisc] at e
    have e0 := congrArg (fun p : E => p 0) e
    have e1 := congrArg (fun p : E => p 2) e
    simp [exp_ne_zero] at e0 e1
    exact Complex.ext e0 e1
  · rw [hi]
    simp only [hmid, sideDisc]
    congr 1
    ext j
    fin_cases j <;> simp
  · refine hacross ?_
    rw [hi, deriv_add_const, fderiv_sideDisc] at e
    rw [← e]
    simp
  · rw [mem_closedBall_zero_iff] at hz
    have b := abs_le.1 ((Complex.abs_re_le_norm z).trans hz)
    have he : 0 < exp (-1) := exp_pos _
    obtain ⟨k, t, ht⟩ := mem_iUnion.1 hm
    rcases eq_or_ne k i with rfl | h
    · rw [hi] at ht
      have e := add_right_cancel ht
      refine hz0 (sideDisc_injective a ?_)
      show sideDisc a z = sideDisc a 0
      have hz1 : c t = c (1 / 2) := honce t (by rw [e]; simp) (by rw [e]; simp; nlinarith)
        (by rw [e]; simp; nlinarith)
      simp only [sideDisc, ← e, hz1, hmid]
      congr 1
      ext j
      fin_cases j <;> simp
    · have h1 := hk k h t
      rw [ht, sideDisc, add_sub_cancel_right] at h1
      refine h1.not_ge ?_
      have hn : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
        have := Complex.sq_norm z
        rw [Complex.normSq_apply] at this
        nlinarith [norm_nonneg z]
      have he2 : exp (-1) ≤ 1 / 2 := by
        rw [exp_neg, ← one_div]
        exact one_div_le_one_div_of_le two_pos exp_one_gt.le
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_le_left zero_le_one]
      simp only [Real.norm_eq_abs, sq_abs]
      simp
      have h4 : (z.re - 1) ^ 2 + z.im ^ 2 ≤ 4 := by nlinarith [b.1]
      nlinarith [mul_le_mul (mul_le_mul he2 he2 he.le (by norm_num : (0 : ℝ) ≤ 1 / 2)) h4
        (by positivity) (by norm_num)]

/-- The meridian circle is a meridian of the inner circle, among components at distance more
than one. -/
theorem isMeridian_meridianCircle_inner {M : Link} {i : Fin M.numComponents}
    (a : EuclideanSpace ℝ (Fin 3)) (hi : M.curve i = fun t => circle (exp (-1)) 0 t + a)
    (hk : ∀ k, k ≠ i → ∀ t, 1 < ‖M.curve k t - a‖) :
    M.IsMeridian i fun t => meridianCircle t + a := by
  refine isMeridian_meridianCircle a hi hk ?_ ?_
    fun t h1 h2 h3 => ?_
  · ext j
    fin_cases j <;> simp [circle, show 2 * π * (2 : ℝ)⁻¹ = π by ring]
  · simp [deriv_circle, show 2 * π * (2 : ℝ)⁻¹ = π by ring, exp_ne_zero, pi_ne_zero]
  · simp [circle, exp_ne_zero] at h1 h3
    have hc : cos (2 * π * t) = -1 := by
      rcases sin_eq_zero_iff_cos_eq.1 h1 with h | h
      · rw [h] at h3; linarith [exp_pos (-1)]
      · exact h
    ext j
    fin_cases j <;> simp [circle, h1, hc, show 2 * π * (2 : ℝ)⁻¹ = π by ring]

private lemma twistedCrescent_half : twistedCrescent (1 / 2) = !₂[-exp (-1), 0, 0] ∧
    deriv twistedCrescent (1 / 2) 1 ≠ 0 := by
  have hp : 2 * π * (2 : ℝ)⁻¹ = π := by ring
  have hτ : crescentTurn (1 / 2) = 1 / 2 := by
    simp [crescentTurn, crescentAngle, hp]
    field_simp
  have ho : outerPart (1 / 2) = 0 := smoothTransition.zero_of_nonpos (by simp [hp]; norm_num)
  refine ⟨?_, fun h => ?_⟩
  · simp only [twistedCrescent, slidRadius, slidHeight, ho, hτ, crescentRadius_eq]
    ext j
    fin_cases j <;> simp [circle, hp]
  · have e := twistedCrescent_dot (1 / 2)
    rw [hτ] at e
    rw [one_div] at h e
    simp [angular, hp, h, (slidRadius_pos _).ne', pi_ne_zero] at e

/-- The meridian circle is a meridian of the twisted crescent, among components at distance more
than one. -/
theorem isMeridian_meridianCircle_twistedCrescent {M : Link} {i : Fin M.numComponents}
    (a : EuclideanSpace ℝ (Fin 3)) (hi : M.curve i = fun t => twistedCrescent t + a)
    (hk : ∀ k, k ≠ i → ∀ t, 1 < ‖M.curve k t - a‖) :
    M.IsMeridian i fun t => meridianCircle t + a := by
  refine isMeridian_meridianCircle a hi hk
    twistedCrescent_half.1 twistedCrescent_half.2 fun u h1 h2 h3 => ?_
  have hp := pi_pos
  have hr := slidRadius_pos u
  have he2 : exp (-1) < 1 / 2 := by
    rw [exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt two_pos exp_one_gt
  simp [twistedCrescent, circle, hr.ne'] at h1 h2 h3
  rw [two_pi_mul_crescentTurn] at h1
  have hb := abs_le.1 (abs_sin_le_one (2 * π * u))
  have hA : crescentAngle u = π := by
    obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 h1
    have hn1 : ((0 : ℤ) : ℝ) < n := by
      push_cast; unfold crescentAngle at hn; nlinarith
    have hn2 : (n : ℝ) < ((2 : ℤ) : ℝ) := by
      push_cast; unfold crescentAngle at hn; nlinarith
    rw [Int.cast_lt] at hn1 hn2
    obtain rfl : n = 1 := by omega
    simpa using hn.symm
  have hcτ : cos (2 * π * crescentTurn u) = -1 := by rw [two_pi_mul_crescentTurn, hA, cos_pi]
  rw [hcτ] at h2
  have hs : sin (2 * π * u) = 0 := by
    unfold crescentAngle at hA
    nlinarith
  have ho : outerPart u = 0 := by
    rcases sin_eq_zero_iff_cos_eq.1 hs with h | h
    · exfalso
      have ho1 : outerPart u = 1 := smoothTransition.one_of_one_le (by rw [h]; norm_num)
      rw [slidRadius, crescentRadius_eq, ho1] at h2
      norm_num at h2
      have := pushOff_radius_gt (show (3 : ℝ) ∈ Icc (0 : ℝ) 3 by norm_num) (crescentTurn u)
      linarith
    · exact smoothTransition.zero_of_nonpos (by rw [h]; norm_num)
  rw [twistedCrescent_half.1]
  simp only [twistedCrescent, slidRadius, slidHeight, ho, crescentRadius_eq]
  ext j
  fin_cases j <;> simp [circle, two_pi_mul_crescentTurn, hA]

/-- The inner circle is a meridian of the meridian circle, among components outside the unit
ball. -/
theorem isMeridian_inner {M : Link} {i : Fin M.numComponents} (hi : M.curve i = meridianCircle)
    (hk : ∀ k, k ≠ i → ∀ t, 1 < ‖M.curve k t‖) : M.IsMeridian i (circle (exp (-1)) 0) := by
  have he : 0 < exp (-1) := exp_pos _
  refine ⟨flatDisc (exp (-1)) 0, ⟨contDiff_flatDisc _ _,
    fun z _ => injective_fderiv_flatDisc he.ne' _ z, (injective_flatDisc he.ne' _).injOn,
    ⟨0, ?_, fun z e => ?_⟩, fun z hz hz0 hm => ?_⟩, range_circle _ _⟩
  · rw [hi]
    ext j
    fin_cases j <;> simp [flatDisc, meridianCircle]
  · rw [hi, fderiv_flatDisc] at e
    have hd := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((show ContDiff ℝ ∞ meridianCircle from contDiff_euclidean.2 fun j => by
        fin_cases j <;> simp [meridianCircle] <;> fun_prop).differentiable (by simp) 0).hasDerivAt)
    have hl : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * π)
    rw [← e] at hd
    simp [Function.comp_def, meridianCircle] at hd
    have := hd.unique (hl.sin.const_mul (exp (-1)))
    simp [he.ne', pi_ne_zero] at this
  · rw [mem_closedBall_zero_iff] at hz
    have b := abs_le.1 ((Complex.abs_re_le_norm z).trans hz)
    obtain ⟨k, t, ht⟩ := mem_iUnion.1 hm
    rcases eq_or_ne k i with rfl | h
    · rw [hi] at ht
      have h2 := congrArg (fun p : E => p 2) ht
      have h1 := congrArg (fun p : E => p 1) ht
      have h0 := congrArg (fun p : E => p 0) ht
      simp [flatDisc, meridianCircle, he.ne'] at h0 h1 h2
      rcases sin_eq_zero_iff_cos_eq.1 h2 with h | h
      · exact hz0 (Complex.ext (by simpa [h] using h0.symm) (by simpa using h1))
      · rw [h] at h0
        linarith
    · have h1 := hk k h t
      rw [ht] at h1
      refine h1.not_ge ?_
      have hn : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
        have := Complex.sq_norm z
        rw [Complex.normSq_apply] at this
        nlinarith [norm_nonneg z]
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_le_left zero_le_one]
      simp [flatDisc, mul_pow, sq_abs]
      nlinarith [mul_le_mul exp_neg_one_lt.le exp_neg_one_lt.le he.le zero_le_one]

/-- A map of the disc that keeps its edge and moves its centre along the first axis. -/
private def push (b : ℝ) (z : ℂ) : ℂ := ⟨z.re + b * (1 - z.re ^ 2 - z.im ^ 2), z.im⟩

private lemma contDiff_push (b : ℝ) : ContDiff ℝ ∞ (push b) :=
  Complex.equivRealProdCLM.symm.contDiff.comp
    (f := fun z : ℂ => (z.re + b * (1 - z.re ^ 2 - z.im ^ 2), z.im))
    ((Complex.reCLM.contDiff.add (contDiff_const.mul
      ((contDiff_const.sub (Complex.reCLM.contDiff.pow 2)).sub
        (Complex.imCLM.contDiff.pow 2)))).prodMk Complex.imCLM.contDiff)

private lemma sq_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
  have := Complex.sq_norm z
  rw [Complex.normSq_apply] at this
  nlinarith [norm_nonneg z]

private lemma norm_push_le {b : ℝ} (hb : b ∈ Icc (0 : ℝ) (9 / 20)) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖push b z‖ ≤ 1 := by
  have h := sq_le_one hz
  have hs : 0 ≤ 1 - z.re ^ 2 - z.im ^ 2 := by linarith
  rw [Complex.norm_def, Real.sqrt_le_one, Complex.normSq_apply]
  have h2 : 0 ≤ 1 - 2 * b * z.re - b ^ 2 * (1 - z.re ^ 2 - z.im ^ 2) := by
    nlinarith [hb.1, hb.2, sq_nonneg (z.re - 1), sq_nonneg z.im,
      mul_le_mul hb.2 hb.2 hb.1 (by norm_num : (0 : ℝ) ≤ 9 / 20)]
  simp [push]
  nlinarith [mul_nonneg hs h2]

private lemma push_eq_self (b : ℝ) {z : ℂ} (hz : ‖z‖ = 1) : push b z = z := by
  have h : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [Complex.normSq_apply, hz] at this
    linarith
  refine Complex.ext ?_ rfl
  show z.re + b * (1 - z.re ^ 2 - z.im ^ 2) = z.re
  linear_combination (-b) * h

private lemma injOn_push {b : ℝ} (hb : b ∈ Icc (0 : ℝ) (9 / 20)) :
    InjOn (push b) (closedBall 0 1) := fun v hv w hw e => by
  rw [mem_closedBall_zero_iff] at hv hw
  have hi : v.im = w.im := (congrArg Complex.im e :)
  have hr : v.re + b * (1 - v.re ^ 2 - v.im ^ 2) = w.re + b * (1 - w.re ^ 2 - w.im ^ 2) :=
    (congrArg Complex.re e :)
  rw [hi] at hr
  have bv := abs_le.1 ((Complex.abs_re_le_norm v).trans hv)
  have bw := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  have h : (v.re - w.re) * (1 - b * (v.re + w.re)) = 0 := by linear_combination hr
  have hne : 1 - b * (v.re + w.re) ≠ 0 := by nlinarith [hb.1, hb.2]
  exact Complex.ext (sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right hne)) hi

private lemma injective_fderiv_push {b : ℝ} (hb : b ∈ Icc (0 : ℝ) (9 / 20)) {z : ℂ}
    (hz : ‖z‖ ≤ 1) : Injective (fderiv ℝ (push b) z) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h := (contDiff_push b).differentiable (by simp) z
  have hr := (Complex.reCLM.hasFDerivAt (x := push b z)).comp z h.hasFDerivAt
  have hi := (Complex.imCLM.hasFDerivAt (x := push b z)).comp z h.hasFDerivAt
  have hx := Complex.reCLM.hasFDerivAt (x := z)
  have hy := Complex.imCLM.hasFDerivAt (x := z)
  simp only [Function.comp_def, push, Complex.reCLM_apply, Complex.imCLM_apply] at hr hi hx hy
  have e0 := DFunLike.congr_fun (hr.unique
    (hx.add ((((hx.pow 2).const_sub 1).sub (hy.pow 2)).const_mul b))) v
  have e1 := DFunLike.congr_fun (hi.unique hy) v
  simp [hv] at e0 e1
  have bz := abs_le.1 ((Complex.abs_re_le_norm z).trans hz)
  rw [← e1] at e0
  have h0 : v.re * (1 - 2 * b * z.re) = 0 := by linear_combination -e0
  exact Complex.ext ((mul_eq_zero.1 h0).resolve_right (by nlinarith [hb.1, hb.2])) e1.symm

/-- Where the twisted crescent crosses the disc of the outer circle. -/
private lemma exists_crossing :
    ∃ u₀ τ, twistedCrescent u₀ = circle (exp 1 - 3 / 4) (-3) τ ∧
      deriv twistedCrescent u₀ 2 ≠ 0 ∧
      ∀ u, twistedCrescent u 2 = -3 →
        twistedCrescent u 0 ^ 2 + twistedCrescent u 1 ^ 2 ≤ exp 1 ^ 2 →
        twistedCrescent u = twistedCrescent u₀ := by
  have hp := pi_pos
  obtain ⟨c, hc, hcv⟩ := intermediate_value_Icc zero_le_one
    smoothTransition.continuous.continuousOn
    (show (1 / 4 : ℝ) ∈ Icc (smoothTransition 0) (smoothTransition 1) by
      rw [smoothTransition.zero, smoothTransition.one]; norm_num)
  have hc0 : 0 < c := by
    rcases hc.1.eq_or_lt with h | h
    · rw [← h, smoothTransition.zero] at hcv; norm_num at hcv
    · exact h
  have hc1 : c < 1 := by
    rcases hc.2.eq_or_lt with h | h
    · rw [h, smoothTransition.one] at hcv; norm_num at hcv
    · exact h
  set s := (1 / 2 - c) / 2 with hsdef
  have hs : |s| ≤ 1 / 4 := abs_le.2 ⟨by simp only [s]; linarith, by simp only [s]; linarith⟩
  obtain ⟨hs1, hs2⟩ := abs_le.1 hs
  set β := arcsin s
  have hβ1 := arcsin_le_pi_div_two s
  have hβ2 := neg_pi_div_two_le_arcsin s
  set r := -(4 * β / (3 * π))
  have hr1 : -(2 / 3) ≤ r := by
    simp only [r]; rw [neg_le_neg_iff, div_le_iff₀ (by positivity)]; linarith
  have hr2 : r ≤ 2 / 3 := by
    simp only [r]; rw [neg_le, le_div_iff₀ (by positivity)]; linarith
  set u₀ := arcsin r / (2 * π)
  have hu : 2 * π * u₀ = arcsin r := by simp only [u₀]; field_simp
  have hsu : sin (2 * π * u₀) = r := by rw [hu]; exact sin_arcsin (by linarith) (by linarith)
  have hcu : 1 / 2 < cos (2 * π * u₀) := by
    rw [hu, cos_arcsin]
    exact lt_sqrt_of_sq_lt (by nlinarith)
  set τ := crescentTurn u₀
  have hτ : 2 * π * τ = π - β := by
    rw [two_pi_mul_crescentTurn, crescentAngle, hsu]
    simp only [r]
    field_simp
    ring
  have hsτ : sin (2 * π * τ) = s := by
    rw [hτ, sin_pi_sub]; exact sin_arcsin (by linarith) (by linarith)
  have hcτ : cos (2 * π * τ) < -(1 / 2) := by
    rw [hτ, cos_pi_sub, neg_lt_neg_iff, cos_arcsin]
    exact lt_sqrt_of_sq_lt (by nlinarith)
  have hturn : turn τ = π / 2 := by
    rw [turn, hsτ, show 1 / 2 - 2 * s = c by simp only [s]; ring, hcv]
    ring
  have ho : outerPart u₀ = 1 := smoothTransition.one_of_one_le (by linarith)
  have hflank : flank τ = 1 := flank_eq_one hcτ.le
  have hrad : slidRadius u₀ = exp 1 - 3 / 4 := by
    rw [slidRadius, crescentRadius_eq, ho, radialTurn, hflank, hturn, sin_pi_div_two]
    norm_num
    ring
  have hht : slidHeight u₀ = -3 := by
    rw [slidHeight, ho, upTurn, hflank, hturn, cos_pi_div_two]
    norm_num
  refine ⟨u₀, τ, by rw [twistedCrescent, hrad, hht], ?_, fun u h2 hle => ?_⟩
  · -- the height changes
    intro h0
    have hl : ∀ x : ℝ, HasDerivAt (fun y : ℝ => 2 * π * y) (2 * π) x := fun x => by
      simpa using (hasDerivAt_id x).const_mul (2 * π)
    have hT : HasDerivAt turn
        (2 * π * (deriv smoothTransition c * -(2 * (cos (2 * π * τ) * (2 * π))))) τ := by
      have h1 : HasDerivAt smoothTransition (deriv smoothTransition c)
          ((fun x => 1 / 2 - 2 * sin (2 * π * x)) τ) := by
        rw [show (fun x => 1 / 2 - 2 * sin (2 * π * x)) τ = c by simp [hsτ, s]; ring]
        exact ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero c).hasDerivAt
      exact (h1.comp τ (((hl τ).sin.const_mul 2).const_sub (1 / 2))).const_mul (2 * π)
    have hcomp := (hT.comp u₀
      ((contDiff_crescentTurn.differentiable (by simp) u₀).hasDerivAt)).cos.sub_const 1
        |>.const_mul (3 : ℝ)
    have hev : (fun x => twistedCrescent x 2) =ᶠ[𝓝 u₀]
        fun x => 3 * (cos (turn (crescentTurn x)) - 1) := by
      have k1 : ContinuousAt (fun x => cos (2 * π * x)) u₀ := by fun_prop
      have k2 : ContinuousAt (fun x => cos (2 * π * crescentTurn x)) u₀ :=
        (continuous_cos.comp (continuous_const.mul contDiff_crescentTurn.continuous)).continuousAt
      filter_upwards [k1.eventually_lt continuousAt_const (show (fun x => cos (2 * π * x)) u₀ < 2 by
          linarith [cos_le_one (2 * π * u₀)]),
        continuousAt_const.eventually_lt k1 (show (1 / 2 : ℝ) < cos (2 * π * u₀) from hcu),
        k2.eventually_lt continuousAt_const hcτ] with x _ hx hx'
      have : outerPart x = 1 := smoothTransition.one_of_one_le (by linarith)
      simp [twistedCrescent, circle, slidHeight, this, upTurn, flank_eq_one hx'.le]
    have hd := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt u₀
      (contDiff_twistedCrescent.differentiable (by simp) u₀).hasDerivAt
    have := (hd.congr_of_eventuallyEq hev.symm).unique hcomp
    simp [h0, Function.comp_apply, show turn (crescentTurn u₀) = π / 2 from hturn,
      deriv_crescentTurn,
      (deriv_smoothTransition_pos hc0 hc1).ne', pi_ne_zero] at this
    rcases this with h | h <;> linarith
  · -- it is crossed once
    simp only [twistedCrescent, circle] at h2 hle
    simp at h2 hle
    rw [show exp 2 = exp 1 ^ 2 by rw [sq, ← exp_add]; norm_num] at hle
    have hle' : slidRadius u ^ 2 ≤ exp 1 ^ 2 := by
      linear_combination hle - slidRadius u ^ 2 * sin_sq_add_cos_sq (2 * π * crescentTurn u)
    rw [sq_le_sq₀ (slidRadius_pos u).le (exp_pos 1).le] at hle'
    obtain ⟨hup, ho'⟩ : upTurn (crescentTurn u) ≠ 1 ∧ outerPart u = 1 := by
      rcases twistedCrescent_cases u with h | h | h
      · exfalso; rw [slidHeight, h] at h2; norm_num at h2
      · exfalso; rw [slidHeight, h] at h2; norm_num at h2
      · exact ⟨fun e => by rw [slidHeight, e] at h2; norm_num at h2, h⟩
    have hcn : cos (2 * π * crescentTurn u) ≤ -(9 / 10) :=
      not_lt.1 fun e => hup (upTurn_eq_one e)
    have hfl : flank (crescentTurn u) = 1 := flank_eq_one (by linarith)
    rw [slidHeight, ho', upTurn, hfl] at h2
    rw [slidRadius, crescentRadius_eq, ho', radialTurn, hfl] at hle'
    have hct : cos (turn (crescentTurn u)) = 0 := by linarith
    have hst : sin (turn (crescentTurn u)) = 1 := by
      have := sin_sq_add_cos_sq (turn (crescentTurn u))
      rw [hct] at this
      norm_num at hle'
      nlinarith
    set x := 1 / 2 - 2 * sin (2 * π * crescentTurn u) with hx
    obtain ⟨k, hk⟩ := exists_int_of_cos_sin (s := 1 / 4) (t := smoothTransition x)
      (by rw [show 2 * π * (1 / 4) = π / 2 by ring, cos_pi_div_two]; exact hct.symm)
      (by rw [show 2 * π * (1 / 4) = π / 2 by ring, sin_pi_div_two]; exact hst.symm)
    obtain rfl : k = 0 := by
      have h1 := smoothTransition.nonneg x
      have h2 := smoothTransition.le_one x
      have hk1 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith
      have hk2 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
      rw [Int.cast_lt] at hk1 hk2
      omega
    simp at hk
    have hx0 : x ∈ Icc (0 : ℝ) 1 := by
      refine ⟨(not_le.1 fun e => ?_).le, (not_le.1 fun e => ?_).le⟩
      · rw [smoothTransition.zero_of_nonpos e] at hk; norm_num at hk
      · rw [smoothTransition.one_of_one_le e] at hk; norm_num at hk
    have hxc : x = c := smoothTransition_strictMonoOn.injOn hx0 hc (by rw [hk, hcv]; norm_num)
    have hsin : sin (2 * π * crescentTurn u) = sin (2 * π * τ) := by
      rw [hsτ]; simp only [s]; linarith
    have hcos : cos (2 * π * crescentTurn u) = cos (2 * π * τ) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show cos (2 * π * crescentTurn u) ^ 2 =
          cos (2 * π * τ) ^ 2 by rw [cos_sq', cos_sq', hsin]) with h | h
      · exact h
      · linarith
    have hr' : slidRadius u = exp 1 - 3 / 4 := by
      rw [slidRadius, crescentRadius_eq, ho', radialTurn, hfl, hst]
      norm_num
      ring
    have hh' : slidHeight u = -3 := by
      rw [slidHeight, ho', upTurn, hfl, hct]; norm_num
    simp only [twistedCrescent, hr', hh', hrad, hht]
    ext j
    fin_cases j <;> simp [circle, hsin, hcos, τ]

/-- The outer circle is a meridian of the twisted crescent, among components far away. -/
theorem isMeridian_outer {M : Link} {i : Fin M.numComponents} (hi : M.curve i = twistedCrescent)
    (hk : ∀ k, k ≠ i → ∀ t, 6 < ‖M.curve k t‖) : M.IsMeridian i (circle (exp 1) (-3)) := by
  obtain ⟨u₀, τ, hu₀, hcross, honce⟩ := exists_crossing
  have he := exp_one_gt
  have he' : exp 1 < 3 := exp_one_lt_d9.trans (by norm_num)
  obtain ⟨b, hb, hbv⟩ := intermediate_value_Icc (f := fun b : ℝ => 2 * b - b ^ 3)
    (a := 0) (b := 9 / 20) (by norm_num) (by fun_prop)
    (show (exp 1 - 3 / 4) / exp 1 ∈ Icc _ _ by
      refine ⟨?_, ?_⟩
      · norm_num; positivity [show 0 ≤ exp 1 - 3 / 4 by linarith]
      · rw [div_le_iff₀ (exp_pos 1)]; norm_num; linarith)
  set w₀ : ℂ := ⟨cos (2 * π * τ), sin (2 * π * τ)⟩
  have hw₀ : ‖w₀‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_eq_one]
    linear_combination sin_sq_add_cos_sq (2 * π * τ)
  have hw₀0 : w₀ ≠ 0 := fun e => by simp [e] at hw₀
  set f : ℂ → ℂ := fun z => w₀ * push b (push b z) with hf
  have hfs : ContDiff ℝ ∞ f := contDiff_const.mul ((contDiff_push b).comp (contDiff_push b))
  have hfn : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖f z‖ ≤ 1 := fun z hz => by
    rw [hf, norm_mul, hw₀, one_mul]
    exact norm_push_le hb (norm_push_le hb hz)
  have hfsphere : f '' sphere 0 1 = sphere 0 1 := by
    rw [show f '' sphere 0 1 = (w₀ * ·) '' sphere 0 1 from image_congr fun z hz => by
      rw [mem_sphere_zero_iff_norm] at hz
      simp only [hf, push_eq_self b hz]]
    ext w
    simp only [mem_image, mem_sphere_zero_iff_norm]
    refine ⟨?_, fun hw => ⟨w₀⁻¹ * w, by simp [hw₀, hw], by rw [mul_inv_cancel_left₀ hw₀0]⟩⟩
    rintro ⟨z, hz, rfl⟩
    simp [hw₀, hz]
  have hf0 : f 0 = w₀ * ((2 * b - b ^ 3 : ℝ) : ℂ) := by
    simp only [hf]
    congr 1
    refine Complex.ext ?_ ?_ <;> simp [push, pow_succ]
    ring
  set η : ℂ → E := fun z => flatDisc (exp 1) (-3) (f z)
  have hη : ContDiff ℝ ∞ η := (contDiff_flatDisc _ _).comp hfs
  have hinj : InjOn η (closedBall 0 1) := by
    refine ((injective_flatDisc (exp_ne_zero 1) _).comp (mul_right_injective₀ hw₀0)).comp_injOn
      (fun v hv w hw e => injOn_push hb hv hw (injOn_push hb ?_ ?_ e))
    · rw [mem_closedBall_zero_iff] at hv ⊢; exact norm_push_le hb hv
    · rw [mem_closedBall_zero_iff] at hw ⊢; exact norm_push_le hb hw
  have hη0 : η 0 = twistedCrescent u₀ := by
    show flatDisc _ _ (f 0) = _
    simp only at hbv
    rw [hu₀, hf0, hbv]
    ext j
    fin_cases j <;>
      simp [flatDisc, circle, w₀, -Complex.ofReal_div, -Complex.ofReal_sub, -Complex.ofReal_exp] <;>
      field_simp
  refine ⟨η, ⟨hη, fun z hz => ?_, hinj, ⟨u₀, ?_, fun z e => ?_⟩, fun z hz hz0 hm => ?_⟩, ?_⟩
  · rw [mem_closedBall_zero_iff] at hz
    have hp := (contDiff_push b).differentiable (by simp)
    have d1 := ((hp (push b z)).hasFDerivAt.comp z (hp z).hasFDerivAt).const_mul w₀
    have d2 := (((contDiff_flatDisc (exp 1) (-3)).differentiable (by simp) _).hasFDerivAt).comp z d1
    rw [show η = flatDisc (exp 1) (-3) ∘ fun y => w₀ * (push b ∘ push b) y from rfl, d2.fderiv]
    exact (injective_fderiv_flatDisc (exp_ne_zero 1) _ _).comp ((mul_right_injective₀ hw₀0).comp
      ((injective_fderiv_push hb (norm_push_le hb hz)).comp (injective_fderiv_push hb hz)))
  · rw [hi, hη0]
  · refine hcross ?_
    rw [hi] at e
    have h1 := (hasFDerivAt_apply hη 0 2).unique
      ((hasFDerivAt_const (-3 : ℝ) (0 : ℂ)).congr_of_eventuallyEq
        (.of_forall fun x => by simp [η, flatDisc]))
    rw [← e]
    simpa using DFunLike.congr_fun h1 z
  · rw [mem_closedBall_zero_iff] at hz
    have hn := sq_le_one (hfn z hz)
    obtain ⟨k, t, ht⟩ := mem_iUnion.1 hm
    rcases eq_or_ne k i with rfl | h
    · rw [hi] at ht
      have h1 := honce t (by rw [ht]; simp [η, flatDisc]) (by
        rw [ht]
        simp [η, flatDisc]
        rw [show exp 2 = exp 1 ^ 2 by rw [sq, ← exp_add]; norm_num]
        nlinarith [mul_le_mul_of_nonneg_left hn (sq_nonneg (exp 1))])
      rw [ht, ← hη0] at h1
      exact hz0 (hinj (mem_closedBall_zero_iff.2 hz) (mem_closedBall_self zero_le_one) h1)
    · have h1 := hk k h t
      rw [ht] at h1
      exact h1.not_ge (norm_flatDisc_le (by rw [abs_of_pos (exp_pos 1)]; linarith) (by norm_num)
        (hfn z hz))
  · rw [range_circle, show η = flatDisc (exp 1) (-3) ∘ f from rfl, image_comp, hfsphere]

end Canon.SurgeryExamples
