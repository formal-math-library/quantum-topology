/-
The arc of the middle level over the outer oval, by the angle about the origin.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Model.Sheet
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Model.Windings
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.StageRound

/-!
# The outer oval on the sheets

The point of angle `χ` on the outer oval determines the abscissa `x` with `4 π x` the argument of
`1 - s²`, once it is fixed at one angle. The sheets over this abscissa with the fibre coordinate
in the half about `0` are carried to that point by any push along the rays of `1 - s²` that
reaches the oval.

## Main results

* `Manifold3.SeifertIsotopy.IsSaddleProfile.exists_ovalArc`
-/

open Set Function Filter Topology
open scoped Real ComplexConjugate
open Jordan (dir)

noncomputable section

namespace Manifold3.SeifertIsotopy.IsSaddleProfile

open SeifertBlocks Blowup

/-- A square root of `1 - r exp (4 π x i)`, turned by the angle of the sheet, squares to
`r - exp (-4 π x i)`. -/
theorem turned_root_sq (x r : ℝ) {s : ℂ}
    (hs : 1 - s ^ 2 = (r : ℂ) * Complex.exp ((4 * π * x : ℝ) * Complex.I)) :
    (s * conj (⟨-Real.sin (2 * π * x), Real.cos (2 * π * x)⟩ : ℂ)) ^ 2 =
      (r : ℂ) - Complex.exp (-((4 * π * x : ℝ) : ℂ) * Complex.I) := by
  set E := Complex.exp ((4 * π * x : ℝ) * Complex.I) with hE
  set E' := Complex.exp (-((4 * π * x : ℝ) : ℂ) * Complex.I) with hE'
  have he : conj (⟨-Real.sin (2 * π * x), Real.cos (2 * π * x)⟩ : ℂ) ^ 2 = -E' := by
    obtain ⟨hs4, hc4, -⟩ := four_pi x
    have h1 := Real.sin_sq_add_cos_sq (2 * π * x)
    rw [hE', ← Complex.ofReal_neg]
    apply Complex.ext
    · simp only [sq, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.neg_re,
        Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      linear_combination h1 + hc4
    · simp only [sq, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.neg_im,
        Complex.exp_ofReal_mul_I_im, Real.sin_neg]
      linear_combination -hs4
  have hEE : E * E' = 1 := by rw [hE, hE', ← Complex.exp_add]; simp
  rw [mul_pow, he, show s ^ 2 = 1 - (1 - s ^ 2) by ring, hs]
  linear_combination (r : ℂ) * hEE

variable {g : ℂ → ℝ} (hg : IsSaddleProfile g)

/-- Over the half of the fibre about `0` the turned sheet has positive real part. -/
theorem fullSheet_turn_re_pos (x : ℝ) {ψ : ℝ} (hψ : 0 < Real.cos (2 * π * ψ)) :
    0 < (hg.fullSheet (x, ψ) *
      conj (⟨-Real.sin (2 * π * x), Real.cos (2 * π * x)⟩ : ℂ)).re := by
  have hre : (hg.fullSheet (x, ψ) *
      conj (⟨-Real.sin (2 * π * x), Real.cos (2 * π * x)⟩ : ℂ)).re =
        hg.rootRe (x, ψ) * |Real.sin (2 * π * x)| + hg.rootIm (x, ψ) * |Real.cos (2 * π * x)| := by
    have habs : ∀ t : ℝ, Real.sign t * t = |t| := fun t => by
      rcases lt_trichotomy t 0 with h | h | h <;>
        simp [h, Real.sign_of_neg, Real.sign_of_pos, abs_of_neg, abs_of_pos]
    rw [← habs, ← habs]
    simp only [fullSheet, sheet, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [hre]
  have hP : 0 ≤ hg.rootRe (x, ψ) := Real.sqrt_nonneg _
  have hQ : 0 ≤ hg.rootIm (x, ψ) := Real.sqrt_nonneg _
  rcases eq_or_ne (Real.sin (2 * π * x)) 0 with h0 | h0
  · obtain ⟨l, hre', -, -, -, hl⟩ := hg.radicand_re_im (x, ψ)
    obtain ⟨-, -, hc⟩ := four_pi x
    have hneg : (hg.radicand (x, ψ)).re < 0 := by
      rw [hre', hc, h0]
      linarith [Real.one_lt_exp_iff.2 (hl hψ h0)]
    have hQ' : 0 < hg.rootIm (x, ψ) := by
      have := norm_nonneg (hg.radicand (x, ψ))
      exact Real.sqrt_pos.2 (by linarith)
    have hC : |Real.cos (2 * π * x)| = 1 := by
      rw [← abs_one, ← sq_eq_sq_iff_abs_eq_abs]
      nlinarith [Real.sin_sq_add_cos_sq (2 * π * x)]
    rw [h0, hC, abs_zero, mul_zero, zero_add, mul_one]
    exact hQ'
  · have hP' : 0 < hg.rootRe (x, ψ) := hP.lt_of_ne fun h => h0 <| by
      refine (hg.re_fullSheet_eq_zero_iff (q := (x, ψ))).1 ?_
      simp [fullSheet, sheet, ← h]
    have : 0 < |Real.sin (2 * π * x)| := abs_pos.2 h0
    positivity

/-- **The outer oval on the sheets.** A function `X` of the angle with `X 0 = -1/4` and
`X π = 1/4` such that any push along the rays of `1 - s²` that carries the sheet over
`(X χ, ψ)` to the outer oval carries it to the point of angle `χ`. -/
theorem exists_ovalArc :
    ∃ X : ℝ → ℝ, Continuous X ∧ (∀ χ, ∀ k : ℤ, X (χ + k * (2 * π)) = X χ + k) ∧ X 0 = -(1 / 4) ∧
      X π = 1 / 4 ∧ ∀ χ ψ s', 0 < Real.cos (2 * π * ψ) →
        (∃ μ : ℝ, 0 < μ ∧ 1 - s' ^ 2 = (μ : ℂ) * (1 - hg.fullSheet (X χ, ψ) ^ 2)) →
        0 < (s' * conj (hg.fullSheet (X χ, ψ))).re →
        Real.log ‖1 - s' ^ 2‖ = 5 / 2 →
        ∃ r : ℝ, 0 < r ∧ Sweep.saddlePoint s' = (r : ℂ) * Complex.exp ((χ : ℂ) * Complex.I) := by
  obtain ⟨l, hlc, hl, hlev⟩ := exists_ovalRadius
  let zc : ℝ → ℂ := fun χ => (l (Circle.exp χ) : ℂ) * Complex.exp ((χ : ℂ) * Complex.I)
  have hn : ∀ χ, ‖zc χ‖ = l (Circle.exp χ) := fun χ =>
    norm_mul_exp (by linarith [(hl (Circle.exp χ)).1]) χ
  have hz0 : ∀ χ, zc χ ≠ 0 := fun χ h => by
    have := hn χ
    rw [h, norm_zero] at this
    linarith [(hl (Circle.exp χ)).1]
  have hzd : ∀ χ, zc χ ∈ domain := fun χ => by
    refine ⟨mem_ball_zero_iff.2 (by rw [hn]; linarith [(hl (Circle.exp χ)).2]),
      fun h => h.elim (hz0 χ) fun h => ?_⟩
    have := hn χ
    rw [mem_singleton_iff] at h
    rw [h, Complex.norm_real, Real.norm_of_nonneg (by norm_num)] at this
    linarith [(hl (Circle.exp χ)).1]
  have hzc : Continuous zc := by fun_prop
  let q : ℝ → ℂ := fun χ => 1 - Sweep.hole / zc χ
  have hq : ∀ χ, 0 < (q χ).re := fun χ => by
    have h1 : ‖Sweep.hole / zc χ‖ < 1 := by
      rw [norm_div, hn, Sweep.norm_hole, div_lt_one (by linarith [(hl (Circle.exp χ)).1])]
      linarith [(hl (Circle.exp χ)).1]
    have := (Complex.re_le_norm (Sweep.hole / zc χ)).trans_lt h1
    simp only [q, Complex.sub_re, Complex.one_re]
    linarith
  have hqc : Continuous q := continuous_const.sub (continuous_const.div hzc hz0)
  let X : ℝ → ℝ := fun χ => χ / (2 * π) - 1 / 4 + Complex.arg (q χ) / (4 * π)
  have hXc : Continuous X := ((continuous_id.div_const _).sub continuous_const).add
    ((continuous_iff_continuousAt.2 fun χ =>
      (Complex.continuousAt_arg (Or.inl (hq χ))).comp hqc.continuousAt).div_const _)
  have hzper : ∀ χ, ∀ k : ℤ, zc (χ + k * (2 * π)) = zc χ := fun χ k => by
    simp only [zc, ← Circle.coe_exp, Circle.periodic_exp.int_mul k χ]
  have hreal : ∀ χ, Real.sin χ = 0 → Complex.arg (q χ) = 0 := fun χ hs => by
    refine Complex.arg_eq_zero_iff.2 ⟨(hq χ).le, ?_⟩
    have : (zc χ).im = 0 := by simp [zc, Complex.exp_ofReal_mul_I_im, hs]
    simp [q, Sweep.hole, Complex.div_im, this]
  have hX0 : X 0 = -(1 / 4) := by simp [X, hreal 0 Real.sin_zero]
  -- the point over the outer oval
  let sc : ℝ → ℂ := fun χ => (zc χ - Sweep.saddle) / ((3 / 8 : ℝ) : ℂ)
  have hsc : ∀ χ, Sweep.saddlePoint (sc χ) = zc χ := fun χ => by
    rw [Sweep.saddlePoint, mul_div_cancel₀ _ (by norm_num), add_sub_cancel]
  have hlog : ∀ χ, Real.log ‖1 - sc χ ^ 2‖ = 5 / 2 := fun χ => by
    rw [← ovalLog_saddlePoint, hsc]
    refine (hlev _ (hzd χ)).2.2 ⟨by rw [hn]; exact (hl _).1, ?_⟩
    rw [hn]
    congr 1
    simp only [zc, ← Circle.coe_exp]
    exact Jordan.dir_ofReal_mul (by linarith [(hl (Circle.exp χ)).1]) _
  have hroot : ∀ χ, 1 - sc χ ^ 2 = (Real.exp (5 / 2) : ℂ) *
      Complex.exp ((4 * π * X χ : ℝ) * Complex.I) := fun χ => by
    have hne : ‖1 - sc χ ^ 2‖ ≠ 0 := fun h => by
      have := hlog χ
      rw [h, Real.log_zero] at this
      norm_num at this
    have hnorm : ‖1 - sc χ ^ 2‖ = Real.exp (5 / 2) := by
      rw [← hlog χ, Real.exp_log ((norm_nonneg _).lt_of_ne hne.symm)]
    have h64 : 1 - sc χ ^ 2 = ((64 / 9 * l (Circle.exp χ) ^ 2 * ‖q χ‖ : ℝ) : ℂ) *
        Complex.exp ((4 * π * X χ : ℝ) * Complex.I) := by
      have hm := saddlePoint_mul (sc χ)
      rw [hsc] at hm
      have hprod : zc χ * (Sweep.hole - zc χ) = -(zc χ ^ 2 * q χ) := by
        simp only [q]
        field_simp [hz0 χ]
        ring
      have h1 : 1 - sc χ ^ 2 = (64 / 9 : ℂ) * -(zc χ ^ 2 * q χ) := by
        rw [← hprod, hm]
        push_cast
        ring
      have hqe := Complex.norm_mul_exp_arg_mul_I (q χ)
      have hang : Complex.exp ((4 * π * X χ : ℝ) * Complex.I) = -(Complex.exp ((χ : ℂ) *
          Complex.I) ^ 2 * Complex.exp ((Complex.arg (q χ) : ℂ) * Complex.I)) := by
        rw [show 4 * π * X χ = 2 * χ + -π + Complex.arg (q χ) by
          simp only [X]; field_simp; ring]
        push_cast
        rw [add_mul, add_mul, Complex.exp_add, Complex.exp_add, neg_mul, Complex.exp_neg,
          Complex.exp_pi_mul_I, ← Complex.exp_nat_mul]
        push_cast
        ring_nf
      rw [h1, hang]
      conv_lhs => rw [← hqe]
      simp only [zc]
      push_cast
      ring
    have hn' := congrArg norm h64
    rw [norm_mul_exp (by positivity), hnorm] at hn'
    rw [h64, hn']
  have hsign : ∀ χ, 0 < (sc χ *
      conj (⟨-Real.sin (2 * π * X χ), Real.cos (2 * π * X χ)⟩ : ℂ)).re := by
    set f : ℝ → ℝ := fun χ => (sc χ *
      conj (⟨-Real.sin (2 * π * X χ), Real.cos (2 * π * X χ)⟩ : ℂ)).re with hf
    have hne : ∀ χ, f χ ≠ 0 := fun χ h0 => by
      have h := congrArg Complex.re (turned_root_sq (X χ) _ (hroot χ))
      rw [hf] at h0
      simp only [sq, Complex.mul_re, Complex.sub_re, Complex.ofReal_re, ← Complex.ofReal_neg,
        Complex.exp_ofReal_mul_I_re] at h h0 ⊢
      rw [h0, zero_mul, zero_sub] at h
      nlinarith [exp_five_halves_bounds.1, Real.cos_le_one (-(4 * π * X χ))]
    have hfc : Continuous f := by
      refine Complex.continuous_re.comp (((hzc.sub continuous_const).div_const _).mul
        (Complex.continuous_conj.comp ?_))
      exact Complex.equivRealProdCLM.symm.continuous.comp
        (f := fun χ => (-Real.sin (2 * π * X χ), Real.cos (2 * π * X χ))) (by fun_prop)
    have h0 : 0 < f 0 := by
      have hl0 := (hl (Circle.exp 0)).1
      have : f 0 = (l (Circle.exp 0) - 3 / 8) / (3 / 8) := by
        simp only [f, sc, zc, hX0, Sweep.saddle]
        rw [show 2 * π * (-(1 / 4)) = -(π / 2) by ring, Real.sin_neg, Real.sin_pi_div_two,
          Real.cos_neg, Real.cos_pi_div_two]
        simp [Complex.div_re]
        ring
      rw [this]
      have : 0 < l (Circle.exp 0) - 3 / 8 := by linarith
      positivity
    intro χ
    by_contra hle
    obtain ⟨c, hc⟩ := intermediate_value_univ χ 0 hfc ⟨not_lt.1 hle, h0.le⟩
    exact hne c hc
  refine ⟨X, hXc, fun χ k => ?_, hX0, ?_, fun χ ψ s' hψ ⟨μ, hμ, hv⟩ hre hls => ?_⟩
  · simp only [X, q, hzper]
    field_simp
    ring
  · simp only [X, hreal π Real.sin_pi, zero_div, add_zero]
    field_simp
    ring
  set e : ℂ := ⟨-Real.sin (2 * π * X χ), Real.cos (2 * π * X χ)⟩ with he
  set s := hg.fullSheet (X χ, ψ) with hs
  have hq' : (X χ, ψ) ∉ slits := fun h => h.2.not_gt hψ
  obtain ⟨σ, hσ, hsg⟩ := exists_sign (X χ, ψ)
  have hsq : s ^ 2 = hg.radicand (X χ, ψ) := by
    rw [hs, ← hg.sheet_eq_fullSheet hσ hsg hq']
    exact hg.sheet_sq hσ hsg
  obtain ⟨r, hr, hval⟩ : ∃ r : ℝ, 0 < r ∧
      1 - s ^ 2 = (r : ℂ) * Complex.exp ((4 * π * X χ : ℝ) * Complex.I) := by
    obtain ⟨L, hre', him', -⟩ := hg.radicand_re_im (X χ, ψ)
    refine ⟨Real.exp L, Real.exp_pos L, ?_⟩
    rw [hsq]
    apply Complex.ext
    · rw [Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
        hre']
      ring
    · rw [Complex.sub_im, Complex.one_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im,
        him']
      ring
  have hv' : 1 - s' ^ 2 = (Real.exp (5 / 2) : ℂ) *
      Complex.exp ((4 * π * X χ : ℝ) * Complex.I) := by
    have hne := mul_pos hμ hr
    have h1 : 1 - s' ^ 2 = ((μ * r : ℝ) : ℂ) * Complex.exp ((4 * π * X χ : ℝ) * Complex.I) := by
      rw [hv, hval]
      push_cast
      ring
    have h2 : μ * r = Real.exp (5 / 2) := by
      rw [← hls, h1, norm_mul_exp hne.le, Real.exp_log hne]
    rw [h1, h2]
  refine ⟨l (Circle.exp χ), by linarith [(hl (Circle.exp χ)).1], ?_⟩
  show _ = zc χ
  rw [← hsc χ]
  congr 1
  -- the same square and the same half
  have hsq' : (s' * conj e) ^ 2 = (sc χ * conj e) ^ 2 := by
    rw [turned_root_sq _ _ hv', turned_root_sq _ _ (hroot χ)]
  have he0 : conj e ≠ 0 := fun h => by
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp [e] at h1 h2
    nlinarith [Real.sin_sq_add_cos_sq (2 * π * X χ)]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq' with h | h
  · exact mul_right_cancel₀ he0 h
  exfalso
  set a := s * conj e with ha
  set a' := s' * conj e with ha'
  have hra : 0 < a.re := hg.fullSheet_turn_re_pos (X χ) hψ
  have hra' : a'.re < 0 := by
    rw [h, Complex.neg_re]
    linarith [hsign χ]
  have hprod : (s' * conj s).re = a'.re * a.re + a'.im * a.im := by
    have hn1 : conj e * e = 1 := by
      apply Complex.ext <;> simp [e]
      · nlinarith [Real.sin_sq_add_cos_sq (2 * π * X χ)]
      · ring
    have : a' * conj a = s' * conj s := by
      rw [ha, ha', map_mul, Complex.conj_conj]
      linear_combination (s' * conj s) * hn1
    rw [← this, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have h1 := congrArg Complex.im (turned_root_sq _ _ hval)
  have h2 := congrArg Complex.im (turned_root_sq _ _ hv')
  rw [← he, ← ha] at h1
  rw [← he, ← ha'] at h2
  simp only [sq, Complex.mul_im, Complex.sub_im, Complex.ofReal_im] at h1 h2
  rw [hprod] at hre
  have h3 : a'.re * a'.im = a.re * a.im := by linarith
  have h4 : (a'.im * a.im) * (a'.re * a.re) = (a.re * a.im) ^ 2 := by
    linear_combination (a.re * a.im) * h3
  nlinarith [mul_neg_of_pos_of_neg hra hra', sq_nonneg (a.re * a.im)]

end Manifold3.SeifertIsotopy.IsSaddleProfile

end
