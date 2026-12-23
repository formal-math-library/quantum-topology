/-
A family of discs on the flat brane whose boundary becomes tangent to the field.
-/
import Canon.Lemmas.SkeinCount.DiscModel
import Canon.Lemmas.SkeinCount.FlatBrane
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Discs with a tangency to the field

Let `v` and `u` be the second and first coordinate of the disc of the flat brane.  The disc with
parameter `s` is `(v² + P(u), v³ + s v q(v) + i h² f - v Q(u), v)`, where `P` and `Q` vanish for
real part of `u` near `1` and are, to first order at the real axis, holomorphic extensions of
cut-offs `f` and `g`, the height `h` vanishes on the circle, and `q` is one at the origin.  Near
the point `1` it is the model of a tangency, corrected by `q` for the chart of `TangencyChart`.
-/

noncomputable section

open Set Filter Topology Module
open Canon.Models.CayleyDisc
open scoped Manifold ContDiff

namespace SkeinsOnBranes.Tangency

/-- The scale of the chart. -/
def scaleN : ℝ := 1048576

/-- The cut-off, zero from `7/8` on and positive below. -/
def cut (x : ℝ) : ℝ :=
  128 * expNegInvGlue (7 / 8 - x)

/-- The cut-off near the far point, zero from `0` on and positive below. -/
def farCut (x : ℝ) : ℝ :=
  expNegInvGlue (-x)

/-- The complex number with the given parts. -/
def mk (x y : ℝ) : ℂ :=
  (x : ℂ) + (y : ℂ) * Complex.I

@[simp] theorem mk_re (x y : ℝ) : (mk x y).re = x := by simp [mk]

@[simp] theorem mk_im (x y : ℝ) : (mk x y).im = y := by simp [mk]

/-- The extension of a real function which is holomorphic to first order at the real axis. -/
def extend (g : ℝ → ℝ) (z : ℂ) : ℂ :=
  mk (g z.re) (deriv g z.re * z.im)

/-- The second coordinate of the disc of the flat brane. -/
def sine (w : ℂ) : ℂ :=
  Disc.discFormula w 1

/-- The first coordinate of the disc of the flat brane. -/
def cosine (w : ℂ) : ℂ :=
  Disc.discFormula w 0

/-- The height, zero on the circle. -/
def height (w : ℂ) : ℝ :=
  (1 - (w.re ^ 2 + w.im ^ 2)) / 2

/-- The factor which the chart turns to one. -/
def factor (v : ℂ) : ℂ :=
  mk (1 - scaleN * ((v.re ^ 2 + v.im ^ 2) ^ 2 + v.im ^ 4)) (-(4 * scaleN * v.re ^ 3 * v.im))

/-- The map of the disc with parameter `s`. -/
def formula (s : ℝ) (w : ℂ) : Fin 3 → ℂ :=
  ![sine w ^ 2 + extend cut (cosine w),
    sine w ^ 3 + (s : ℂ) * (sine w * factor (sine w)) +
      Complex.I * ((height w ^ 2 * cut (cosine w).re : ℝ) : ℂ) -
      sine w * extend farCut (cosine w),
    sine w]

/-! ### The cut-offs -/

theorem contDiff_cut : ContDiff ℝ ∞ cut :=
  contDiff_const.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

theorem contDiff_farCut : ContDiff ℝ ∞ farCut :=
  expNegInvGlue.contDiff.comp contDiff_id.neg

theorem cut_eq_zero {x : ℝ} (h : 7 / 8 ≤ x) : cut x = 0 := by
  simp [cut, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 h)]

theorem cut_nonneg (x : ℝ) : 0 ≤ cut x :=
  mul_nonneg (by norm_num) (expNegInvGlue.nonneg _)

theorem cut_pos {x : ℝ} (h : x < 7 / 8) : 0 < cut x :=
  mul_pos (by norm_num) (expNegInvGlue.pos_of_pos (sub_pos.2 h))

theorem farCut_eq_zero {x : ℝ} (h : 0 ≤ x) : farCut x = 0 :=
  expNegInvGlue.zero_of_nonpos (neg_nonpos.2 h)

theorem farCut_pos {x : ℝ} (h : x < 0) : 0 < farCut x :=
  expNegInvGlue.pos_of_pos (neg_pos.2 h)

theorem hasDerivAt_cut {x : ℝ} (h : x < 7 / 8) :
    HasDerivAt cut (-(128 * (Real.exp (-(7 / 8 - x)⁻¹) / (7 / 8 - x) ^ 2))) x := by
  have hne : (7 : ℝ) / 8 - x ≠ 0 := (sub_pos.2 h).ne'
  have he : cut =ᶠ[𝓝 x] fun y => 128 * Real.exp (-(7 / 8 - y)⁻¹) := by
    filter_upwards [Iio_mem_nhds h] with y hy
    have hy' : y < 7 / 8 := hy
    simp [cut, expNegInvGlue, not_le.2 (sub_pos.2 hy')]
  refine HasDerivAt.congr_of_eventuallyEq ?_ he
  refine ((((hasDerivAt_id x).const_sub (7 / 8)).inv hne).neg.exp.const_mul 128).congr_deriv ?_
  simp only [id_eq, Pi.neg_apply, Pi.inv_apply]
  field_simp

theorem deriv_cut_neg {x : ℝ} (h : x < 7 / 8) : deriv cut x < 0 := by
  rw [(hasDerivAt_cut h).deriv, neg_lt_zero]
  have := sub_pos.2 h
  positivity

theorem deriv_cut_eq_zero {x : ℝ} (h : 7 / 8 ≤ x) : deriv cut x = 0 :=
  IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun y => by
    rw [cut_eq_zero h]; exact cut_nonneg y)

theorem deriv_cut_nonpos (x : ℝ) : deriv cut x ≤ 0 := by
  rcases lt_or_ge x (7 / 8) with h | h
  · exact (deriv_cut_neg h).le
  · exact (deriv_cut_eq_zero h).le

theorem strictAntiOn_cut : StrictAntiOn cut (Iic (7 / 8)) :=
  strictAntiOn_of_deriv_neg (convex_Iic _) contDiff_cut.continuous.continuousOn fun x hx => by
    rw [interior_Iic] at hx
    exact deriv_cut_neg hx

/-- The cut-off falls faster than `x²` on `[-1, 1]`. -/
theorem two_mul_sub_deriv_cut_pos {x : ℝ} (h : -1 ≤ x) : 0 < 2 * x - deriv cut x := by
  rcases lt_or_ge 0 x with h0 | h0
  · linarith [deriv_cut_nonpos x]
  have hx : x < 7 / 8 := by linarith
  rw [(hasDerivAt_cut hx).deriv]
  set u := 7 / 8 - x with hu
  have hu0 : 7 / 8 ≤ u := by rw [hu]; linarith
  have hu1 : u ≤ 15 / 8 := by rw [hu]; linarith
  have hupos : 0 < u := by linarith
  have hinv : u⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hupos two_pos]
    linarith
  have hexp : (1 : ℝ) / 9 ≤ Real.exp (-u⁻¹) := by
    have h2 : Real.exp 2 ≤ 9 := by
      have h3 : Real.exp 1 ≤ 3 := le_of_lt Real.exp_one_lt_three
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [this]
      nlinarith [Real.exp_pos (1 : ℝ)]
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos _) ((Real.exp_le_exp.2 hinv).trans h2)
  have hsq : u ^ 2 ≤ 4 := by nlinarith
  have hd : (1 : ℝ) / 36 ≤ Real.exp (-u⁻¹) / u ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  linarith

/-! ### Smoothness -/

theorem contDiff_mk {f g : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun z => mk (f z) (g z) :=
  (Complex.ofRealCLM.contDiff.comp hf).add ((Complex.ofRealCLM.contDiff.comp hg).mul contDiff_const)

theorem contDiff_extend {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (extend g) :=
  contDiff_mk (hg.comp Complex.reCLM.contDiff)
    ((((contDiff_infty_iff_deriv.1 hg).2).comp Complex.reCLM.contDiff).mul Complex.imCLM.contDiff)

theorem contDiff_sine : ContDiff ℝ ∞ sine :=
  (contDiff_pi.1 Disc.contDiff_discFormula) 1

theorem contDiff_cosine : ContDiff ℝ ∞ cosine :=
  (contDiff_pi.1 Disc.contDiff_discFormula) 0

theorem contDiff_factor : ContDiff ℝ ∞ factor :=
  contDiff_mk
    (contDiff_const.sub (contDiff_const.mul
      ((((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)).pow 2).add
        (Complex.imCLM.contDiff.pow 4))))
    (((contDiff_const.mul (Complex.reCLM.contDiff.pow 3)).mul Complex.imCLM.contDiff).neg)

theorem contDiff_height : ContDiff ℝ ∞ height :=
  (contDiff_const.sub
    ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2))).div_const 2

/-- The map is smooth in the parameter and the point together. -/
theorem contDiff_formula : ContDiff ℝ ∞ fun q : ℝ × ℂ => formula q.1 q.2 := by
  have hw : ∀ {g : ℂ → ℂ}, ContDiff ℝ ∞ g → ContDiff ℝ ∞ fun q : ℝ × ℂ => g q.2 :=
    fun hg => hg.comp contDiff_snd
  have h0 := hw ((contDiff_sine.pow 2).add ((contDiff_extend contDiff_cut).comp contDiff_cosine))
  have h1 := (((hw (contDiff_sine.pow 3)).add ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
      (hw (contDiff_sine.mul (contDiff_factor.comp contDiff_sine))))).add
    (hw (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ((contDiff_height.pow 2).mul
      (contDiff_cut.comp (Complex.reCLM.contDiff.comp contDiff_cosine)))) :
        ContDiff ℝ ∞ fun z => Complex.I * ((height z ^ 2 * cut (cosine z).re : ℝ) : ℂ)))).sub
    (hw (contDiff_sine.mul ((contDiff_extend contDiff_farCut).comp contDiff_cosine)))
  have h2 := hw contDiff_sine
  refine contDiff_pi.2 fun k => ?_
  fin_cases k
  · exact h0
  · exact h1
  · exact h2

/-- At a fixed parameter the map is smooth. -/
theorem contDiff_formula_right (s : ℝ) : ContDiff ℝ ∞ (formula s) := by
  have h := contDiff_formula.comp
    ((contDiff_const (c := s)).prodMk (contDiff_id (𝕜 := ℝ) (E := ℂ) (n := ∞)))
  exact h

/-! ### Coordinates -/

@[simp] theorem sine_re (w : ℂ) : (sine w).re = (1 + height w) * w.im := by
  simp [sine, Disc.discFormula, height]
  left; ring

@[simp] theorem sine_im (w : ℂ) : (sine w).im = height w * w.re := by
  simp [sine, Disc.discFormula, height]

@[simp] theorem cosine_re (w : ℂ) : (cosine w).re = (1 + height w) * w.re := by
  simp [cosine, Disc.discFormula, height]
  left; ring

@[simp] theorem cosine_im (w : ℂ) : (cosine w).im = -(height w * w.im) := by
  simp [cosine, Disc.discFormula, height]

/-- The two coordinates determine the point. -/
theorem eq_of_sine_cosine {w w' : ℂ} (hs : sine w = sine w') (hc : cosine w = cosine w') :
    w = w' := by
  have h1 := congrArg Complex.re hs
  have h2 := congrArg Complex.im hs
  have h3 := congrArg Complex.re hc
  have h4 := congrArg Complex.im hc
  simp only [sine_re, sine_im, cosine_re, cosine_im] at h1 h2 h3 h4
  exact Complex.ext (by linear_combination h3 - h2) (by linear_combination h1 + h4)

theorem height_nonneg {w : ℂ} (h : ‖w‖ ≤ 1) : 0 ≤ height w := by
  have : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
    rw [pow_two, pow_two, ← Complex.normSq_apply, ← Complex.sq_norm]
    exact pow_le_one₀ (norm_nonneg w) h
  simp only [height]
  linarith

theorem sq_add_sq_eq (w : ℂ) : w.re ^ 2 + w.im ^ 2 = 1 - 2 * height w := by
  simp only [height]
  ring

theorem height_le_half (w : ℂ) : height w ≤ 1 / 2 := by
  simp only [height]
  linarith [sq_nonneg w.re, sq_nonneg w.im]

theorem neg_one_le_cosine_re {w : ℂ} (h : ‖w‖ ≤ 1) : -1 ≤ (cosine w).re := by
  rw [cosine_re]
  have h0 := height_nonneg h
  have h1 := height_le_half w
  have hsq : ((1 + height w) * w.re) ^ 2 ≤ 1 := by
    have he := sq_add_sq_eq w
    nlinarith [mul_nonneg (sq_nonneg (1 + height w)) (sq_nonneg w.im),
      mul_nonneg (mul_nonneg h0 h0) (show 0 ≤ 3 + 2 * height w by linarith)]
  nlinarith

/-- A point whose first coordinate is from `7/8` on lies near `1`. -/
theorem re_large {w : ℂ} (hw : ‖w‖ ≤ 1) (h : 7 / 8 ≤ (cosine w).re) :
    7 / 12 ≤ w.re ∧ height w < w.re ^ 2 ∧ w.im ^ 2 < 1 := by
  rw [cosine_re] at h
  have h0 := height_nonneg hw
  have h1 := height_le_half w
  have ha : 0 < w.re := by
    by_contra hc
    nlinarith [not_lt.1 hc]
  have ha' : 7 / 12 ≤ w.re := by nlinarith
  have he := sq_add_sq_eq w
  refine ⟨ha', ?_, ?_⟩ <;> nlinarith [sq_nonneg w.im]

/-- Near `1` the second coordinate determines the point. -/
theorem eq_of_sine_of_large {w w' : ℂ} (hw : ‖w‖ ≤ 1) (hw' : ‖w'‖ ≤ 1)
    (h : 7 / 8 ≤ (cosine w).re) (h' : 7 / 8 ≤ (cosine w').re) (hs : sine w = sine w') :
    w = w' := by
  obtain ⟨ha, -, -⟩ := re_large hw h
  obtain ⟨ha', -, -⟩ := re_large hw' h'
  have hx := congrArg Complex.re hs
  have hy := congrArg Complex.im hs
  simp only [sine_re, sine_im] at hx hy
  have e := sq_add_sq_eq w
  have e' := sq_add_sq_eq w'
  have h0 := height_nonneg hw
  have h0' := height_nonneg hw'
  have key : ∀ {h₁ h₂ a₁ a₂ b₁ b₂ : ℝ}, 0 ≤ h₁ → h₁ < h₂ → 7 / 12 ≤ a₁ → 7 / 12 ≤ a₂ →
      h₁ * a₁ = h₂ * a₂ → (1 + h₁) * b₁ = (1 + h₂) * b₂ → a₁ ^ 2 + b₁ ^ 2 = 1 - 2 * h₁ →
      a₂ ^ 2 + b₂ ^ 2 = 1 - 2 * h₂ → False := by
    intro h₁ h₂ a₁ a₂ b₁ b₂ hh0 hlt hA1 hA2 hy hx e1 e2
    have hb : b₂ ^ 2 ≤ b₁ ^ 2 := by
      have hc : (1 + h₁) ^ 2 * b₁ ^ 2 = (1 + h₂) ^ 2 * b₂ ^ 2 := by
        rw [← mul_pow, ← mul_pow, hx]
      by_contra hcon
      nlinarith [mul_lt_mul_of_pos_left (not_le.1 hcon) (show 0 < (1 + h₁) ^ 2 by positivity),
        mul_le_mul_of_nonneg_right (show (1 + h₁) ^ 2 ≤ (1 + h₂) ^ 2 by nlinarith) (sq_nonneg b₂)]
    have hd : (h₂ - h₁) * (a₁ * (a₁ + a₂)) ≤ (h₂ - h₁) * (2 * h₂) := by
      have hdiff : h₂ * (a₁ - a₂) = (h₂ - h₁) * a₁ := by linear_combination hy
      have h2pos : 0 ≤ h₂ := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hb h2pos, congrArg (fun t => t * (a₁ + a₂)) hdiff]
    have hle := le_of_mul_le_mul_left hd (sub_pos.2 hlt)
    have hlt' : a₂ < a₁ := by nlinarith
    nlinarith [sq_nonneg b₂]
  rcases lt_trichotomy (height w) (height w') with hlt | heq | hlt
  · exact (key h0 hlt ha ha' hy hx e e').elim
  · rw [heq] at hx e
    have hb : w.im = w'.im := mul_left_cancel₀ (by linarith : (1 + height w') ≠ 0) hx
    rw [hb] at e
    refine Complex.ext ?_ hb
    nlinarith
  · exact (key h0' hlt ha' ha hy.symm hx.symm e' e).elim

/-- The first and third coordinate determine the point of the disc, whatever the parameters. -/
theorem eq_of_formula {s s' : ℝ} {w w' : ℂ} (hw : ‖w‖ ≤ 1) (hw' : ‖w'‖ ≤ 1)
    (h : formula s w 0 = formula s' w' 0) (h2 : formula s w 2 = formula s' w' 2) : w = w' := by
  have hs : sine w = sine w' := h2
  have h0 : sine w ^ 2 + extend cut (cosine w) = sine w' ^ 2 + extend cut (cosine w') := h
  rw [hs] at h0
  have he := add_left_cancel h0
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  simp only [extend, mk_re, mk_im] at hr hi
  rcases lt_or_ge (cosine w).re (7 / 8) with hl | hl
  · rcases lt_or_ge (cosine w').re (7 / 8) with hl' | hl'
    · have hX := strictAntiOn_cut.injOn (show _ ∈ Iic (7 / 8 : ℝ) from le_of_lt hl)
        (show _ ∈ Iic (7 / 8 : ℝ) from le_of_lt hl') hr
      rw [hX] at hi
      exact eq_of_sine_cosine hs
        (Complex.ext hX (mul_left_cancel₀ (deriv_cut_neg hl').ne hi))
    · linarith [cut_pos hl, cut_eq_zero hl']
  · rcases lt_or_ge (cosine w').re (7 / 8) with hl' | hl'
    · linarith [cut_pos hl', cut_eq_zero hl]
    · exact eq_of_sine_of_large hw hw' hl hl' hs

/-! ### Derivatives -/

theorem fderiv_sine (w δ : ℂ) : fderiv ℝ sine w δ =
    mk ((1 + height w) * δ.im - Disc.dot w δ * w.im)
      (height w * δ.re - Disc.dot w δ * w.re) := by
  have h := (hasFDerivAt_pi'.1
    ((Disc.contDiff_discFormula.differentiable (by norm_num)) w).hasFDerivAt) 1
  rw [show sine = fun x => Disc.discFormula x 1 from rfl, h.fderiv]
  show fderiv ℝ Disc.discFormula w δ 1 = _
  rw [Disc.fderiv_discFormula_apply]
  apply Complex.ext <;> simp [height]
  left; ring

theorem fderiv_cosine (w δ : ℂ) : fderiv ℝ cosine w δ =
    mk ((1 + height w) * δ.re - Disc.dot w δ * w.re)
      (-(height w * δ.im - Disc.dot w δ * w.im)) := by
  have h := (hasFDerivAt_pi'.1
    ((Disc.contDiff_discFormula.differentiable (by norm_num)) w).hasFDerivAt) 0
  rw [show cosine = fun x => Disc.discFormula x 0 from rfl, h.fderiv]
  show fderiv ℝ Disc.discFormula w δ 0 = _
  rw [Disc.fderiv_discFormula_apply]
  apply Complex.ext <;> simp [height]
  left; ring

theorem hasFDerivAt_extend {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (z δ : ℂ) :
    fderiv ℝ (extend g) z δ = mk (deriv g z.re * δ.re)
      (deriv g z.re * δ.im + deriv (deriv g) z.re * δ.re * z.im) := by
  have h1 := (contDiff_infty_iff_deriv.1 hg).2
  have hr := ((hg.differentiable (by norm_num)) z.re).hasDerivAt.comp_hasFDerivAt z
    Complex.reCLM.hasFDerivAt
  have hd := ((h1.differentiable (by norm_num)) z.re).hasDerivAt.comp_hasFDerivAt z
    Complex.reCLM.hasFDerivAt
  have h := (Complex.ofRealCLM.hasFDerivAt.comp z hr).add
    ((Complex.ofRealCLM.hasFDerivAt.comp z (hd.mul Complex.imCLM.hasFDerivAt)).mul_const Complex.I)
  rw [(show HasFDerivAt (extend g) _ z from h).fderiv]
  apply Complex.ext <;> simp
  ring

/-- The determinant of the second coordinate is positive near `1`. -/
theorem det_sine_pos {w : ℂ} (h : height w < w.re ^ 2) (hb : w.im ^ 2 < 1 + height w) :
    0 < LinearMap.det ((fderiv ℝ sine w : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, fderiv_sine, Disc.dot]
  nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 hb)]

/-- The derivative of the map is injective. -/
theorem injective_fderiv_formula (s : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    Function.Injective (fderiv ℝ (formula s) w) := by
  refine (injective_iff_map_eq_zero _).2 fun δ hδ => ?_
  have hF := ((contDiff_formula_right s).differentiable (by norm_num) w).hasFDerivAt
  have hS := ((contDiff_sine.differentiable (by norm_num)) w).hasFDerivAt
  have h2 : fderiv ℝ sine w δ = 0 := by
    have e := ((hasFDerivAt_pi'.1 hF) 2).unique
      (show HasFDerivAt (fun x => formula s x 2) _ w from hS)
    have := DFunLike.congr_fun e δ
    simp [hδ] at this
    exact this.symm
  rcases lt_or_ge (cosine w).re (7 / 8) with hl | hl
  · have hC := ((contDiff_cosine.differentiable (by norm_num)) w).hasFDerivAt
    have hE := (((contDiff_extend contDiff_cut).differentiable (by norm_num))
      (cosine w)).hasFDerivAt.comp w hC
    have e := ((hasFDerivAt_pi'.1 hF) 0).unique
      (show HasFDerivAt (fun x => formula s x 0) _ w from (hS.pow 2).add hE)
    have h0 := DFunLike.congr_fun e δ
    simp [hδ, h2, hasFDerivAt_extend contDiff_cut] at h0
    have hne : deriv cut ((1 + height w) * w.re) ≠ 0 := by
      simpa using (deriv_cut_neg hl).ne
    have hr := congrArg Complex.re h0
    have hi := congrArg Complex.im h0
    simp [fderiv_cosine] at hr hi
    have hX := hr.resolve_left hne
    rw [hX] at hi
    simp only [mul_zero, zero_mul, neg_zero, add_zero] at hi
    have hY := (mul_eq_zero.1 hi.symm).resolve_left hne
    have s1 := congrArg Complex.re h2
    have s2 := congrArg Complex.im h2
    simp [fderiv_sine] at s1 s2
    exact Complex.ext (by simp; linarith) (by simp; linarith)
  · obtain ⟨-, ha, hb⟩ := re_large hw hl
    have hdet := det_sine_pos ha (by linarith [height_nonneg hw])
    exact (LinearMap.equivOfDetNeZero _ hdet.ne').injective
      (h2.trans (map_zero _).symm)

/-- The first three coordinates of a real point. -/
def realCurve (s a b : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![b ^ 2 + cut a,
    b ^ 3 + s * b * (1 - scaleN * b ^ 4) - b * farCut a, b]

/-- The boundary goes to `ℝ³`. -/
theorem formula_boundary (s : ℝ) {w : ℂ} (h : height w = 0) :
    formula s w = Flat.real (realCurve s w.re w.im) := by
  have hs : sine w = (w.im : ℂ) := Complex.ext (by simp [h]) (by simp [h])
  have hc : cosine w = (w.re : ℂ) := Complex.ext (by simp [h]) (by simp [h])
  have hq : factor (w.im : ℂ) = ((1 - scaleN * w.im ^ 4 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp only [factor, mk_re, mk_im, Complex.ofReal_re, Complex.ofReal_im] <;>
      ring
  funext k
  fin_cases k <;>
    (simp [formula, realCurve, Flat.real_apply, hs, hc, hq, h, extend, mk]; try ring)

/-- The derivative of the boundary along the circle. -/
def tangent (s a b : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![b * (2 * a - deriv cut a),
    3 * b ^ 2 * a + s * a * (1 - 5 * scaleN * b ^ 4) - (a * farCut a - b ^ 2 * deriv farCut a), a]

/-- `g` has derivative `τ` along the circle at `w` and is holomorphic to first order there. -/
def Along (g : ℂ → ℂ) (w τ : ℂ) : Prop :=
  DifferentiableAt ℝ g w ∧ fderiv ℝ g w (Complex.I * w) = τ ∧
    fderiv ℝ g w (-w) = Complex.I * τ

theorem Along.add {f g : ℂ → ℂ} {w τ σ : ℂ} (hf : Along f w τ) (hg : Along g w σ) :
    Along (fun z => f z + g z) w (τ + σ) := by
  obtain ⟨df, f1, f2⟩ := hf
  obtain ⟨dg, g1, g2⟩ := hg
  refine ⟨df.add dg, ?_, ?_⟩ <;> rw [fderiv_fun_add df dg] <;> (simp [f1, g1, f2, g2]; try ring)

theorem Along.sub {f g : ℂ → ℂ} {w τ σ : ℂ} (hf : Along f w τ) (hg : Along g w σ) :
    Along (fun z => f z - g z) w (τ - σ) := by
  obtain ⟨df, f1, f2⟩ := hf
  obtain ⟨dg, g1, g2⟩ := hg
  refine ⟨df.sub dg, ?_, ?_⟩ <;> rw [fderiv_fun_sub df dg] <;> (simp [f1, g1, f2, g2]; try ring)

theorem Along.mul {f g : ℂ → ℂ} {w τ σ : ℂ} (hf : Along f w τ) (hg : Along g w σ) :
    Along (fun z => f z * g z) w (f w * σ + g w * τ) := by
  obtain ⟨df, f1, f2⟩ := hf
  obtain ⟨dg, g1, g2⟩ := hg
  refine ⟨df.mul dg, ?_, ?_⟩ <;> rw [fderiv_fun_mul df dg] <;> (simp [f1, g1, f2, g2]; try ring)

theorem Along.const (c w : ℂ) : Along (fun _ => c) w 0 :=
  ⟨differentiableAt_const c, by simp, by simp⟩

theorem Along.comp {Ψ f : ℂ → ℂ} {w τ κ : ℂ} (hΨ : DifferentiableAt ℝ Ψ (f w))
    (h1 : fderiv ℝ Ψ (f w) 1 = κ) (hI : fderiv ℝ Ψ (f w) Complex.I = Complex.I * κ)
    (hf : Along f w τ) (hτ : τ.im = 0) : Along (fun z => Ψ (f z)) w (τ * κ) := by
  obtain ⟨df, f1, f2⟩ := hf
  have e : τ = (τ.re : ℂ) := Complex.ext rfl (by simp [hτ])
  refine ⟨hΨ.comp w df, ?_, ?_⟩ <;>
    rw [show (fun z => Ψ (f z)) = Ψ ∘ f from rfl, fderiv_comp w hΨ df,
      ContinuousLinearMap.comp_apply]
  · rw [f1, e, show (τ.re : ℂ) = τ.re • (1 : ℂ) by simp, map_smul, h1]
    simp
  · rw [f2, e, show Complex.I * (τ.re : ℂ) = τ.re • Complex.I by simp [mul_comm], map_smul, hI]
    simp
    ring

theorem along_sine {w : ℂ} (h : height w = 0) : Along sine w (w.re : ℂ) := by
  have he := sq_add_sq_eq w
  refine ⟨(contDiff_sine.differentiable (by norm_num)) w, ?_, ?_⟩ <;> rw [fderiv_sine] <;>
    apply Complex.ext <;> simp [h, Disc.dot]
  · ring_nf; simp
  · ring_nf; simp
  · linear_combination w.im * he - 2 * w.im * h
  · linear_combination w.re * he - 2 * w.re * h

theorem along_cosine {w : ℂ} (h : height w = 0) : Along cosine w (-(w.im : ℂ)) := by
  have he := sq_add_sq_eq w
  refine ⟨(contDiff_cosine.differentiable (by norm_num)) w, ?_, ?_⟩ <;> rw [fderiv_cosine] <;>
    apply Complex.ext <;> simp [h, Disc.dot]
  · ring_nf; simp
  · ring_nf; simp
  · linear_combination w.re * he - 2 * w.re * h
  · linear_combination -w.im * he + 2 * w.im * h

theorem along_extend {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {w : ℂ} (h : height w = 0) :
    Along (fun z => extend g (cosine z)) w (-(w.im : ℂ) * ((deriv g w.re : ℝ) : ℂ)) := by
  refine Along.comp ((contDiff_extend hg).differentiable (by norm_num) _) ?_ ?_ (along_cosine h)
    (by simp) <;> rw [hasFDerivAt_extend hg] <;> apply Complex.ext <;> simp [h]

theorem along_factor {w : ℂ} (h : height w = 0) :
    Along (fun z => factor (sine z)) w ((w.re : ℂ) * ((-4 * scaleN * w.im ^ 3 : ℝ) : ℂ)) := by
  have hv : sine w = (w.im : ℂ) := Complex.ext (by simp [h]) (by simp [h])
  have hre : ∀ z : ℂ, HasFDerivAt (fun v : ℂ => v.re) Complex.reCLM z := fun z =>
    Complex.reCLM.hasFDerivAt
  have him : ∀ z : ℂ, HasFDerivAt (fun v : ℂ => v.im) Complex.imCLM z := fun z =>
    Complex.imCLM.hasFDerivAt
  have hR := (((((hre (w.im : ℂ)).pow 2).add ((him _).pow 2)).pow 2).add ((him _).pow 4)).const_mul
    scaleN |>.const_sub 1
  have hI := (((hre (w.im : ℂ)).pow 3).const_mul (4 * scaleN)).mul (him _) |>.neg
  have hd : HasFDerivAt factor _ (w.im : ℂ) := (Complex.ofRealCLM.hasFDerivAt.comp _ hR).add
    ((Complex.ofRealCLM.hasFDerivAt.comp _ hI).mul_const Complex.I)
  refine Along.comp ((contDiff_factor.differentiable (by norm_num)) _) ?_ ?_ (along_sine h)
    (by simp) <;> rw [hv, hd.fderiv] <;> apply Complex.ext <;> (simp [pow_succ]; try ring)

theorem along_bump {w : ℂ} (h : height w = 0) :
    Along (fun z => Complex.I * ((height z ^ 2 * cut (cosine z).re : ℝ) : ℂ)) w 0 := by
  have hh := ((contDiff_height.differentiable (by norm_num)) w).hasFDerivAt
  have hc : ContDiff ℝ ∞ fun z => cut (cosine z).re :=
    contDiff_cut.comp (Complex.reCLM.contDiff.comp contDiff_cosine)
  have hk : HasFDerivAt (fun z => height z ^ 2 * cut (cosine z).re) (0 : ℂ →L[ℝ] ℝ) w :=
    ((hh.pow 2).mul ((hc.differentiable (by norm_num)) w).hasFDerivAt).congr_fderiv
      (by ext1 δ; simp [h])
  have hd := (Complex.ofRealCLM.hasFDerivAt.comp w hk).const_mul Complex.I
  refine ⟨hd.differentiableAt, ?_, ?_⟩ <;>
    rw [show (fun z => Complex.I * ((height z ^ 2 * cut (cosine z).re : ℝ) : ℂ)) =
      fun z => Complex.I * (Complex.ofRealCLM ∘ fun z => height z ^ 2 * cut (cosine z).re) z
      from rfl, hd.fderiv] <;> simp

/-- On the circle the derivatives along it and into the disc. -/
theorem fderiv_formula_boundary (s : ℝ) {w : ℂ} (h : height w = 0) :
    fderiv ℝ (formula s) w (Complex.I * w) = Flat.real (tangent s w.re w.im) ∧
      fderiv ℝ (formula s) w (-w) = Complex.I • Flat.real (tangent s w.re w.im) := by
  have hv : sine w = (w.im : ℂ) := Complex.ext (by simp [h]) (by simp [h])
  have hc : cosine w = (w.re : ℂ) := Complex.ext (by simp [h]) (by simp [h])
  have hq : factor (w.im : ℂ) = ((1 - scaleN * w.im ^ 4 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp only [factor, mk_re, mk_im, Complex.ofReal_re, Complex.ofReal_im] <;>
      ring
  have hS := along_sine h
  have A0 : Along (fun z => formula s z 0) w ((tangent s w.re w.im 0 : ℝ) : ℂ) := by
    have := (hS.mul hS).add (along_extend contDiff_cut h)
    convert this using 2
    · simp [formula]; ring
    · simp [tangent, hv]; ring
  have A1 : Along (fun z => formula s z 1) w ((tangent s w.re w.im 1 : ℝ) : ℂ) := by
    have := (((hS.mul (hS.mul hS)).add ((Along.const (s : ℂ) w).mul
      (hS.mul (along_factor h)))).add (along_bump h)).sub
        (hS.mul (along_extend contDiff_farCut h))
    convert this using 2
    · simp [formula]; ring
    · simp [tangent, hv, hc, hq, extend, mk]; ring
  have A2 : Along (fun z => formula s z 2) w ((tangent s w.re w.im 2 : ℝ) : ℂ) := by
    exact hS
  have hF := ((contDiff_formula_right s).differentiable (by norm_num) w).hasFDerivAt
  have key : ∀ (δ : ℂ) (k : Fin 3), fderiv ℝ (formula s) w δ k =
      fderiv ℝ (fun z => formula s z k) w δ := fun δ k => by
    rw [((hasFDerivAt_pi'.1 hF) k).fderiv]
    rfl
  constructor <;> funext k <;> rw [key]
  · fin_cases k
    · exact A0.2.1.trans (by simp [Flat.real_apply])
    · exact A1.2.1.trans (by simp [Flat.real_apply])
    · exact A2.2.1.trans (by simp [Flat.real_apply])
  · fin_cases k
    · exact A0.2.2.trans (by simp [Flat.real_apply])
    · exact A1.2.2.trans (by simp [Flat.real_apply])
    · exact A2.2.2.trans (by simp [Flat.real_apply])

end SkeinsOnBranes.Tangency
