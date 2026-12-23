import Canon.Other.Proofs.Lemmas.Knot.HopfPair
import Canon.Other.Proofs.Lemmas.Knot.LinkingNumber
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Tubes around the unit circle and the linking numbers of their longitudes

Off the vertical axis space is an open solid torus around the unit circle. Twisting it `f` times
gives tubes whose longitude has linking number `f` with the circle, for `f` equal to `0`, `1`
or `-1`.
-/

noncomputable section

open scoped ContDiff Topology
open Complex Real

namespace Canon.CircleSurgery

/-- The angular coordinates of a point of `ℝ × ℂ`, turned `f` times. -/
def twistCoord (f : ℤ) (p : ℝ × ℂ) : ℂ × ℂ :=
  (Complex.exp ((2 * π * p.1 : ℝ) * I), p.2 * Complex.exp ((2 * π * f * p.1 : ℝ) * I))

/-- Stereographic projection of the sphere of radius `|(z, w)|`, scaled to the unit sphere. -/
def pairChart (p : ℂ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  (√(normSq p.1 + normSq p.2) - p.2.im)⁻¹ • !₂[p.1.re, p.1.im, p.2.re]

/-- The tube around the unit circle filling space off the axis, twisted `f` times. -/
def circleTube (f : ℤ) (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) := pairChart (twistCoord f p)

/-- The inverse of the untwisted coordinates off the axis. -/
def circleTubeInverse (x : EuclideanSpace ℝ (Fin 3)) : ℂ × ℂ :=
  let ρ := √(x 0 ^ 2 + x 1 ^ 2)
  (⟨x 0 / ρ, x 1 / ρ⟩, ⟨x 2 / ρ, (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - 1) / (2 * ρ)⟩)

lemma circleTube_denom_pos (w : ℂ) : 0 < √(1 + normSq w) - w.im := by
  have h : |w.im| < √(1 + normSq w) := by
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_lt_sqrt (sq_nonneg _)
    rw [normSq_apply]; nlinarith [sq_nonneg w.re]
  linarith [le_abs_self w.im]

lemma normSq_twistCoord_fst (f : ℤ) (p : ℝ × ℂ) : normSq (twistCoord f p).1 = 1 := by
  rw [normSq_eq_norm_sq, twistCoord, norm_exp_ofReal_mul_I]; norm_num

lemma circleTubeInverse_circleTube (f : ℤ) (p : ℝ × ℂ) :
    circleTubeInverse (circleTube f p) = twistCoord f p := by
  obtain ⟨z, w, hzw⟩ : ∃ z w, twistCoord f p = (z, w) := ⟨_, _, rfl⟩
  have hz := normSq_twistCoord_fst f p
  have hd := circleTube_denom_pos w
  have hs : √(1 + normSq w) ^ 2 = 1 + normSq w :=
    Real.sq_sqrt (by linarith [normSq_nonneg w])
  simp only [circleTube, pairChart, hzw] at hz ⊢
  rw [hz]
  set d := √(1 + normSq w) - w.im with hd'
  rw [normSq_apply] at hz
  have hρ : √((d⁻¹ * z.re) ^ 2 + (d⁻¹ * z.im) ^ 2) = d⁻¹ := by
    rw [show (d⁻¹ * z.re) ^ 2 + (d⁻¹ * z.im) ^ 2 = d⁻¹ ^ 2 by linear_combination d⁻¹ ^ 2 * hz,
      Real.sqrt_sq (inv_nonneg.2 hd.le)]
  rw [normSq_apply w] at hs
  simp only [circleTubeInverse, PiLp.smul_apply, smul_eq_mul]
  simp only [Matrix.cons_val]
  rw [hρ]
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)
  · field_simp
  · field_simp
  · field_simp
  · show _ = w.im
    field_simp
    have he : d + w.im = √(1 + normSq w) := by rw [hd']; ring
    rw [normSq_apply w] at he
    rw [← he] at hs
    linear_combination hz - hs

lemma contDiff_twistCoord (f : ℤ) : ContDiff ℝ ∞ (twistCoord f) := by
  have h1 : ∀ c : ℝ, ContDiff ℝ ∞ fun q : ℝ × ℂ => Complex.exp ((c * q.1 : ℝ) * I) := fun c =>
    ((ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)).mul contDiff_const).cexp
  exact (h1 (2 * π)).prodMk (contDiff_snd.mul (h1 (2 * π * f)))

lemma contDiff_circleTube (f : ℤ) : ContDiff ℝ ∞ (circleTube f) := by
  have h := contDiff_twistCoord f
  have e : ∀ q, normSq (twistCoord f q).1 = 1 := normSq_twistCoord_fst f
  unfold circleTube pairChart
  simp only [e]
  have hzr : ContDiff ℝ ∞ fun q => (twistCoord f q).1.re := reCLM.contDiff.comp h.fst
  have hzi : ContDiff ℝ ∞ fun q => (twistCoord f q).1.im := imCLM.contDiff.comp h.fst
  have hwr : ContDiff ℝ ∞ fun q => (twistCoord f q).2.re := reCLM.contDiff.comp h.snd
  have hwi : ContDiff ℝ ∞ fun q => (twistCoord f q).2.im := imCLM.contDiff.comp h.snd
  refine ContDiff.smul (.inv (.sub (.sqrt ?_ fun p => ?_) ?_) fun p => ?_) ?_
  · simp only [normSq_apply]; fun_prop
  · linarith [normSq_nonneg (twistCoord f p).2]
  · fun_prop
  · exact (circleTube_denom_pos _).ne'
  · refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp <;> fun_prop

lemma differentiableAt_circleTubeInverse {x : EuclideanSpace ℝ (Fin 3)}
    (hx : 0 < x 0 ^ 2 + x 1 ^ 2) : DifferentiableAt ℝ circleTubeInverse x := by
  have hs : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) => √(y 0 ^ 2 + y 1 ^ 2)) x :=
    DifferentiableAt.sqrt (by fun_prop) hx.ne'
  have hρ := (Real.sqrt_pos.2 hx).ne'
  have mk : ∀ {a b : EuclideanSpace ℝ (Fin 3) → ℝ},
    DifferentiableAt ℝ a x → DifferentiableAt ℝ b x →
      DifferentiableAt ℝ (fun y => (⟨a y, b y⟩ : ℂ)) x := fun {a b} ha hb => by
    have e : (fun y => (⟨a y, b y⟩ : ℂ)) = fun y => ofRealCLM (a y) + ofRealCLM (b y) * I := by
      funext y; simp [Complex.ext_iff]
    rw [e]; fun_prop
  have d : ∀ {a b : EuclideanSpace ℝ (Fin 3) → ℝ}, DifferentiableAt ℝ a x →
      DifferentiableAt ℝ b x → b x ≠ 0 → DifferentiableAt ℝ (fun y => a y / b y) x :=
    fun ha hb h => by simp only [div_eq_mul_inv]; exact ha.fun_mul (hb.inv h)
  exact (mk (d (by fun_prop) hs hρ) (d (by fun_prop) hs hρ)).prodMk
    (mk (d (by fun_prop) hs hρ)
      (d (by fun_prop) (hs.const_mul 2) (mul_ne_zero two_ne_zero hρ)))

lemma sq_add_sq_circleTube_pos (f : ℤ) (p : ℝ × ℂ) :
    0 < circleTube f p 0 ^ 2 + circleTube f p 1 ^ 2 := by
  have hz := normSq_twistCoord_fst f p
  have hd := circleTube_denom_pos (twistCoord f p).2
  simp only [circleTube, pairChart, hz]
  rw [normSq_apply] at hz
  simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val]
  have := inv_pos.2 hd
  nlinarith [pow_pos this 2]

lemma hasFDerivAt_twistCoord (f : ℤ) (p : ℝ × ℂ) :
    ∃ D : ℝ × ℂ →L[ℝ] ℂ × ℂ, HasFDerivAt (twistCoord f) D p ∧ Function.Injective D := by
  have h1 : HasFDerivAt (fun q : ℝ × ℂ => Complex.exp ((2 * π * q.1 : ℝ) * I))
      (Complex.exp ((2 * π * p.1 : ℝ) * I) •
        ((ofRealCLM.comp ((2 * π) • ContinuousLinearMap.fst ℝ ℝ ℂ)).smulRight I)) p :=
    (((ofRealCLM.hasFDerivAt (x := 2 * π * p.1)).comp p
      (hasFDerivAt_fst.const_mul (2 * π))).mul_const I).cexp.congr_fderiv (by
      ext q <;> simp <;> ring)
  have h2 : HasFDerivAt (fun q : ℝ × ℂ => Complex.exp ((2 * π * f * q.1 : ℝ) * I))
      (Complex.exp ((2 * π * f * p.1 : ℝ) * I) •
        ((ofRealCLM.comp ((2 * π * (f : ℝ)) • ContinuousLinearMap.fst ℝ ℝ ℂ)).smulRight I)) p :=
    (((ofRealCLM.hasFDerivAt (x := 2 * π * f * p.1)).comp p
      (hasFDerivAt_fst.const_mul (2 * π * f))).mul_const I).cexp.congr_fderiv (by
      ext q <;> simp <;> ring)
  refine ⟨_, h1.prodMk (hasFDerivAt_snd.mul h2), (injective_iff_map_eq_zero _).2 fun q hq => ?_⟩
  have e := Prod.ext_iff.1 hq
  simp [Complex.exp_ne_zero] at e
  have ht : q.1 = 0 := by
    exact e.1
  refine Prod.ext ht ?_
  simpa [ht, Complex.exp_ne_zero] using e.2

lemma fderiv_circleTube_bijective (f : ℤ) (p : ℝ × ℂ) :
    Function.Bijective (fderiv ℝ (circleTube f) p) := by
  obtain ⟨D, hD, hinj⟩ := hasFDerivAt_twistCoord f p
  have hc := ((differentiableAt_circleTubeInverse (sq_add_sq_circleTube_pos f p)).hasFDerivAt.comp p
    ((contDiff_circleTube f).differentiable (by simp) p).hasFDerivAt).unique
    (hD.congr_of_eventuallyEq (.of_forall fun q => circleTubeInverse_circleTube f q))
  have hi : Function.Injective (fderiv ℝ (circleTube f) p) := by
    intro a b hab
    apply hinj
    rw [← hc]
    simp [hab]
  have he := LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ (circleTube f) p).toLinearMap)
      (by simp [Module.finrank_prod, Complex.finrank_real_complex])
  exact ⟨hi, he.1 hi⟩

lemma twistCoord_eq_iff (f : ℤ) (p q : ℝ × ℂ) :
    twistCoord f p = twistCoord f q ↔ p.2 = q.2 ∧ ∃ k : ℤ, q.1 = p.1 + k := by
  have key : Complex.exp ((2 * π * p.1 : ℝ) * I) = Complex.exp ((2 * π * q.1 : ℝ) * I) ↔
      ∃ k : ℤ, q.1 = p.1 + k := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨-n, ?_⟩
      have := congrArg Complex.im hn
      simp at this
      have hp : (2 * π) ≠ 0 := by positivity
      push_cast
      apply mul_left_cancel₀ hp
      linarith
    · rintro ⟨k, hk⟩
      exact ⟨-k, by rw [hk]; push_cast; ring⟩
  have hexp : ∀ k : ℤ, q.1 = p.1 + k → Complex.exp ((2 * π * f * q.1 : ℝ) * I) =
      Complex.exp ((2 * π * f * p.1 : ℝ) * I) := fun k hk => by
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨f * k, by rw [hk]; push_cast; ring⟩
  simp only [twistCoord, Prod.mk.injEq, key]
  constructor
  · rintro ⟨⟨k, hk⟩, h⟩
    rw [hexp k hk] at h
    exact ⟨mul_right_cancel₀ (Complex.exp_ne_zero _) h, k, hk⟩
  · rintro ⟨h, k, hk⟩
    exact ⟨⟨k, hk⟩, by rw [h, hexp k hk]⟩

lemma circleTube_eq_iff (f : ℤ) (p q : ℝ × ℂ) :
    circleTube f p = circleTube f q ↔ p.2 = q.2 ∧ ∃ k : ℤ, q.1 = p.1 + k := by
  rw [← twistCoord_eq_iff f]
  refine ⟨fun h => ?_, fun h => by rw [circleTube, h, ← circleTube]⟩
  rw [← circleTubeInverse_circleTube, h, circleTubeInverse_circleTube]

lemma circleTube_zero (f : ℤ) (t : ℝ) :
    circleTube f (t, 0) = (Link.unlink 1).curve ⟨0, Nat.zero_lt_one⟩ t := by
  ext i
  fin_cases i <;>
    simp [circleTube, pairChart, twistCoord, Link.unlink, Link.unitCircleAt, normSq_eq_norm_sq,
      Complex.exp_re, Complex.exp_im, Complex.norm_exp]

/-- The unit circle of the standard unknot is the horizontal circle. -/
lemma curve_unlink_one :
    (Link.unlink 1).curve ⟨0, Nat.zero_lt_one⟩ = HopfPair.horizontalCircle := by
  funext t
  ext i
  fin_cases i <;> simp [Link.unlink, Link.unitCircleAt, HopfPair.horizontalCircle]

/-- The deformation of a longitude to a multiple of a meridian, in coordinates. -/
def longitudePair (f : ℤ) (q : ℝ × ℝ) : ℂ × ℂ :=
  (((1 - q.1 : ℝ) : ℂ) * Complex.exp ((2 * π * q.2 : ℝ) * I) + (q.1 : ℂ),
    Complex.exp ((2 * π * f * q.2 : ℝ) * I))

lemma longitudePair_denom_pos (f : ℤ) (q : ℝ × ℝ) :
    0 < √(normSq (longitudePair f q).1 + normSq (longitudePair f q).2) -
      (longitudePair f q).2.im := by
  set w := (longitudePair f q).2 with hw
  rcases eq_or_ne (longitudePair f q).1 0 with hz | hz
  · have hx : (((1 - q.1 : ℝ) : ℂ) * Complex.exp ((2 * π * q.2 : ℝ) * I)) = -(q.1 : ℂ) :=
      eq_neg_of_add_eq_zero_left hz
    have hn := congrArg (fun c => ‖c‖) hx
    simp only [norm_mul, norm_neg, norm_real, Real.norm_eq_abs, norm_exp_ofReal_mul_I,
      mul_one] at hn
    have hq : q.1 = 1 / 2 := by
      rcases abs_eq_abs.1 hn with h | h <;> linarith
    have hs : Real.sin (2 * π * q.2) = 0 := by
      have him := congrArg Complex.im hx
      simp [hq, Complex.exp_im] at him
      norm_num at him
      linarith
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 hs
    have hwim : w.im = 0 := by
      have : 2 * π * f * q.2 = ((f * k : ℤ) : ℝ) * π := by
        push_cast
        linear_combination -(f : ℝ) * hk
      rw [hw, longitudePair, exp_ofReal_mul_I_im, this, Real.sin_int_mul_pi]
    rw [hwim, hz, map_zero, zero_add, sub_zero]
    exact Real.sqrt_pos.2 (normSq_pos.2 (Complex.exp_ne_zero _))
  · have h : |w.im| < √(normSq (longitudePair f q).1 + normSq w) := by
      rw [← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
      rw [normSq_apply w]
      nlinarith [normSq_pos.2 hz, sq_nonneg w.re]
    linarith [le_abs_self w.im]

lemma contDiff_longitude (f : ℤ) : ContDiff ℝ ∞ fun q => pairChart (longitudePair f q) := by
  have hexp : ∀ c : ℝ, ContDiff ℝ ∞ fun q : ℝ × ℝ => Complex.exp ((c * q.2 : ℝ) * I) := fun c =>
    ((ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)).mul contDiff_const).cexp
  have h : ContDiff ℝ ∞ (longitudePair f) :=
    (((ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_fst)).mul (hexp _)).add
      (ofRealCLM.contDiff.comp contDiff_fst)).prodMk (hexp _)
  refine ContDiff.smul (.inv (.sub (.sqrt ?_ fun q => ?_) (imCLM.contDiff.comp h.snd))
    fun q => (longitudePair_denom_pos f q).ne') ?_
  · simp only [normSq_eq_norm_sq]
    exact (h.fst.norm_sq ℝ).add (h.snd.norm_sq ℝ)
  · exact ne_of_gt <| lt_of_lt_of_le (normSq_pos.2 (Complex.exp_ne_zero _))
      (le_add_of_nonneg_left (normSq_nonneg _))
  · refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp
    exacts [reCLM.contDiff.comp h.fst, imCLM.contDiff.comp h.fst, reCLM.contDiff.comp h.snd]

lemma horizontalCircle_ne_pairChart (s : ℝ) {p : ℂ × ℂ} (hw : p.2 ≠ 0)
    (hd : 0 < √(normSq p.1 + normSq p.2) - p.2.im) :
    HopfPair.horizontalCircle s ≠ pairChart p := by
  intro e
  set n := √(normSq p.1 + normSq p.2)
  have hn : n ^ 2 = normSq p.1 + normSq p.2 :=
    Real.sq_sqrt (add_nonneg (normSq_nonneg _) (normSq_nonneg _))
  have c := fun i => congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x i) e
  have h0 := c 0
  have h1 := c 1
  have h2 := c 2
  simp [HopfPair.horizontalCircle, pairChart] at h0 h1 h2
  rcases h2 with h2 | h2
  · exact absurd h2 hd.ne'
  · have hz : p.1.re * p.1.re + p.1.im * p.1.im = (n - p.2.im) ^ 2 := by
      have := Real.sin_sq_add_cos_sq (2 * π * s)
      rw [h0, h1] at this
      field_simp at this
      rw [div_eq_one_iff_eq (pow_ne_zero 2 hd.ne')] at this
      linear_combination this
    rw [normSq_apply, normSq_apply, h2] at hn
    have : p.2.im * (n - p.2.im) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · exact hw (Complex.ext h2 h)
    · linarith

lemma areDisjointLoops_longitude (f : ℤ) (x : ℝ) :
    AreDisjointLoops HopfPair.horizontalCircle fun t => pairChart (longitudePair f (x, t)) where
  contDiff_left := HopfPair.contDiff_horizontalCircle
  contDiff_right := ((contDiff_longitude f).comp (contDiff_const.prodMk contDiff_id)).of_le
    (by simp)
  periodic_left := HopfPair.periodic_horizontalCircle
  periodic_right t := by
    have h : longitudePair f (x, t + 1) = longitudePair f (x, t) := by
      simp only [longitudePair]
      have h' : ∀ k : ℤ, Complex.exp ((2 * π * k * (t + 1) : ℝ) * I) =
          Complex.exp ((2 * π * k * t : ℝ) * I) := fun k => by
        rw [Complex.exp_eq_exp_iff_exists_int]
        exact ⟨k, by push_cast; ring⟩
      have := h' 1
      rw [Int.cast_one, mul_one] at this
      rw [this, h' f]
    exact congrArg pairChart h
  apply_ne s t := horizontalCircle_ne_pairChart s (Complex.exp_ne_zero _)
    (longitudePair_denom_pos f (x, t))

lemma continuous_deriv_longitude {F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hF : ContDiff ℝ ∞ F) :
    Continuous fun p : ℝ × ℝ => deriv (fun t => F (p.1, t)) p.2 := by
  have e : (fun p : ℝ × ℝ => deriv (fun t => F (p.1, t)) p.2) =
      fun p => fderiv ℝ F p (0, 1) := by
    funext p
    exact ((hF.differentiable (by simp) (p.1, p.2)).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
  rw [e]
  exact (hF.continuous_fderiv (by simp)).clm_apply continuous_const

lemma gauss_circleTube_longitude (f : ℤ) :
    gaussLinkingIntegral HopfPair.horizontalCircle (fun t => circleTube f (t, 1)) =
      gaussLinkingIntegral HopfPair.horizontalCircle
        fun t => pairChart (longitudePair f (1, t)) := by
  have e : (fun t => circleTube f (t, 1)) = fun t => pairChart (longitudePair f (0, t)) := by
    funext t; simp [circleTube, twistCoord, longitudePair]
  rw [e]
  exact gaussLinkingIntegral_eq_of_homotopy
    (Γ := fun _ : ℝ => HopfPair.horizontalCircle)
    (Δ := fun x t => pairChart (longitudePair f (x, t)))
    (HopfPair.contDiff_horizontalCircle.continuous.comp continuous_snd)
    ((HopfPair.contDiff_horizontalCircle.continuous_deriv le_rfl).comp continuous_snd)
    (contDiff_longitude f).continuous (continuous_deriv_longitude (contDiff_longitude f))
    (areDisjointLoops_longitude f) 0 1

/-- A deformation from the meridian to a quarter-turn shift of the vertical circle. -/
def meridianPath (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ((1 - Real.smoothTransition q.1) * (√2 - Real.sin (2 * π * q.2))⁻¹) •
      !₂[1, 0, Real.cos (2 * π * q.2)] +
    Real.smoothTransition q.1 • !₂[1 + Real.sin (2 * π * q.2), 0, Real.cos (2 * π * q.2)]

lemma meridian_denom_pos (t : ℝ) : 0 < √2 - Real.sin (2 * π * t) := by
  linarith [Real.one_lt_sqrt_two, Real.sin_le_one (2 * π * t)]

lemma contDiff_meridianPath : ContDiff ℝ ∞ meridianPath := by
  have hsm : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.smoothTransition q.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  refine (ContDiff.smul ((contDiff_const.sub hsm).mul ((ContDiff.sub contDiff_const
    (by fun_prop)).inv fun q => (meridian_denom_pos q.2).ne')) ?_).add (hsm.smul ?_) <;>
  · refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp <;> fun_prop

lemma horizontalCircle_ne_meridianPath (s : ℝ) (q : ℝ × ℝ) :
    HopfPair.horizontalCircle s ≠ meridianPath q := by
  intro e
  set x := Real.smoothTransition q.1
  have hx0 : 0 ≤ x := Real.smoothTransition.nonneg _
  have hx1 : x ≤ 1 := Real.smoothTransition.le_one _
  have c := fun i => congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p i) e
  have h0 := c 0
  have h1 := c 1
  have h2 := c 2
  set d := (√2 - Real.sin (2 * π * q.2))⁻¹ with hd'
  have hd : 0 < d := inv_pos.2 (meridian_denom_pos q.2)
  simp [HopfPair.horizontalCircle, meridianPath, ← hd'] at h0 h1 h2
  have hk : 0 < (1 - x) * d + x := by
    rcases eq_or_lt_of_le hx0 with h | h
    · rw [← h]; simpa using hd
    · linarith [mul_nonneg (sub_nonneg.2 hx1) hd.le]
  have hcos : Real.cos (2 * π * q.2) = 0 :=
    (mul_eq_zero.1 (show ((1 - x) * d + x) * Real.cos (2 * π * q.2) = 0 by
      linear_combination -h2)).resolve_left hk.ne'
  have hc := Real.sin_sq_add_cos_sq (2 * π * s)
  rw [h1] at hc
  have hq := Real.sin_sq_add_cos_sq (2 * π * q.2)
  rw [hcos] at hq
  have hS : Real.sin (2 * π * q.2) = 1 ∨ Real.sin (2 * π * q.2) = -1 :=
    sq_eq_one_iff.1 (by linarith)
  have hC : Real.cos (2 * π * s) = 1 ∨ Real.cos (2 * π * s) = -1 :=
    sq_eq_one_iff.1 (by linarith)
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1s := Real.one_lt_sqrt_two
  have hs2 : √2 < 2 := by nlinarith
  rcases hS with hS | hS <;> rw [hS] at h0 hd'
  · have : d = √2 + 1 := by
      rw [hd']; apply inv_eq_of_mul_eq_one_right; nlinarith
    rcases hC with hC | hC <;> rw [hC, this] at h0 <;>
      rcases eq_or_lt_of_le hx0 with h | h <;> nlinarith
  · have : d = √2 - 1 := by
      rw [hd']; apply inv_eq_of_mul_eq_one_right; nlinarith
    rcases hC with hC | hC <;> rw [hC, this] at h0 <;> nlinarith

lemma periodic_meridianPath (x : ℝ) : Function.Periodic (fun t => meridianPath (x, t)) 1 :=
  fun t => by simp [meridianPath, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma meridianPath_zero (t : ℝ) : meridianPath (0, t) = pairChart (longitudePair 1 (1, t)) := by
  simp [meridianPath, Real.smoothTransition.zero_of_nonpos le_rfl, pairChart, longitudePair,
    normSq_eq_norm_sq, Complex.norm_exp, Complex.exp_re, Complex.exp_im]
  norm_num

lemma meridianPath_one (t : ℝ) : meridianPath (1, t) = HopfPair.verticalCircle (t + 1 / 4) := by
  have h : 2 * π * (t + 1 / 4) = 2 * π * t + π / 2 := by ring
  simp only [meridianPath, Real.smoothTransition.one_of_one_le le_rfl, HopfPair.verticalCircle, h,
    Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  ext i
  fin_cases i <;> simp

lemma gauss_meridian : gaussLinkingIntegral HopfPair.horizontalCircle
    (fun t => pairChart (longitudePair 1 (1, t))) = 1 := by
  have h1 := gaussLinkingIntegral_eq_of_homotopy
    (Γ := fun _ : ℝ => HopfPair.horizontalCircle) (Δ := fun x t => meridianPath (x, t))
    (HopfPair.contDiff_horizontalCircle.continuous.comp continuous_snd)
    ((HopfPair.contDiff_horizontalCircle.continuous_deriv le_rfl).comp continuous_snd)
    contDiff_meridianPath.continuous (continuous_deriv_longitude contDiff_meridianPath)
    (fun x => ⟨HopfPair.contDiff_horizontalCircle,
      (contDiff_meridianPath.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp),
      HopfPair.periodic_horizontalCircle, periodic_meridianPath x,
      fun s t => horizontalCircle_ne_meridianPath s (x, t)⟩) 0 1
  simp only [meridianPath_zero, meridianPath_one] at h1
  have hV : ContDiff ℝ ∞ HopfPair.verticalCircle :=
    contDiff_euclidean.2 fun j => by fin_cases j <;> simp [HopfPair.verticalCircle] <;> fun_prop
  have hF : ContDiff ℝ ∞ fun q : ℝ × ℝ => HopfPair.verticalCircle (q.2 + q.1 / 4) :=
    hV.comp (by fun_prop)
  have h2 := gaussLinkingIntegral_eq_of_homotopy
    (Γ := fun _ : ℝ => HopfPair.horizontalCircle)
    (Δ := fun x t => HopfPair.verticalCircle (t + x / 4))
    (HopfPair.contDiff_horizontalCircle.continuous.comp continuous_snd)
    ((HopfPair.contDiff_horizontalCircle.continuous_deriv le_rfl).comp continuous_snd)
    hF.continuous (continuous_deriv_longitude hF)
    (fun x => ⟨HopfPair.contDiff_horizontalCircle,
      (hV.comp (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => t + x / 4)).of_le (by simp),
      HopfPair.periodic_horizontalCircle,
      fun t => by rw [add_right_comm]; exact HopfPair.periodic_verticalCircle _,
      fun s t => HopfPair.horizontalCircle_ne_verticalCircle s _⟩) 1 0
  rw [h1, h2, gaussLinkingIntegral_eq_density]
  simp only [zero_div, add_zero]
  rw [HopfPair.integral_density]
  field_simp

/-- The longitudes of the tubes twisted `0`, `1` and `-1` times have these linking numbers. -/
theorem linkingNumber_circleTube {f : ℤ} (hf : f = 0 ∨ f = 1 ∨ f = -1) :
    ∃ h : AreDisjointLoops HopfPair.horizontalCircle (fun t => circleTube f (t, 1)),
      linkingNumber h = f := by
  have hd : AreDisjointLoops HopfPair.horizontalCircle (fun t => circleTube f (t, 1)) := by
    convert areDisjointLoops_longitude f 0 using 1
    funext t
    simp [circleTube, twistCoord, longitudePair]
  refine ⟨hd, linkingNumber_eq_of_eq_intCast hd ?_⟩
  rw [gauss_circleTube_longitude]
  rcases hf with rfl | rfl | rfl
  · have : (fun t : ℝ => pairChart (longitudePair 0 (1, t))) = fun _ => pairChart (1, 1) := by
      funext t; simp [longitudePair]
    rw [this]
    simp [gaussLinkingIntegral, Matrix.det_fin_three]
  · exact_mod_cast gauss_meridian
  · have h1 := gaussLinkingIntegral_comp_neg_right (areDisjointLoops_longitude 1 1)
    rw [gauss_meridian] at h1
    have : (fun t : ℝ => pairChart (longitudePair (-1) (1, t))) =
        fun t : ℝ => pairChart (longitudePair 1 (1, -t)) := by
      funext t; simp [longitudePair]
    rw [this, h1]
    norm_num

end Canon.CircleSurgery
