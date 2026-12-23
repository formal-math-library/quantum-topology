/-
Discs of revolution in three-space about the vertical axis.
-/
import Canon.Lemmas.Manifold3.RadialForm
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Tactic

/-!
# Discs of revolution

For functions `P` and `h` of one variable the map `w ↦ (P(t) w, h(t))`, `t = ‖w‖²`, sends the
plane to three-space equivariantly for the rotations about the vertical axis.  We compute its
derivative, say when it is an immersion, and give three particular profiles: the paraboloid over
the unit disc, the flat disc parametrised with a critical centre, and an immersed disc with a
circle of double points that is flat along its boundary.
-/

open scoped Manifold ContDiff
open Manifold3.RadialForm

noncomputable section

namespace Manifold3.RevolutionDisc

/-- The map `w ↦ (P(t) w, h(t))` with `t = ‖w‖²`. -/
def disc (P h : ℝ → ℝ) : ℂ → Space3 := fun w =>
  !₂[P (w.re * w.re + w.im * w.im) * w.re, P (w.re * w.re + w.im * w.im) * w.im,
    h (w.re * w.re + w.im * w.im)]

/-- A disc of revolution with smooth profile is smooth. -/
theorem contMDiff_disc {P h : ℝ → ℝ} (hP : ContDiff ℝ ∞ P) (hh : ContDiff ℝ ∞ h) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ (disc P h) := by
  refine contMDiff_iff_contDiff.2 ?_
  have hre : ContDiff ℝ ∞ fun w : ℂ => w.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ fun w : ℂ => w.im := Complex.imCLM.contDiff
  have ht : ContDiff ℝ ∞ fun w : ℂ => w.re * w.re + w.im * w.im :=
    (hre.mul hre).add (him.mul him)
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp only [disc, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  · exact (hP.comp ht).mul hre
  · exact (hP.comp ht).mul him
  · exact hh.comp ht

/-- The derivative of a disc of revolution. -/
theorem mfderiv_disc {P h P' h' : ℝ → ℝ} (hP : ∀ t, HasDerivAt P (P' t) t)
    (hh : ∀ t, HasDerivAt h (h' t) t) (w v : ℂ) :
    (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (disc P h) w v : Space3) =
      !₂[P (w.re * w.re + w.im * w.im) * v.re +
          2 * P' (w.re * w.re + w.im * w.im) * (w.re * v.re + w.im * v.im) * w.re,
        P (w.re * w.re + w.im * w.im) * v.im +
          2 * P' (w.re * w.re + w.im * w.im) * (w.re * v.re + w.im * v.im) * w.im,
        2 * h' (w.re * w.re + w.im * w.im) * (w.re * v.re + w.im * v.im)] := by
  have hre : HasFDerivAt (fun z : ℂ => z.re) Complex.reCLM w := Complex.reCLM.hasFDerivAt
  have him : HasFDerivAt (fun z : ℂ => z.im) Complex.imCLM w := Complex.imCLM.hasFDerivAt
  have ht := (hre.fun_mul hre).fun_add (him.fun_mul him)
  have hPt := (hP (w.re * w.re + w.im * w.im)).comp_hasFDerivAt w ht
  have hht := (hh (w.re * w.re + w.im * w.im)).comp_hasFDerivAt w ht
  have hd : DifferentiableAt ℝ (disc P h) w := by
    refine differentiableAt_euclidean.2 fun i => ?_
    fin_cases i <;> simp only [disc, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    · exact (hPt.fun_mul hre).differentiableAt
    · exact (hPt.fun_mul him).differentiableAt
    · exact hht.differentiableAt
  rw [mfderiv_eq_fderiv]
  refine PiLp.ext fun i => ?_
  have hi : ∀ L : ℂ →L[ℝ] ℝ, HasFDerivAt (fun z => disc P h z i) L w →
      (fderiv ℝ (disc P h) w v) i = L v := fun L hL => by
    have h1 := (EuclideanSpace.proj (i : Fin 3) : Space3 →L[ℝ] ℝ).hasFDerivAt.comp w hd.hasFDerivAt
    exact DFunLike.congr_fun (h1.unique hL) v
  fin_cases i
  · refine (hi _ (hPt.fun_mul hre)).trans ?_
    simp
    ring
  · refine (hi _ (hPt.fun_mul him)).trans ?_
    simp [Function.comp]
    ring
  · refine (hi _ hht).trans ?_
    simp
    ring

/-- A disc of revolution with positive `P` is an immersion at a point as soon as
`P + 2 t P'` is nonzero where `h'` vanishes. -/
theorem injective_mfderiv_disc {P h P' h' : ℝ → ℝ} (hP : ∀ t, HasDerivAt P (P' t) t)
    (hh : ∀ t, HasDerivAt h (h' t) t) (w : ℂ) (hpos : P (w.re * w.re + w.im * w.im) ≠ 0)
    (hcrit : h' (w.re * w.re + w.im * w.im) = 0 → P (w.re * w.re + w.im * w.im) +
      2 * (w.re * w.re + w.im * w.im) * P' (w.re * w.re + w.im * w.im) ≠ 0) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (disc P h) w) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  replace hv := ((mfderiv_disc hP hh w v).symm.trans hv : (_ : Space3) = 0)
  set t := w.re * w.re + w.im * w.im with ht
  have h0 : P t * (show ℂ from v).re + 2 * P' t * (w.re * (show ℂ from v).re +
      w.im * (show ℂ from v).im) * w.re = 0 := by simpa using congrArg (fun y : Space3 => y 0) hv
  have h1 : P t * (show ℂ from v).im + 2 * P' t * (w.re * (show ℂ from v).re +
      w.im * (show ℂ from v).im) * w.im = 0 := by simpa using congrArg (fun y : Space3 => y 1) hv
  have h2 : 2 * h' t * (w.re * (show ℂ from v).re + w.im * (show ℂ from v).im) = 0 := by
    simpa using congrArg (fun y : Space3 => y 2) hv
  have hs : w.re * (show ℂ from v).re + w.im * (show ℂ from v).im = 0 := by
    by_contra hs
    have hh0 : h' t = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · linarith
      · exact absurd h hs
    refine hcrit hh0 ((mul_eq_zero.1 ?_).resolve_right hs)
    linear_combination w.re * h0 + w.im * h1
  rw [hs] at h0 h1
  simp [hpos] at h0 h1
  exact Complex.ext h0 h1

/-- Over a point of the unit circle where `h' = 0` and neither `P` nor `P + 2 P'` vanishes, the
tangent plane of a disc of revolution is horizontal. -/
theorem range_mfderiv_disc_of_circle {P h P' h' : ℝ → ℝ} (hP : ∀ t, HasDerivAt P (P' t) t)
    (hh : ∀ t, HasDerivAt h (h' t) t) {w : ℂ} (hw : w.re * w.re + w.im * w.im = 1)
    (hP1 : P 1 = 1) (hh' : h' 1 = 0) (hne : 1 + 2 * P' 1 ≠ 0) (v : Space3) :
    (∃ a : ℂ, mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (disc P h) w a = v) ↔ v 2 = 0 := by
  constructor
  · rintro ⟨a, rfl⟩
    rw [mfderiv_disc hP hh, hw, hh']
    simp
  · intro hv
    set c := 2 * P' 1 / (1 + 2 * P' 1) * (w.re * v 0 + w.im * v 1) with hc
    refine ⟨⟨v 0 - c * w.re, v 1 - c * w.im⟩, ?_⟩
    rw [mfderiv_disc hP hh, hw, hP1, hh']
    have key : 2 * P' 1 * (w.re * (v 0 - c * w.re) + w.im * (v 1 - c * w.im)) = c := by
      have : w.re * (v 0 - c * w.re) + w.im * (v 1 - c * w.im) = w.re * v 0 + w.im * v 1 - c := by
        linear_combination -c * hw
      rw [this, hc]
      field_simp
      ring
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [key, hv]

/-- On the unit circle in the plane `z = 0` the form with `f = 1 - 2 s`, `g = 1 - s` is `-dz`. -/
theorem radialForm_circle {p : Space3} (hp : p 0 ^ 2 + p 1 ^ 2 = 1) (v : Space3) :
    radialForm (fun s => 1 - 2 * s) (fun s => 1 - s) p (fun _ => v) = -v 2 := by
  rw [show (fun _ : Fin 1 => v) = ![v] by funext i; fin_cases i; rfl]
  exact (form_apply _ _ v).trans (by simp [radialCoeff, hp]; ring)

/-- The image of the unit circle under a disc of revolution with `P 1 = 1`. -/
theorem disc_circle {P h : ℝ → ℝ} {w : ℂ} (hw : w.re * w.re + w.im * w.im = 1) (hP1 : P 1 = 1) :
    disc P h w 0 ^ 2 + disc P h w 1 ^ 2 = 1 := by
  simp [disc, hw, hP1]
  linear_combination hw

/-- A number of modulus one has `re² + im² = 1`. -/
theorem re_mul_re_add_eq_one {w : ℂ} (hw : ‖w‖ = 1) : w.re * w.re + w.im * w.im = 1 := by
  have h := Complex.sq_norm w
  rw [hw, Complex.normSq_apply] at h
  linarith

/-! ### The three profiles -/

/-- The paraboloid over the unit disc, with the unit circle of the plane as boundary. -/
def bowl : ℂ → Space3 := disc (fun _ => 1) fun t => t - 1

/-- The flat unit disc parametrised by `w ↦ ‖w‖² w`. -/
def pinched : ℂ → Space3 := disc (fun t => t) fun _ => 0

/-- An immersed disc, flat along the unit circle, with a circle of double points. -/
def curl : ℂ → Space3 :=
  disc (fun t => 1 - 256 / 93 * (t * (1 - t))) fun t => (1 - t) ^ 2 * (t - 27 / 304)

/-- The derivative of the first profile of `curl`. -/
theorem hasDerivAt_curlRadius (t : ℝ) :
    HasDerivAt (fun t => 1 - 256 / 93 * (t * (1 - t))) (256 / 93 * (2 * t - 1)) t := by
  have h := (((hasDerivAt_id t).fun_mul ((hasDerivAt_id t).const_sub 1)).const_mul
    (256 / 93 : ℝ)).const_sub 1
  exact h.congr_deriv (by simp; ring)

/-- The derivative of the second profile of `curl`. -/
theorem hasDerivAt_curlHeight (t : ℝ) :
    HasDerivAt (fun t => (1 - t) ^ 2 * (t - 27 / 304))
      ((1 - t) * (1 + 27 / 152 - 3 * t)) t := by
  have h := (((hasDerivAt_id t).const_sub 1).fun_pow 2).fun_mul
    ((hasDerivAt_id t).sub_const (27 / 304))
  exact h.congr_deriv (by simp; ring)

/-- The paraboloid is an embedded disc. -/
theorem bowl_embedded : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ bowl ∧
    Set.InjOn bowl (Metric.closedBall 0 1) ∧
    ∀ w, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) bowl w) := by
  refine ⟨contMDiff_disc contDiff_const (contDiff_id.sub contDiff_const), fun a _ b _ h => ?_,
    fun w => injective_mfderiv_disc (P' := fun _ => 0) (h' := fun _ => 1)
      (fun t => hasDerivAt_const t 1) (fun t => (hasDerivAt_id t).sub_const 1) w one_ne_zero
      fun h => absurd h one_ne_zero⟩
  have h0 := congrArg (fun y : Space3 => y 0) h
  have h1 := congrArg (fun y : Space3 => y 1) h
  simp [bowl, disc] at h0 h1
  exact Complex.ext h0 h1

/-- The boundary of the paraboloid is Legendrian for the form with `f = 1 - 2 s`, `g = 1 - s`. -/
theorem radialForm_bowl_circle {w : ℂ} (hw : ‖w‖ = 1) :
    radialForm (fun s => 1 - 2 * s) (fun s => 1 - s) (bowl w)
      (fun _ => mfderiv 𝓘(ℝ, ℂ) (𝓡 3) bowl w (Complex.I * w)) = 0 := by
  have h1 := re_mul_re_add_eq_one hw
  refine (radialForm_circle (disc_circle h1 rfl) _).trans ?_
  refine (congrArg (fun y : Space3 => -y 2) (mfderiv_disc (P' := fun _ => 0) (h' := fun _ => 1)
    (fun t => hasDerivAt_const t 1) (fun t => (hasDerivAt_id t).sub_const 1) w
    (Complex.I * w))).trans ?_
  simp
  ring

/-- The paraboloid meets the plane field of that form transversely at the point `1`. -/
theorem radialForm_bowl_one :
    radialForm (fun s => 1 - 2 * s) (fun s => 1 - s) (bowl 1)
      (fun _ => mfderiv 𝓘(ℝ, ℂ) (𝓡 3) bowl 1 (1 : ℂ)) ≠ 0 := by
  intro h
  replace h := (congrArg (fun y : Space3 => -y 2) (mfderiv_disc (P' := fun _ => 0)
    (h' := fun _ => 1) (fun t => hasDerivAt_const t 1) (fun t => (hasDerivAt_id t).sub_const 1)
    1 1)).symm.trans ((radialForm_circle (disc_circle (by simp) rfl) _).symm.trans h)
  simp at h

/-- The pinched disc is injective and smooth, its boundary is tangent to the planes of the form
with `f = 1 - 2 s`, `g = 1 - s`, and it is no immersion at the centre. -/
theorem pinched_spec : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ pinched ∧
    Set.InjOn pinched (Metric.closedBall 0 1) ∧
    ¬ Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) pinched 0) ∧
    ∀ w : ℂ, ‖w‖ = 1 → ∀ v,
      radialForm (fun s => 1 - 2 * s) (fun s => 1 - s) (pinched w) (fun _ => v) = 0 ↔
        ∃ a : ℂ, mfderiv 𝓘(ℝ, ℂ) (𝓡 3) pinched w a = v := by
  refine ⟨contMDiff_disc contDiff_id contDiff_const, fun a _ b _ h => ?_, fun h => ?_,
    fun w hw v => ?_⟩
  · have h0 : (a.re * a.re + a.im * a.im) * a.re = (b.re * b.re + b.im * b.im) * b.re := by
      simpa [pinched, disc] using congrArg (fun y : Space3 => y 0) h
    have h1 : (a.re * a.re + a.im * a.im) * a.im = (b.re * b.re + b.im * b.im) * b.im := by
      simpa [pinched, disc] using congrArg (fun y : Space3 => y 1) h
    set s := a.re * a.re + a.im * a.im with hs
    set t := b.re * b.re + b.im * b.im with ht
    have h3 : s ^ 3 = t ^ 3 := by
      linear_combination (s * a.re + t * b.re) * h0 + (s * a.im + t * b.im) * h1 +
        s ^ 2 * hs - t ^ 2 * ht
    have hst : s = t :=
      (pow_left_inj₀ (by nlinarith [mul_self_nonneg a.re, mul_self_nonneg a.im])
        (by nlinarith [mul_self_nonneg b.re, mul_self_nonneg b.im]) (by norm_num)).1 h3
    rcases eq_or_ne t 0 with h2 | h2
    · have ha : a.re = 0 ∧ a.im = 0 := by
        constructor <;> nlinarith [mul_self_nonneg a.re, mul_self_nonneg a.im]
      have hb : b.re = 0 ∧ b.im = 0 := by
        constructor <;> nlinarith [mul_self_nonneg b.re, mul_self_nonneg b.im]
      exact Complex.ext (ha.1.trans hb.1.symm) (ha.2.trans hb.2.symm)
    · rw [hst] at h0 h1
      exact Complex.ext (mul_left_cancel₀ h2 h0) (mul_left_cancel₀ h2 h1)
  · have h0 : mfderiv 𝓘(ℝ, ℂ) (𝓡 3) pinched 0 (1 : ℂ) =
        mfderiv 𝓘(ℝ, ℂ) (𝓡 3) pinched 0 (0 : ℂ) := by
      refine (mfderiv_disc (P' := fun _ => 1) (h' := fun _ => 0) (fun t => hasDerivAt_id t)
        (fun t => hasDerivAt_const t 0) 0 1).trans (Eq.trans ?_
          (mfderiv_disc (P' := fun _ => 1) (h' := fun _ => 0) (fun t => hasDerivAt_id t)
            (fun t => hasDerivAt_const t 0) 0 0).symm)
      refine PiLp.ext fun i => ?_
      fin_cases i <;> simp
    exact (one_ne_zero (α := ℂ)) (h h0)
  · have h1 := re_mul_re_add_eq_one hw
    refine (Iff.of_eq (congrArg (· = (0 : ℝ)) (radialForm_circle (disc_circle h1 rfl) v))).trans
      (neg_eq_zero.trans ?_)
    exact (range_mfderiv_disc_of_circle (P' := fun _ => 1) (h' := fun _ => 0)
      (fun t => hasDerivAt_id t) (fun t => hasDerivAt_const t 0) h1 rfl rfl (by norm_num) v).symm

/-- The curled disc is a smooth immersion of the closed disc whose boundary is tangent to the
planes of the form with `f = 1 - 2 s`, `g = 1 - s`; it takes one value at `1/2` and `3/4`. -/
theorem curl_spec : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ curl ∧
    (∀ w, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) curl w)) ∧
    curl ((1 / 2 : ℝ) : ℂ) = curl ((3 / 4 : ℝ) : ℂ) ∧
    ∀ w : ℂ, ‖w‖ = 1 → ∀ v,
      radialForm (fun s => 1 - 2 * s) (fun s => 1 - s) (curl w) (fun _ => v) = 0 ↔
        ∃ a : ℂ, mfderiv 𝓘(ℝ, ℂ) (𝓡 3) curl w a = v := by
  refine ⟨contMDiff_disc (by fun_prop) (by fun_prop), fun w => ?_, ?_, fun w hw v => ?_⟩
  · refine injective_mfderiv_disc hasDerivAt_curlRadius hasDerivAt_curlHeight w ?_ fun h => ?_
    · nlinarith [sq_nonneg (2 * (w.re * w.re + w.im * w.im) - 1)]
    · rcases mul_eq_zero.1 h with h | h
      · rw [show w.re * w.re + w.im * w.im = 1 by linarith]
        norm_num
      · rw [show w.re * w.re + w.im * w.im = 179 / 456 by linarith]
        norm_num
  · ext i
    fin_cases i <;> simp [curl, disc] <;> norm_num
  · have h1 := re_mul_re_add_eq_one hw
    refine (Iff.of_eq (congrArg (· = (0 : ℝ))
      (radialForm_circle (disc_circle h1 (by norm_num)) v))).trans (neg_eq_zero.trans ?_)
    exact (range_mfderiv_disc_of_circle hasDerivAt_curlRadius hasDerivAt_curlHeight h1
      (by norm_num) (by norm_num) (by norm_num) v).symm

end Manifold3.RevolutionDisc
