import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Canon.Other.Proofs.Lemmas.Manifold.FlowCollar
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Width
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Differentials
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.SideProfile

/-!
# A sheet moved by one copy of `R₊` is regular near the edge

Near the edge the sheet map turned by the profile of a small scale, on the chosen sides of the
sutures, takes the value one
transversally to the levels of the height, at every height small enough: where the profile is near
a whole number it is flat and the sheet is transversal, elsewhere it is steep across the sutures.

## Main results

* `Canon.Sutured.Piece.IsSheet.exists_shift_regular`
* `Canon.Sutured.Piece.IsSheet.surjective_sutures_shiftedMap`
-/

noncomputable section

open Set Metric Filter Function
open scoped Manifold ContDiff Topology Real

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- The imaginary part of a turned value. -/
private theorem im_mul_exp (z : ℂ) (t : ℝ) :
    (z * (Circle.exp t : ℂ)).im = z.im * Real.cos t + z.re * Real.sin t := by
  simp [Circle.coe_exp, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

omit [IsManifold (𝓡 3) ∞ N] in
/-- The imaginary part of a turned map is smooth. -/
private theorem contMDiff_im_mul_exp {φ : N → ℂ} {θ : N → ℝ}
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ) (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y * (Circle.exp (θ y) : ℂ)).im := by
  have hK : ContDiff ℝ ∞ fun p : ℂ × ℝ => p.1.im * Real.cos p.2 + p.1.re * Real.sin p.2 :=
    ((Complex.imCLM.contDiff.comp contDiff_fst).mul (Real.contDiff_cos.comp contDiff_snd)).add
      ((Complex.reCLM.contDiff.comp contDiff_fst).mul (Real.contDiff_sin.comp contDiff_snd))
  exact (hK.contMDiff.comp (hφ.prodMk_space hθ)).congr fun y => im_mul_exp _ _

omit [IsManifold (𝓡 3) ∞ N] in
/-- The turned map `φ · exp (iθ)` has, where it is one, along a vector the derivative of its
imaginary part equal to that of `θ` plus the turning speed of `φ`. -/
theorem mfderiv_im_mul_exp {φ : N → ℂ} {θ : N → ℝ} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ)
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ) {x : N} (hn : ‖φ x‖ = 1)
    (hx : φ x * (Circle.exp (θ x) : ℂ) = 1) (v : TangentSpace (𝓡 3) x) :
    (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y * (Circle.exp (θ y) : ℂ)).im) x v) =
      (φ x).re * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) φ x v).im -
        (φ x).im * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) φ x v).re +
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ x v) := by
  set K : ℂ × ℝ → ℝ := fun p => p.1.im * Real.cos p.2 + p.1.re * Real.sin p.2 with hK
  have hfun : (fun y => (φ y * (Circle.exp (θ y) : ℂ)).im) = K ∘ fun y => (φ y, θ y) :=
    funext fun y => im_mul_exp _ _
  have hi := (Complex.imCLM.hasFDerivAt (x := φ x)).comp (φ x, θ x)
    (hasFDerivAt_fst (𝕜 := ℝ) (p := (φ x, θ x)))
  have hr := (Complex.reCLM.hasFDerivAt (x := φ x)).comp (φ x, θ x)
    (hasFDerivAt_fst (𝕜 := ℝ) (p := (φ x, θ x)))
  have ht : HasFDerivAt (fun p : ℂ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℂ ℝ) (φ x, θ x) :=
    hasFDerivAt_snd
  have hKd := (hi.mul ht.cos).add (hr.mul ht.sin)
  have hp := hφ.prodMk_space hθ
  -- the turn at the point is the conjugate of the value
  have hc : (Circle.exp (θ x) : ℂ) = (starRingEnd ℂ) (φ x) := by
    have h1 : φ x * (starRingEnd ℂ) (φ x) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
      norm_num
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h1) (hx.trans h1.symm)
  have hcos : Real.cos (θ x) = (φ x).re := by
    have := congrArg Complex.re hc
    simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] using this
  have hsin : Real.sin (θ x) = -(φ x).im := by
    have := congrArg Complex.im hc
    simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] using this
  have hsq : (φ x).re * (φ x).re + (φ x).im * (φ x).im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hn, one_pow]
  rw [hfun, mfderiv_comp x (g := K) (f := fun y => (φ y, θ y))
    hKd.differentiableAt.mdifferentiableAt
    ((hp x).mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  show fderiv ℝ K (φ x, θ x)
    (show ℂ × ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℝ) (fun y => (φ y, θ y)) x v) = _
  rw [mfderiv_pair_apply ((hφ x).mdifferentiableAt (by simp))
    ((hθ x).mdifferentiableAt (by simp)), show fderiv ℝ K (φ x, θ x) = _ from hKd.fderiv]
  set a := (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) φ x v)
  set b := (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ x v)
  show (φ x).im * (-Real.sin (θ x) * b) + Real.cos (θ x) * a.im +
    ((φ x).re * (Real.cos (θ x) * b) + Real.sin (θ x) * a.re) = _
  rw [hcos, hsin]
  linear_combination b * hsq

/-- The step of width `w` is a profile for one copy. -/
theorem isProfile_step {w δ : ℝ} (hw : 0 < w) (hwδ : w ≤ δ) :
    IsProfile δ 1 fun s => Real.smoothTransition (s / w) :=
  ⟨Real.smoothTransition.contDiff.comp (contDiff_id.div_const w),
    monotone_smoothTransition_div hw,
    fun s hs => Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg hs hw.le),
    fun s hs => by
      rw [Nat.cast_one]
      exact Real.smoothTransition.one_of_one_le ((le_div_iff₀ hw).2 (by linarith))⟩

/-- The mirrored step of width `w`, moved up by the band, is a profile for one copy. -/
theorem isProfile_mirrorStep {w δ : ℝ} (hw : 0 < w) (hwδ : w ≤ δ) :
    IsProfile δ 1 fun s => 1 - Real.smoothTransition ((δ - s) / w) :=
  ⟨contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub contDiff_id).div_const w)),
    fun _ _ hst => sub_le_sub_left (monotone_smoothTransition_div hw (by linarith)) _,
    fun s hs => by
      rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ hw).2 (by linarith)), sub_self],
    fun s hs => by
      rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le), Nat.cast_one, sub_zero]⟩

namespace Piece

variable {P : Piece N} {φ : N → ℂ}

/-- The turned map near the edge. -/
def shiftedMap (P : Piece N) (φ : N → ℂ) (o : N → ℝ) (w : ℝ) (x : N) : ℂ :=
  φ x * (Circle.exp (2 * π * sideProfile (o x) w (P.sign x) (P.height x)) : ℂ)

variable {o : N → ℝ}

omit [IsManifold (𝓡 3) ∞ N] in
theorem contMDiff_shiftAngle (P : Piece N) (ho : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ o) {w : ℝ}
    (hw : 0 < w) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => 2 * π * sideProfile (o x) w (P.sign x) (P.height x) :=
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => 2 * π * sideProfile p.1 w p.2.1 p.2.2 :=
    contDiff_const.mul (contDiff_sideProfile hw)
  ContMDiff.comp (g := fun p : ℝ × ℝ × ℝ => 2 * π * sideProfile p.1 w p.2.1 p.2.2)
    (f := fun x => (o x, P.sign x, P.height x)) h.contMDiff
    (ho.prodMk_space (P.contMDiff_sign.prodMk_space P.isCompactSide.contMDiff))

/-- The turn changes along a curve on a level of the height by the slope of the profile. -/
private theorem hasDerivAt_shiftProfile_comp {w : ℝ} (hw : 0 < w) {p q : ℝ → ℝ} {p' t : ℝ}
    (hp : HasDerivAt p p' t) (hq : HasDerivAt q 0 t) :
    HasDerivAt (fun r => shiftProfile w (p r) (q r))
      (deriv (fun s => shiftProfile w s (q t)) (p t) * p') t := by
  have hB : DifferentiableAt ℝ (fun z : ℝ × ℝ => shiftProfile w z.1 z.2) (p t, q t) :=
    (contDiff_shiftProfile hw).differentiable (by simp) _
  have hline : HasDerivAt (fun s : ℝ => (s, q t)) ((1 : ℝ), (0 : ℝ)) (p t) :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have hval : deriv (fun s => shiftProfile w s (q t)) (p t) =
      fderiv ℝ (fun z : ℝ × ℝ => shiftProfile w z.1 z.2) (p t, q t) ((1 : ℝ), (0 : ℝ)) :=
    ((hB.hasFDerivAt.comp_hasDerivAt (f := fun s => (s, q t)) (p t) hline :) :
      HasDerivAt (fun s => shiftProfile w s (q t)) _ (p t)).deriv
  refine (hB.hasFDerivAt.comp_hasDerivAt t (hp.prodMk hq)).congr_deriv ?_
  rw [show ((p', (0 : ℝ)) : ℝ × ℝ) = p' • ((1 : ℝ), (0 : ℝ)) by simp, map_smul, ← hval,
    smul_eq_mul, mul_comm]

/-- Along a vector keeping the height the turn changes by the slope of the profile and by the
change of the side. -/
theorem mfderiv_shiftAngle (P : Piece N) (ho : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ o) {w : ℝ} (hw : 0 < w)
    {x : N} {v : TangentSpace (𝓡 3) x}
    (hv : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x v = (0 : ℝ)) :
    (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ)
      (fun y => 2 * π * sideProfile (o y) w (P.sign y) (P.height y)) x v) =
      2 * π * (deriv (fun s => sideProfile (o x) w s (P.height x)) (P.sign x) *
          (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.sign x v) +
        (1 - shiftProfile w (-P.sign x) (P.height x) -
            shiftProfile w (P.sign x) (P.height x)) *
          (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) o x v)) := by
  obtain ⟨c, hc0, -, hc⟩ := exists_curve_hasDerivAt x v
  have hσ := hc _ ((P.contMDiff_sign x).mdifferentiableAt (by simp))
  have hside := hc _ ((ho x).mdifferentiableAt (by simp))
  have hh : HasDerivAt (P.height ∘ c) 0 0 :=
    (hc _ ((P.isCompactSide.contMDiff x).mdifferentiableAt (by simp))).congr_deriv hv
  have hA := hc _ ((contMDiff_shiftAngle P ho hw x).mdifferentiableAt (by simp))
  have h1 := hasDerivAt_shiftProfile_comp hw hσ hh
  have h2 := hasDerivAt_shiftProfile_comp hw hσ.neg hh
  have hsum : HasDerivAt
      ((fun y => 2 * π * sideProfile (o y) w (P.sign y) (P.height y)) ∘ c) _ 0 :=
    (((hside.const_sub 1).mul h1).add (hside.mul (h2.const_sub 1))).const_mul (2 * π)
  rw [hA.unique hsum, (hasDerivAt_sideProfile hw (o x) (P.sign x) (P.height x)).deriv]
  simp only [comp_apply, Pi.neg_apply, hc0]
  have key : ∀ s d D D' S S' : ℝ,
      2 * π * (-d * S + (1 - o x) * (D * s) + (d * (1 - S') + o x * -(D' * -s))) =
        2 * π * (((1 - o x) * D + o x * D') * s + (1 - S' - S) * d) := by
    intros
    ring
  exact key _ _ _ _ _ _

/-- A turn that carries a point off one back to one is not near a whole number. -/
theorem mem_Icc_of_mul_exp_eq_one {z : ℂ} {B c : ℝ} (hz : ‖z‖ = 1) (hB : B ∈ Icc (0 : ℝ) 1)
    (hc : 2 * π * c ≤ ‖z - 1‖) (h : z * (Circle.exp (2 * π * B) : ℂ) = 1) :
    B ∈ Icc c (1 - c) := by
  have hle : ∀ t : ℝ, (Circle.exp t : ℂ) = (Circle.exp (2 * π * B) : ℂ) → ‖z - 1‖ ≤ |t| :=
    fun t ht => by
      have h2 : ‖z - 1‖ = ‖(Circle.exp t : ℂ) - 1‖ := by
        have : z - 1 = -(z * ((Circle.exp t : ℂ) - 1)) := by rw [mul_sub, ht, h, mul_one]; ring
        rw [this, norm_neg, norm_mul, hz, one_mul]
      rw [h2, Circle.coe_exp, mul_comm, ← Real.norm_eq_abs]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le
  have h0 := hle _ rfl
  have h1 := hle (2 * π * B - 2 * π) (by rw [Circle.exp_sub_two_pi])
  rw [abs_of_nonneg (by nlinarith [hB.1, Real.pi_pos])] at h0
  rw [abs_of_nonpos (by nlinarith [hB.2, Real.pi_pos])] at h1
  constructor <;> nlinarith [Real.pi_pos]

/-- Near each point of the edge the turned map takes the value one transversally to the levels of
the height. -/
private theorem exists_shift_regular_near (hφ : P.IsSheet φ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hoc : P.IsSideChoice δ o) {x₀ : N} (hx₀ : P.height x₀ = 0) :
    ∃ η > (0 : ℝ), ∀ᶠ x in 𝓝 x₀, ∀ w ∈ Ioc 0 η, P.height x ∈ Icc 0 η →
      P.shiftedMap φ o w x = 1 → ∃ v : TangentSpace (𝓡 3) x,
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x v = (0 : ℝ) ∧
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (P.shiftedMap φ o w y).im) x v ≠ (0 : ℝ) := by
  have hh := P.isCompactSide.contMDiff
  have hσ := P.contMDiff_sign
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im :=
    Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff
  have hre : ∀ (x : N) (v : TangentSpace (𝓡 3) x), (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) φ x v).im =
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x v) := fun x v => by
    rw [show (fun y => (φ y).im) = Complex.imCLM ∘ φ from rfl,
      mfderiv_comp x Complex.imCLM.differentiableAt.mdifferentiableAt
        ((hφ.contMDiff x).mdifferentiableAt (by simp)), ContinuousLinearMap.mfderiv_eq]
    rfl
  -- the speed at which a field turns the value
  set turn : ((y : N) → TangentSpace (𝓡 3) y) → N → ℝ := fun Y y =>
    (φ y).re * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) φ y (Y y)).im -
      (φ y).im * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) φ y (Y y)).re with hturn
  have hcont : ∀ {Y : (y : N) → TangentSpace (𝓡 3) y} {U : Set N}, IsOpen U → x₀ ∈ U →
      ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fun y ↦ (⟨y, Y y⟩ : TangentBundle (𝓡 3) N)) U →
      ContinuousAt (turn Y) x₀ := by
    intro Y U hU hxU hY
    have hc := (continuousOn_mfderiv_apply hU hφ.contMDiff.contMDiffOn hY).continuousAt
      (hU.mem_nhds hxU)
    have hc0 : ContinuousAt φ x₀ := hφ.contMDiff.continuous.continuousAt
    exact ((Complex.continuous_re.continuousAt.comp hc0).mul
      (Complex.continuous_im.continuousAt.comp hc)).sub
      ((Complex.continuous_im.continuousAt.comp hc0).mul
        (Complex.continuous_re.continuousAt.comp hc))
  -- along a field keeping the height the derivative is the turn plus the slope
  have hder : ∀ {w : ℝ}, 0 < w → ∀ {x : N}, 0 ≤ P.height x → P.shiftedMap φ o w x = 1 →
      ∀ {Y : (y : N) → TangentSpace (𝓡 3) y},
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x (Y x) = (0 : ℝ) →
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (P.shiftedMap φ o w y).im) x (Y x)) = turn Y x +
        2 * π * (deriv (fun s => sideProfile (o x) w s (P.height x)) (P.sign x) *
            (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.sign x (Y x)) +
          (1 - shiftProfile w (-P.sign x) (P.height x) -
              shiftProfile w (P.sign x) (P.height x)) *
            (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) o x (Y x))) := by
    intro w hw x hx h1 Y hY
    rw [← mfderiv_shiftAngle P hoc.contMDiff hw hY]
    exact mfderiv_im_mul_exp hφ.contMDiff (contMDiff_shiftAngle P hoc.contMDiff hw)
      (hφ.norm_eq_one x hx) h1 _
  -- near a suture the side is constant
  have hside : P.sign x₀ = 0 → ∀ᶠ x in 𝓝 x₀, (o x = 0 ∨ o x = 1) ∧
      ∀ v, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) o x v) = 0 := fun hs0 => by
    rcases hoc.eventually_eq x₀ hx₀ (by rw [hs0, abs_zero]; exact hδ) with h | h
    all_goals
      filter_upwards [h, eventually_eventually_nhds.2 h] with x hxo hev
      refine ⟨by simp [hxo], fun v => ?_⟩
      have hm := EventuallyEq.mfderiv_eq (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ)) hev
      rw [hm, mfderiv_const]
      rfl
  have hsplit : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : N → ℝ} {g : N → V},
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ g → ∀ (x : N)
      (v : TangentSpace (𝓡 3) x) (a : ℝ) (b : V),
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ × V) (fun y => (f y, g y)) x v = (a, b) →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x v = a ∧ mfderiv (𝓡 3) 𝓘(ℝ, V) g x v = b := by
    intro V _ _ f g hf hg x v a b h
    have := (mfderiv_pair_apply ((hf x).mdifferentiableAt (by simp))
      ((hg x).mdifferentiableAt (by simp)) v).symm.trans h
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  by_cases hone : φ x₀ = 1
  · by_cases hs0 : P.sign x₀ = 0
    · -- at the rim on the sutures
      obtain ⟨U, Y, hU, hxU, -, hY, hYv⟩ := exists_local_field_mfderiv_eq isOpen_univ
        (hh.prodMk_space (hσ.prodMk_space him)).contMDiffOn (mem_univ x₀)
        (hφ.transverse_sutures x₀ hx₀ hs0 hone) ((0 : ℝ), (0 : ℝ), (1 : ℝ))
      have hYs : ∀ y ∈ U, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height y (Y y) = (0 : ℝ) ∧
          mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.sign y (Y y) = (0 : ℝ) ∧
          mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (φ z).im) y (Y y) = (1 : ℝ) := fun y hy =>
        have ⟨h1, h2⟩ := hsplit hh (hσ.prodMk_space him) y _ _ _ (hYv y hy)
        ⟨h1, hsplit hσ him y _ _ _ h2⟩
      have h0 : turn Y x₀ = 1 := by
        simp only [hturn, hone, Complex.one_re, Complex.one_im, zero_mul, sub_zero,
          hre x₀ (Y x₀)]
        exact (one_mul _).trans (hYs x₀ hxU).2.2
      refine ⟨1, one_pos, ?_⟩
      filter_upwards [hU.mem_nhds hxU, hside hs0,
        (hcont hU hxU hY).eventually_ne (show turn Y x₀ ≠ (0 : ℝ) by rw [h0]; exact one_ne_zero)]
        with x hxU' hox hne w hw hhx h1
      obtain ⟨ha, hb, -⟩ := hYs x hxU'
      refine ⟨Y x, ha, fun h => hne ?_⟩
      have := (hder hw.1 hhx.1 h1 ha).symm.trans h
      rw [show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.sign x (Y x)) = 0 from hb, hox.2 (Y x),
        mul_zero, mul_zero, add_zero, mul_zero, add_zero] at this
      exact this
    · -- at the rim off the sutures
      obtain ⟨U, Y, hU, hxU, -, hY, hYv⟩ := exists_local_field_mfderiv_eq isOpen_univ
        (hh.prodMk_space him).contMDiffOn (mem_univ x₀) (hφ.transverse x₀ hx₀ hone)
        ((0 : ℝ), (1 : ℝ))
      have hYs := fun y (hy : y ∈ U) => hsplit hh him y _ _ _ (hYv y hy)
      have h0 : turn Y x₀ = 1 := by
        simp only [hturn, hone, Complex.one_re, Complex.one_im, zero_mul, sub_zero,
          hre x₀ (Y x₀)]
        exact (one_mul _).trans (hYs x₀ hxU).2
      set σ₀ := |P.sign x₀| / 2
      have hσ₀ : 0 < σ₀ := half_pos (abs_pos.2 hs0)
      have hcs := (continuousOn_mfderiv_apply hU hσ.contMDiffOn hY).continuousAt (hU.mem_nhds hxU)
      have hco := (continuousOn_mfderiv_apply hU hoc.contMDiff.contMDiffOn hY).continuousAt
        (hU.mem_nhds hxU)
      set K := |(show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.sign x₀ (Y x₀))| + 1
      set K' := |(show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) o x₀ (Y x₀))| + 1
      have hK : 0 < K := by positivity
      have hK' : 0 < K' := by positivity
      set L := K / σ₀ ^ 2 + K' / σ₀ with hL
      refine ⟨min σ₀ (1 / (4 * π * L)), lt_min hσ₀ (by positivity), ?_⟩
      filter_upwards [hU.mem_nhds hxU,
        (hcont hU hxU hY).eventually
          (lt_mem_nhds (show (1 / 2 : ℝ) < turn Y x₀ by rw [h0]; norm_num)),
        hcs.abs.eventually (gt_mem_nhds (show |(show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.sign x₀
          (Y x₀))| < K by linarith)),
        hco.abs.eventually (gt_mem_nhds (show |(show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) o x₀
          (Y x₀))| < K' by linarith)),
        (hσ.continuous.abs.continuousAt (x := x₀)).eventually
          (lt_mem_nhds (half_lt_self (abs_pos.2 hs0)))]
        with x hxU' ht hsY hoY hsx w hw hhx h1
      have ha := (hYs x hxU').1
      refine ⟨Y x, ha, fun h => ?_⟩
      have heq := (hder hw.1 hhx.1 h1 ha).symm.trans h
      have hwσ := hw.2.trans (min_le_left _ _)
      have key : ∀ T a b p q : ℝ, 1 / 2 < T → |a| ≤ P.height x / σ₀ ^ 2 → |p| < K →
          |b| ≤ P.height x / σ₀ → |q| < K' → 0 < T + 2 * π * (a * p + b * q) := by
        intro T a b p q hT ha hp hb hq
        have h1 : |a * p + b * q| ≤ P.height x / σ₀ ^ 2 * K + P.height x / σ₀ * K' :=
          (abs_add_le _ _).trans (add_le_add
            ((abs_mul a p).trans_le (mul_le_mul ha hp.le (abs_nonneg _) ((abs_nonneg a).trans ha)))
            ((abs_mul b q).trans_le (mul_le_mul hb hq.le (abs_nonneg _) ((abs_nonneg b).trans hb))))
        have h2 : P.height x / σ₀ ^ 2 * K + P.height x / σ₀ * K' = P.height x * L := by
          rw [hL]; ring
        have h3 : P.height x * L ≤ 1 / (4 * π) := by
          have := mul_le_mul_of_nonneg_right (hhx.2.trans (min_le_right _ _))
            (show 0 ≤ L by positivity)
          rwa [div_mul_eq_mul_div, one_mul, mul_comm (4 * π) L, ← div_div,
            div_self (by positivity : L ≠ 0)] at this
        have h4 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le ((h1.trans_eq h2).trans h3))
          (show (0 : ℝ) ≤ 2 * π by positivity)
        have h5 : 2 * π * (-(1 / (4 * π))) = -(1 / 2) := by field_simp; ring
        rw [h5] at h4
        linarith
      exact (key _ _ _ _ _ ht
        (abs_deriv_sideProfile_le hσ₀ hw.1 hwσ hhx.1 hsx.le (hoc.mem_Icc x)) hsY
        (abs_one_sub_shiftProfile_sub_le hσ₀ hw.1 hwσ hhx.1 hsx.le) hoY).ne' heq
  · have hd0 : 0 < ‖φ x₀ - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hone)
    set c := ‖φ x₀ - 1‖ / (4 * π) with hcdef
    have hc : 0 < c := by positivity
    have hfar : ∀ᶠ x in 𝓝 x₀, 2 * π * c < ‖φ x - 1‖ :=
      ((hφ.contMDiff.continuous.sub continuous_const).norm.continuousAt (x := x₀)).eventually
        (lt_mem_nhds (show 2 * π * c < ‖φ x₀ - 1‖ by rw [hcdef]; field_simp; linarith))
    have hmid : ∀ x, 0 ≤ P.height x → ∀ w, 2 * π * c ≤ ‖φ x - 1‖ → P.shiftedMap φ o w x = 1 →
        sideProfile (o x) w (P.sign x) (P.height x) ∈ Icc c (1 - c) := fun x hx w hcx h1 =>
      mem_Icc_of_mul_exp_eq_one (hφ.norm_eq_one x hx)
        (sideProfile_mem_Icc (hoc.mem_Icc x) _ _ _) hcx h1
    by_cases hs0 : P.sign x₀ = 0
    · -- on the sutures, off the sheet
      obtain ⟨U, Y, hU, hxU, -, hY, hYv⟩ := exists_local_field_mfderiv_eq isOpen_univ
        (hh.prodMk_space hσ).contMDiffOn (mem_univ x₀)
        (P.transverse x₀ hx₀ (by rw [hs0, abs_zero]; exact zero_le_one)) ((0 : ℝ), (1 : ℝ))
      have hYs := fun y (hy : y ∈ U) => hsplit hh hσ y _ _ _ (hYv y hy)
      obtain ⟨η, hη, hsteep⟩ := exists_le_deriv_sideProfile hc (|turn Y x₀| + 1)
      refine ⟨η, hη, ?_⟩
      filter_upwards [hU.mem_nhds hxU, hside hs0, hfar,
        ((hcont hU hxU hY).abs).eventually (gt_mem_nhds (lt_add_one _))]
        with x hxU' hox hcx htx w hw hhx h1
      have ha := (hYs x hxU').1
      refine ⟨Y x, ha, fun h => ?_⟩
      have heq := (hder hw.1 hhx.1 h1 ha).symm.trans h
      rw [show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.sign x (Y x)) = 1 from (hYs x hxU').2,
        hox.2 (Y x), mul_one, mul_zero, add_zero] at heq
      have hM := hsteep _ hox.1 w hw _ hhx _ (hmid x hhx.1 w hcx.le h1)
      have hπ : (1 : ℝ) ≤ 2 * π := by linarith [Real.two_le_pi]
      have h2 : deriv (fun s => sideProfile (o x) w s (P.height x)) (P.sign x) ≤
          2 * π * deriv (fun s => sideProfile (o x) w s (P.height x)) (P.sign x) :=
        le_mul_of_one_le_left (le_trans (by positivity) hM) hπ
      linarith [neg_abs_le (turn Y x)]
    · -- off the sheet and the sutures nothing is carried to one
      set σ₀ := |P.sign x₀| / 2
      have hσ₀ : 0 < σ₀ := half_pos (abs_pos.2 hs0)
      refine ⟨min σ₀ (c * σ₀ / 2), lt_min hσ₀ (by positivity), ?_⟩
      filter_upwards [hfar, (P.contMDiff_sign.continuous.abs.continuousAt (x := x₀)).eventually
        (lt_mem_nhds (half_lt_self (abs_pos.2 hs0)))] with x hcx hsx w hw hhx h1
      obtain ⟨hB0, hB1⟩ := hmid x hhx.1 w hcx.le h1
      have hle : P.height x / σ₀ ≤ c / 2 := by
        rw [div_le_iff₀ hσ₀]
        linarith [hhx.2.trans (min_le_right _ _)]
      rcases sideProfile_near_whole hσ₀ hw.1 (hw.2.trans (min_le_left _ _)) hhx.1 (le_of_lt hsx)
        (hoc.mem_Icc x) with h | h <;> exfalso <;> linarith

/-- Below some height the map turned by a profile of small scale takes the value one transversally
to the levels of the height. -/
theorem IsSheet.exists_shift_regular [T2Space N] (hφ : P.IsSheet φ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hoc : P.IsSideChoice δ o) :
    ∃ η > (0 : ℝ), ∀ w ∈ Ioc 0 η, ∀ x, P.height x ∈ Icc 0 η → P.shiftedMap φ o w x = 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (P.height y, (P.shiftedMap φ o w y).im)) x) := by
  choose! η hη hnear using fun x (hx : x ∈ P.edge) => exists_shift_regular_near hφ hδ hoc hx
  obtain ⟨s, hs, hcover⟩ := P.isCompact_edge.elim_nhds_subcover
    (fun x => interior {y | ∀ w ∈ Ioc 0 (η x), P.height y ∈ Icc 0 (η x) →
      P.shiftedMap φ o w y = 1 → ∃ v : TangentSpace (𝓡 3) y,
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height y v = (0 : ℝ) ∧
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (P.shiftedMap φ o w z).im) y v ≠ (0 : ℝ)})
    fun x hx => isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 (hnear x hx))
  set R := interior {y | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height y ≠ 0} with hR
  have hcoverR : P.edge ⊆ R := fun y hy => mem_interior_iff_mem_nhds.2
    (eventually_mfderiv_ne_zero P.isCompactSide.contMDiff (P.isCompactSide.regular y hy))
  set W := ⋃ x ∈ s, interior {y | ∀ w ∈ Ioc 0 (η x), P.height y ∈ Icc 0 (η x) →
      P.shiftedMap φ o w y = 1 → ∃ v : TangentSpace (𝓡 3) y,
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height y v = (0 : ℝ) ∧
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (P.shiftedMap φ o w z).im) y v ≠ (0 : ℝ)} with hW
  obtain ⟨η₁, hη₁, hlow⟩ : ∃ η₁ > (0 : ℝ), ∀ y ∈ P.side, P.height y ≤ η₁ → y ∈ W ∩ R := by
    rcases (P.side \ (W ∩ R)).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun y hy _ => sdiff_eq_empty.1 he hy⟩
    obtain ⟨y₀, hy₀, hmin⟩ := (P.isCompact_side.diff
      ((isOpen_biUnion fun _ _ => isOpen_interior).inter isOpen_interior))
      |>.exists_isMinOn hne P.continuous_height.continuousOn
    have hpos : 0 < P.height y₀ :=
      lt_of_le_of_ne hy₀.1 fun h => hy₀.2 ⟨hcover h.symm, hcoverR h.symm⟩
    refine ⟨P.height y₀ / 2, half_pos hpos, fun y hy hle => ?_⟩
    by_contra hno
    linarith [show P.height y₀ ≤ P.height y from hmin ⟨hy, hno⟩]
  obtain ⟨η₀, hη₀, hη₀le, hle⟩ : ∃ η₀ > (0 : ℝ), η₀ ≤ η₁ ∧ ∀ i ∈ s, η₀ ≤ η i := by
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨η₁, hη₁, le_rfl, fun i hi => absurd hi (Finset.notMem_empty i)⟩
    exact ⟨min η₁ (s.inf' hne η),
      lt_min hη₁ ((Finset.lt_inf'_iff hne).2 fun i hi => hη i (hs i hi)),
      min_le_left _ _, fun i hi => (min_le_right _ _).trans (Finset.inf'_le _ hi)⟩
  refine ⟨η₀, hη₀, fun w hw x hx h1 => ?_⟩
  obtain ⟨hxW, hxR⟩ := hlow x hx.1 (hx.2.trans hη₀le)
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hxW
  obtain ⟨v, hv, hne⟩ := interior_subset hxi w ⟨hw.1, hw.2.trans (hle i hi)⟩
    ⟨hx.1, hx.2.trans (hle i hi)⟩ h1
  have hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (P.shiftedMap φ o w y).im :=
    contMDiff_im_mul_exp hφ.contMDiff (contMDiff_shiftAngle P hoc.contMDiff hw.1)
  exact surjective_mfderiv_pair ((P.isCompactSide.contMDiff x).mdifferentiableAt (by simp))
    ((hψ x).mdifferentiableAt (by simp)) (interior_subset hxR) hv hne

omit [IsManifold (𝓡 3) ∞ N] in
/-- On the sutures the turned map is the map. -/
theorem shiftedMap_eq_of_mem_sutures {δ : ℝ} (hδ : 0 ≤ δ) (ho : P.IsSideChoice δ o) {w : ℝ}
    (hw : 0 < w) {x : N} (hx : x ∈ P.sutures) : P.shiftedMap φ o w x = φ x := by
  rw [shiftedMap, hx.2, hx.1, sideProfile_zero hw (half_pos hw).le]
  rcases ho.eq_zero_or_one hx.1 (by rw [hx.2, abs_zero]; exact hδ) with h | h <;> simp [h]

/-- At the sutures the turn is flat, so the turned map is transversal to them where the map is. -/
theorem IsSheet.surjective_sutures_shiftedMap (hφ : P.IsSheet φ) {δ : ℝ} (hδ : 0 ≤ δ)
    (ho : P.IsSideChoice δ o) {w : ℝ} (hw : 0 < w) {x : N} (hx : P.height x = 0)
    (hs : P.sign x = 0) (h1 : P.shiftedMap φ o w x = 1) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun y => (P.height y, P.sign y, (P.shiftedMap φ o w y).im)) x) := by
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (P.shiftedMap φ o w y).im :=
    contMDiff_im_mul_exp hφ.contMDiff (contMDiff_shiftAngle P ho.contMDiff hw)
  have hφ1 : φ x = 1 := (shiftedMap_eq_of_mem_sutures hδ ho hw ⟨hx, hs⟩).symm.trans h1
  have hsame : ∀ v : TangentSpace (𝓡 3) x,
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (P.shiftedMap φ o w y).im) x v) =
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x v) := fun v => by
    obtain ⟨c, hc0, hcc, hc⟩ := exists_curve_hasDerivAt x v
    have hre := hc (fun y => (φ y).re)
      ((Complex.reCLM.contDiff.contMDiff.comp hφ.contMDiff x).mdifferentiableAt (by simp))
    have hi := hc (fun y => (φ y).im)
      ((Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff x).mdifferentiableAt (by simp))
    have hσ := hc _ ((P.contMDiff_sign x).mdifferentiableAt (by simp))
    have hs1 := (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    -- the side is constant near the point, and on both sides the step is flat at the sutures
    obtain ⟨o₀, ho₀, hoev⟩ : ∃ o₀ : ℝ, (o₀ = 0 ∨ o₀ = 1) ∧ ∀ᶠ y in 𝓝 x, o y = o₀ :=
      (ho.eventually_eq x hx (by rw [hs, abs_zero]; exact hδ)).elim
        (fun h => ⟨0, .inl rfl, h⟩) fun h => ⟨1, .inr rfl, h⟩
    have hb := ((((hs1 _).hasDerivAt.comp (0 : ℝ) (hσ.div_const w)).const_mul (1 - o₀)).add
      ((((hs1 _).hasDerivAt.comp (0 : ℝ) (hσ.neg.div_const w)).const_sub 1).const_mul
        o₀)).const_mul (2 * π)
    have hmain := (hi.mul hb.cos).add (hre.mul hb.sin)
    have hev : (fun y => (P.shiftedMap φ o w y).im) ∘ c =ᶠ[𝓝 0] fun t =>
        (φ (c t)).im * Real.cos (2 * π * ((1 - o₀) * Real.smoothTransition (P.sign (c t) / w) +
            o₀ * (1 - Real.smoothTransition (-P.sign (c t) / w)))) +
          (φ (c t)).re * Real.sin (2 * π * ((1 - o₀) *
              Real.smoothTransition (P.sign (c t) / w) +
            o₀ * (1 - Real.smoothTransition (-P.sign (c t) / w)))) := by
      have : ∀ᶠ y in 𝓝 (c 0), P.height y < w / 2 ∧ o y = o₀ := by
        rw [hc0]
        exact (P.continuous_height.continuousAt.eventually
          (gt_mem_nhds (hx ▸ half_pos hw))).and hoev
      refine (hcc.eventually this).mono fun t ht => ?_
      rw [comp_apply, shiftedMap, sideProfile_of_le hw ht.1.le, ht.2]
      rw [Complex.mul_im, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
      ring
    have hnew : HasDerivAt ((fun y => (P.shiftedMap φ o w y).im) ∘ c) _ 0 :=
      hmain.congr_of_eventuallyEq hev
    rw [(hc _ ((him x).mdifferentiableAt (by simp))).unique hnew]
    have hd0 : deriv Real.smoothTransition 0 = 0 :=
      IsLocalMin.deriv_eq_zero (Eventually.of_forall fun s => by
        rw [Real.smoothTransition.zero]
        exact Real.smoothTransition.nonneg s)
    simp only [comp_apply, Pi.neg_apply, Pi.add_apply, hc0, hs, neg_zero, zero_div,
      Real.smoothTransition.zero,
      hd0, hφ1, Complex.one_re, Complex.one_im]
    rcases ho₀ with h | h
    all_goals
      simp only [h, sub_zero, sub_self, mul_zero, mul_one, add_zero, zero_add, Real.cos_zero,
        Real.sin_zero, Real.cos_two_pi, Real.sin_two_pi, zero_mul, neg_zero]
      exact (fun p q => by ring : ∀ p q : ℝ, p * 1 + q * 0 = p) _ _
  intro z
  obtain ⟨v, hv⟩ := hφ.transverse_sutures x hx hs hφ1 z
  refine ⟨v, ?_⟩
  have hσd := (P.contMDiff_sign x).mdifferentiableAt (n := ∞) (by simp)
  have hhd := (P.isCompactSide.contMDiff x).mdifferentiableAt (n := ∞) (by simp)
  have hid : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x :=
    (Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff x).mdifferentiableAt (by simp)
  have e1 := mfderiv_pair_apply hhd
    (hσd.prodMk_space ((him x).mdifferentiableAt (by simp))) v
  have e2 := mfderiv_pair_apply hσd ((him x).mdifferentiableAt (by simp)) v
  have e3 := mfderiv_pair_apply hhd (hσd.prodMk_space hid) v
  have e4 := mfderiv_pair_apply hσd hid v
  refine e1.trans (Eq.trans ?_ (e3.symm.trans hv))
  exact congrArg (Prod.mk _) ((e2.trans (congrArg (Prod.mk _) (hsame v))).trans e4.symm)

end Piece

end Canon.Sutured

end
