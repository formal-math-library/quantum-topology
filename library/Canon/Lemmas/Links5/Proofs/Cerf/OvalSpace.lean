/-
The level of a born pair of handles about the oval.
-/
import Canon.Lemmas.CassonGordon.BranchedCover.DefiningFunction
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.OneTwo.Exchange

/-!
# The level about the oval of a born pair

After the birth of a 1-handle and a 2-handle the level is `q₀³ / 3 - q₀ - q₁² + q₂² + q₃² = 0` in
coordinates.  Its part with `q₀ < 1` and a short `(q₂, q₃)` is a solid torus about an oval, with an
angle and the normal coordinate `q₂ + i q₃`.

## Main definitions

* `Links5.Cerf.ovalSpace`: the solid torus.

## Main results

* `Links5.Cerf.eq_ovalSpace`: it is a part of the level.
* `Links5.Cerf.exists_oval_angle`: maps into this part have an angle.
-/

open Set Filter Function HandleCalculus Kirby Kirby.Straightening
open scoped ContDiff Topology Real

noncomputable section

namespace Links5.Cerf

/-- The point of the born level over an angle about the oval and a normal coordinate. -/
def ovalSpace (x : ℝ × ℂ) : EuclideanSpace ℝ (Fin 4) :=
  join (-1 + ovalRad x.1 (‖x.2‖ ^ 2) • Complex.exp (x.1 * Complex.I)) x.2

variable {x y : ℝ × ℂ}

/-- The normal coordinate. -/
@[simp]
theorem secondCoord_ovalSpace (x : ℝ × ℂ) : secondCoord (ovalSpace x) = x.2 := secondCoord_join _ _

/-- The position over the plane of the oval. -/
theorem firstCoord_ovalSpace_add_one (x : ℝ × ℂ) :
    firstCoord (ovalSpace x) + 1 = ovalRad x.1 (‖x.2‖ ^ 2) • Complex.exp (x.1 * Complex.I) := by
  rw [ovalSpace, firstCoord_join]
  exact add_comm _ _ |>.trans (add_neg_cancel_left _ _)

/-- The solid torus lies in the level, near the oval. -/
theorem ovalSpace_spec (hx : ‖x.2‖ ^ 2 < 1 / 8) :
    ovalQ (firstCoord (ovalSpace x) + 1) = ‖x.2‖ ^ 2 ∧ ‖ovalSpace x‖ < 4 ∧
      ovalSpace x 0 < 1 / 2 ∧ 0 < ovalRad x.1 (‖x.2‖ ^ 2) := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := ovalRad_spec x.1 (Q := ‖x.2‖ ^ 2) (by nlinarith [sq_nonneg ‖x.2‖]) hx
  have hn : ‖firstCoord (ovalSpace x) + 1‖ < 5 / 4 := by
    rw [firstCoord_ovalSpace_add_one, norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_of_nonneg (by linarith)]
    exact h2
  have hf : ‖firstCoord (ovalSpace x)‖ < 9 / 4 := by
    have := norm_sub_le (firstCoord (ovalSpace x) + 1) 1
    rw [add_sub_cancel_right, norm_one] at this
    linarith
  refine ⟨by rw [firstCoord_ovalSpace_add_one, h3], ?_, ?_, by linarith⟩
  · have := Kirby.Straightening.norm_sq_eq (ovalSpace x)
    rw [secondCoord_ovalSpace] at this
    nlinarith [norm_nonneg (ovalSpace x), norm_nonneg (firstCoord (ovalSpace x))]
  · have := (Complex.re_le_norm (firstCoord (ovalSpace x) + 1)).trans_lt hn
    simp only [Complex.add_re, Complex.one_re, firstCoord] at this
    linarith

/-- The solid torus is smooth. -/
theorem contDiffAt_ovalSpace (hx : ‖x.2‖ ^ 2 < 1 / 8) : ContDiffAt ℝ ∞ ovalSpace x := by
  have hρ : ContDiffAt ℝ ∞ (fun x : ℝ × ℂ => ovalRad x.1 (‖x.2‖ ^ 2)) x :=
    ContDiffAt.comp (g := fun v : ℝ × ℝ => ovalRad v.1 v.2)
      (f := fun x : ℝ × ℂ => (x.1, ‖x.2‖ ^ 2)) x
      (contDiffAt_ovalRad (show -(1 / 8) < ‖x.2‖ ^ 2 by nlinarith [sq_nonneg ‖x.2‖]) hx)
      (contDiff_fst.prodMk ((contDiff_norm_sq ℝ).comp contDiff_snd)).contDiffAt
  exact contDiff_join.contDiffAt.comp x ((contDiffAt_const.add (hρ.smul
    (((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).cexp).contDiffAt)).prodMk
      contDiffAt_snd)

/-- The solid torus determines the direction of the angle and the normal coordinate. -/
theorem ovalSpace_eq_imp (hx : ‖x.2‖ ^ 2 < 1 / 8) (h : ovalSpace x = ovalSpace y) :
    Circle.exp x.1 = Circle.exp y.1 ∧ x.2 = y.2 := by
  have h2 : x.2 = y.2 := by
    rw [← secondCoord_ovalSpace x, h, secondCoord_ovalSpace]
  refine ⟨Subtype.ext ?_, h2⟩
  have h1 := firstCoord_ovalSpace_add_one x
  rw [h, firstCoord_ovalSpace_add_one] at h1
  have hρ := (ovalSpace_spec hx).2.2.2
  have hρ' := (ovalSpace_spec (x := y) (h2 ▸ hx)).2.2.2
  have h3 := congrArg (fun z : ℂ => ‖z‖) h1
  simp only [norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg hρ.le,
    Real.norm_of_nonneg hρ'.le] at h3
  rw [h3] at h1
  rw [Circle.coe_exp, Circle.coe_exp]
  exact (smul_right_injective ℂ hρ.ne' h1).symm

/-- The direction from the centre of the oval, and the normal coordinate. -/
def ovalCoord (q : EuclideanSpace ℝ (Fin 4)) : ℂ × ℂ :=
  (‖firstCoord q + 1‖⁻¹ • (firstCoord q + 1), secondCoord q)

/-- The coordinates of the solid torus. -/
theorem ovalCoord_ovalSpace (hx : ‖x.2‖ ^ 2 < 1 / 8) :
    ovalCoord (ovalSpace x) = (Complex.exp (x.1 * Complex.I), x.2) := by
  have hρ := (ovalSpace_spec hx).2.2.2
  rw [ovalCoord, firstCoord_ovalSpace_add_one, secondCoord_ovalSpace, norm_smul,
    Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg hρ.le, inv_smul_smul₀ hρ.ne']

/-- The solid torus is immersed. -/
theorem injective_fderiv_ovalSpace (hx : ‖x.2‖ ^ 2 < 1 / 8) :
    Injective (fderiv ℝ ovalSpace x) := by
  have hρ := (ovalSpace_spec hx).2.2.2
  have hne : firstCoord (ovalSpace x) + 1 ≠ 0 := by
    rw [firstCoord_ovalSpace_add_one]
    exact smul_ne_zero hρ.ne' (Complex.exp_ne_zero _)
  have h1 : ContDiffAt ℝ ∞ (fun q => firstCoord q + 1) (ovalSpace x) :=
    contDiff_firstCoord.contDiffAt.add contDiffAt_const
  have hc : DifferentiableAt ℝ ovalCoord (ovalSpace x) :=
    ((((h1.norm ℝ hne).inv (norm_ne_zero_iff.2 hne)).smul h1).prodMk
      contDiff_secondCoord.contDiffAt).differentiableAt (by simp)
  have hd := hc.hasFDerivAt.comp x
    ((contDiffAt_ovalSpace hx).differentiableAt (by simp)).hasFDerivAt
  have hev : (fun y : ℝ × ℂ => (Complex.exp (y.1 * Complex.I), y.2)) =ᶠ[𝓝 x]
      ovalCoord ∘ ovalSpace := by
    filter_upwards [(continuous_snd.norm.pow 2).continuousAt.eventually_lt_const hx] with y hy
    exact (ovalCoord_ovalSpace hy).symm
  have ha : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I))
      (Complex.exp (x.1 * Complex.I) * (1 * Complex.I)) x.1 :=
    (((hasDerivAt_id x.1).ofReal_comp).mul_const Complex.I).cexp
  have h' := (hd.congr_of_eventuallyEq hev).unique ((ha.hasFDerivAt.comp x hasFDerivAt_fst).prodMk
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ)))
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have e := congrArg (fun L : ℝ × ℂ →L[ℝ] ℂ × ℂ => L v) h'
  simp only [ContinuousLinearMap.comp_apply, hv, map_zero] at e
  refine Prod.ext ?_ (congrArg Prod.snd e).symm
  have e1 := (congrArg Prod.fst e).symm
  simpa [Complex.exp_ne_zero] using e1

/-- A point of the born level over the left side, with a short normal coordinate, lies in the solid
torus. -/
theorem eq_ovalSpace {q : EuclideanSpace ℝ (Fin 4)}
    (h : ovalQ (firstCoord q + 1) = ‖secondCoord q‖ ^ 2) (hq : q 0 < 1)
    (hs : ‖secondCoord q‖ ^ 2 < 1 / 8) : firstCoord q + 1 ≠ 0 ∧ ∀ θ : ℝ,
      Complex.exp (θ * Complex.I) = ‖firstCoord q + 1‖⁻¹ • (firstCoord q + 1) →
        q = ovalSpace (θ, secondCoord q) := by
  set v := firstCoord q + 1 with hv
  have hne : v ≠ 0 := fun e => by
    have := ovalQ_neg (v := v) (by rw [e, norm_zero]; norm_num)
    nlinarith [sq_nonneg ‖secondCoord q‖]
  have hre : v.re < 2 := by
    simp only [hv, Complex.add_re, Complex.one_re, firstCoord]
    linarith
  have hn2 : ‖v‖ < 2 := by
    have h2 : v.re ^ 3 ≤ 8 := by
      have h3 : 0 ≤ v.re ^ 2 + 2 * v.re + 4 := by nlinarith [sq_nonneg (v.re + 1)]
      nlinarith [mul_nonneg (sub_nonneg.2 hre.le) h3]
    have h3 : ‖v‖ ^ 2 - v.re ^ 3 / 3 - 2 / 3 < 1 / 8 := lt_of_eq_of_lt h hs
    nlinarith [norm_nonneg v]
  refine ⟨hne, fun θ hθ => ?_⟩
  have hpolar : ‖v‖ • Complex.exp (θ * Complex.I) = v := by
    rw [hθ, smul_inv_smul₀ (norm_ne_zero_iff.2 hne)]
  have hrad : ovalRad θ (‖secondCoord q‖ ^ 2) = ‖v‖ :=
    (eq_ovalRad (by nlinarith [sq_nonneg ‖secondCoord q‖]) hs (norm_pos_iff.2 hne) hn2
      (by rw [hpolar]; exact h)).symm
  refine ext_coords ?_ (by simp)
  rw [ovalSpace, firstCoord_join]
  simp only
  rw [hrad, hpolar, hv]
  abel

/-- **Periodic maps into the solid torus have an angle.** -/
theorem exists_oval_angle {q : ℝ × ℂ → EuclideanSpace ℝ (Fin 4)} (hq : ContDiff ℝ ∞ q)
    (hper : ∀ t w, q (t + 2 * π, w) = q (t, w))
    (h : ∀ p, ovalQ (firstCoord (q p) + 1) = ‖secondCoord (q p)‖ ^ 2) (hlt : ∀ p, q p 0 < 1)
    (hs : ∀ p, ‖secondCoord (q p)‖ ^ 2 < 1 / 8) :
    ∃ (θ : ℝ × ℂ → ℝ) (k : ℤ), ContDiff ℝ ∞ θ ∧
      (∀ t w, θ (t + 2 * π, w) = θ (t, w) + k * (2 * π)) ∧
      ∀ p, q p = ovalSpace (θ p, secondCoord (q p)) := by
  set v : ℝ × ℂ → ℂ := fun p => firstCoord (q p) + 1
  have hv : ∀ p, v p ≠ 0 := fun p => (eq_ovalSpace (h p) (hlt p) (hs p)).1
  have hvs : ContDiff ℝ ∞ v := (contDiff_firstCoord.comp hq).add contDiff_const
  let C : ℝ × ℂ → Circle := fun p => ⟨‖v p‖⁻¹ • v p, mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hv p))])⟩
  obtain ⟨θ, hθ, hθC⟩ := Circle.exists_contDiff_lift (c := C)
    (((hvs.norm ℝ hv).inv fun p => norm_ne_zero_iff.2 (hv p)).smul hvs)
  have hexp : ∀ x, Circle.exp (θ (x + (2 * π, 0))) = Circle.exp (θ x) := fun x => by
    have : q (x + (2 * π, 0)) = q x := by
      rw [← hper x.1 x.2]
      congr 1
      simp [Prod.ext_iff]
    rw [hθC, hθC]
    exact Subtype.ext (by simp only [C, v, this])
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (hexp 0)
  refine ⟨θ, k, hθ, fun t w => ?_, fun p => (eq_ovalSpace (h p) (hlt p) (hs p)).2 (θ p) ?_⟩
  · have h1 := Circle.lift_add_eq hθ.continuous hexp (t, w)
    simp only [zero_add, Prod.mk_add_mk, add_zero] at h1 hk
    rw [h1, hk]
    ring
  · rw [← Circle.coe_exp, hθC]

end Links5.Cerf
