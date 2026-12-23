/-
Averages of periodic functions over the tori about the core of the solid torus.
-/
import Canon.Lemmas.SeibergWitten.SolidTorus.Linearisation.Equations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Averages over the tori about the core

In the coordinates `(x, e^t cos a, e^t sin a)` the Laplacian is, up to a factor depending on `t`
only, the second derivative in `t` plus derivatives along the torus, which integrate to zero.  So
the average of a periodic subharmonic function over the tori is convex in `t`, and bounded at the
core, hence does not decrease: one which is nowhere negative and has small averages arbitrarily
far out is zero.  No decay at the points is asked.

## Main definitions

* `SeibergWitten.SolidTorus.torusPoint`: the coordinates.
* `SeibergWitten.SolidTorus.torusAverage`: the integral over a torus.

## Main results

* `SeibergWitten.SolidTorus.eq_zero_of_torusLap_nonneg`: the maximum principle in the mean.
-/

open scoped ContDiff Interval
open Set Filter Topology MeasureTheory Real

noncomputable section

namespace SeibergWitten.SolidTorus

variable {q : ℝ → ℝ} {s ℓ : ℝ}

/-- The point at height `x` and angle `a` on the torus of radius `exp t`. -/
def torusPoint (t x a : ℝ) : Fin 3 → ℝ := ![x, exp t * cos a, exp t * sin a]

/-- The integral over the torus of radius `exp t`. -/
def torusAverage (ℓ : ℝ) (u : (Fin 3 → ℝ) → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..ℓ, ∫ a in (0 : ℝ)..2 * π, u (torusPoint t x a)

theorem continuous_torusPoint :
    Continuous fun p : ℝ × ℝ × ℝ => torusPoint p.1 p.2.1 p.2.2 := by
  unfold torusPoint
  fun_prop

theorem coreDistSq_torusPoint (t x a : ℝ) : coreDistSq (torusPoint t x a) = exp (2 * t) := by
  rw [two_mul, exp_add]
  simp [coreDistSq, torusPoint]
  linear_combination exp t * exp t * cos_sq_add_sin_sq a

/-- A parametrised integral over an interval of a continuous integrand is differentiated under
the integral. -/
theorem hasDerivAt_intervalIntegral_param {G G' : ℝ → ℝ → ℝ} {c d : ℝ}
    (hd : ∀ t a, HasDerivAt (fun τ => G τ a) (G' t a) t) (hG : Continuous (Function.uncurry G))
    (hG' : Continuous (Function.uncurry G')) (t : ℝ) :
    HasDerivAt (fun τ => ∫ a in c..d, G τ a) (∫ a in c..d, G' t a) t := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := t - 1) (b := t + 1)).prod isCompact_uIcc
    |>.exists_bound_of_continuousOn (f := Function.uncurry G')
      (s := Icc (t - 1) (t + 1) ×ˢ uIcc c d)
      hG'.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C)
    (s := Icc (t - 1) (t + 1)) (F := G) (F' := G') (Icc_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun τ => (hG.uncurry_left τ).aestronglyMeasurable)
    ((hG.uncurry_left t).intervalIntegrable _ _) (hG'.uncurry_left t).aestronglyMeasurable
    (Eventually.of_forall fun a ha τ hτ => hC (τ, a) ⟨hτ, uIoc_subset_uIcc ha⟩)
    intervalIntegrable_const (Eventually.of_forall fun a _ τ _ => hd τ a)).2

/-- A function along the torus integrates the derivative of a periodic function to zero. -/
theorem intervalIntegral_deriv_eq_zero {g g' : ℝ → ℝ} {c d : ℝ}
    (hd : ∀ a, HasDerivAt g (g' a) a) (hg' : Continuous g') (hper : g c = g d) :
    ∫ a in c..d, g' a = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => hd a)
    (hg'.intervalIntegrable _ _), hper, sub_self]

/-- The vector along the radius of a torus. -/
def radialVec (t a : ℝ) : Fin 3 → ℝ := ![0, exp t * cos a, exp t * sin a]

/-- The vector along the angle of a torus. -/
def angularVec (t a : ℝ) : Fin 3 → ℝ := ![0, -(exp t * sin a), exp t * cos a]

theorem continuous_radialVec : Continuous fun p : ℝ × ℝ × ℝ => radialVec p.1 p.2.2 := by
  unfold radialVec
  fun_prop

theorem continuous_angularVec : Continuous fun p : ℝ × ℝ × ℝ => angularVec p.1 p.2.2 := by
  unfold angularVec
  fun_prop

/-- The partial derivatives of the coordinates and of the two vectors. -/
theorem hasDerivAt_torusPoint (t x a : ℝ) :
    HasDerivAt (fun τ => torusPoint τ x a) (radialVec t a) t ∧
      HasDerivAt (fun ξ => torusPoint t ξ a) (Pi.single 0 1) x ∧
      HasDerivAt (fun α => torusPoint t x α) (angularVec t a) a ∧
      HasDerivAt (fun τ => radialVec τ a) (radialVec t a) t ∧
      HasDerivAt (fun α => angularVec t α) (-radialVec t a) a := by
  refine ⟨hasDerivAt_pi.2 fun i => ?_, hasDerivAt_pi.2 fun i => ?_, hasDerivAt_pi.2 fun i => ?_,
      hasDerivAt_pi.2 fun i => ?_, hasDerivAt_pi.2 fun i => ?_⟩ <;>
    fin_cases i <;> simp [torusPoint, radialVec, angularVec]
  exacts [hasDerivAt_const _ _, (hasDerivAt_exp t).mul_const _, (hasDerivAt_exp t).mul_const _,
    hasDerivAt_id' x, hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_const _ _,
    by simpa using (hasDerivAt_cos a).const_mul (exp t), (hasDerivAt_sin a).const_mul (exp t),
    hasDerivAt_const _ _, (hasDerivAt_exp t).mul_const _, (hasDerivAt_exp t).mul_const _,
    hasDerivAt_const _ _, ((hasDerivAt_sin a).const_mul (exp t)).fun_neg,
    by simpa using (hasDerivAt_cos a).const_mul (exp t)]

/-- Integrals over the circles are continuous in the radius and the height. -/
theorem continuous_circleAverage {F : ℝ → ℝ → ℝ → ℝ}
    (hF : Continuous fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2) :
    Continuous fun p : ℝ × ℝ => ∫ a in (0 : ℝ)..2 * π, F p.1 p.2 a :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (p : ℝ × ℝ) a => F p.1 p.2 a)
    (hF.comp (by fun_prop : Continuous fun r : (ℝ × ℝ) × ℝ => (r.1.1, r.1.2, r.2))) _ _

/-- Integrals over the tori are differentiated under the integral. -/
theorem hasDerivAt_torusIntegral {F F' : ℝ → ℝ → ℝ → ℝ}
    (hF : Continuous fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2)
    (hF' : Continuous fun p : ℝ × ℝ × ℝ => F' p.1 p.2.1 p.2.2)
    (hd : ∀ t x a, HasDerivAt (fun τ => F τ x a) (F' t x a) t) (ℓ t : ℝ) :
    HasDerivAt (fun τ => ∫ x in (0 : ℝ)..ℓ, ∫ a in (0 : ℝ)..2 * π, F τ x a)
      (∫ x in (0 : ℝ)..ℓ, ∫ a in (0 : ℝ)..2 * π, F' t x a) t :=
  hasDerivAt_intervalIntegral_param
    (fun τ x => hasDerivAt_intervalIntegral_param (G := fun τ a => F τ x a)
      (G' := fun τ a => F' τ x a) (fun τ a => hd τ x a)
      (hF.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, x, p.2)))
      (hF'.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, x, p.2))) τ)
    (continuous_circleAverage hF) (continuous_circleAverage hF') t

/-- Averages are monotone in the function. -/
theorem torusAverage_le (hℓ : 0 ≤ ℓ) {u v : (Fin 3 → ℝ) → ℝ} (hu : Continuous u)
    (hv : Continuous v) (t : ℝ) (h : ∀ x a, u (torusPoint t x a) ≤ v (torusPoint t x a)) :
    torusAverage ℓ u t ≤ torusAverage ℓ v t := by
  have hP : Continuous fun p : ℝ × ℝ => torusPoint t p.1 p.2 :=
    continuous_torusPoint.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (t, p.1, p.2))
  have e : ∀ x : ℝ, Continuous fun a : ℝ => (x, a) := fun x => by fun_prop
  have hI : ∀ {w : (Fin 3 → ℝ) → ℝ}, Continuous w →
      Continuous fun x => ∫ a in (0 : ℝ)..2 * π, w (torusPoint t x a) := fun {w} hw =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x a => w (torusPoint t x a)) (hw.comp hP) _ _
  exact intervalIntegral.integral_mono_on hℓ ((hI hu).intervalIntegrable _ _)
    ((hI hv).intervalIntegrable _ _) fun x _ =>
      intervalIntegral.integral_mono_on (by positivity)
        (((hu.comp hP).comp (e x)).intervalIntegrable _ _)
        (((hv.comp hP).comp (e x)).intervalIntegrable _ _) fun a _ => h x a

variable (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ)

include hqs hq in
/-- The Laplacian is the square of the derivative along the core plus the Laplacian of the plane. -/
theorem torusLap_eq {u : (Fin 3 → ℝ) → ℝ} (hu : ContDiff ℝ 2 u) (y : Fin 3 → ℝ) :
    torusLap q s u y = frameD q s 0 (frameD q s 0 u) y + scale q y ^ 2 *
      (fderiv ℝ (fderiv ℝ u) y (Pi.single 1 1) (Pi.single 1 1) +
        fderiv ℝ (fderiv ℝ u) y (Pi.single 2 1) (Pi.single 2 1)) := by
  simp only [torusLap, fderiv_deriv_frameField hqs hq hu, Fin.sum_univ_three]
  have h1 : ∀ k : Fin 3, k ≠ 0 → ∀ v,
      fderiv ℝ (frameField q s k) y v = fderiv ℝ (scale q) y v • Pi.single k 1 := fun k hk v => by
    rw [show frameField q s k = fun z => scale q z • Pi.single k 1 from
      funext fun z => by simp [frameField, hk],
      fderiv_smul_const ((contDiff_scale hqs hq).differentiable (by simp) y)]
    rfl
  simp [frameD, h1 1 (by decide), h1 2 (by decide), fderiv_scale hqs hq, frameField]
  ring

include hqs hq in
/-- The derivative twice along the core integrates to zero over a torus. -/
theorem torusAverage_frameD_frameD {u : (Fin 3 → ℝ) → ℝ} (hu : ContDiff ℝ 2 u)
    (hper : ∀ y, u (y + Pi.single 0 ℓ) = u y) (t : ℝ) :
    torusAverage ℓ (frameD q s 0 (frameD q s 0 u)) t = 0 := by
  set g := frameD q s 0 u
  have hgd : Differentiable ℝ g := differentiable_frameD hqs hq hu 0
  have hg1 : ContDiff ℝ 1 g := (hu.fderiv_right (m := 1) (by norm_num)).clm_apply
    ((contDiff_frameField hqs hq 0).of_le (WithTop.coe_le_coe.2 le_top))
  have hgc : Continuous (fderiv ℝ g) := hg1.continuous_fderiv (by norm_num)
  have hP : Continuous fun p : ℝ × ℝ => torusPoint t p.1 p.2 :=
    continuous_torusPoint.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (t, p.1, p.2))
  have hz : Continuous fun p : ℝ × ℝ => angularVec t p.2 :=
    continuous_angularVec.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (t, p.1, p.2))
  have hgper : ∀ a, g (torusPoint t ℓ a) = g (torusPoint t 0 a) := by
    have h : ∀ y', g (y' + Pi.single 0 ℓ) = g y' := fun y' => by
      show fderiv ℝ u (y' + Pi.single 0 ℓ) (frameField q s 0 (y' + Pi.single 0 ℓ)) = _
      rw [frameField_add, ← fderiv_comp_add_right (Pi.single 0 ℓ : Fin 3 → ℝ)]
      simp only [hper]
      rfl
    intro a
    rw [← h (torusPoint t 0 a)]
    congr 1
    funext i
    fin_cases i <;> simp [torusPoint]
  have hc : Continuous fun p : ℝ × ℝ => fderiv ℝ g (torusPoint t p.1 p.2) (Pi.single 0 1) :=
    (hgc.comp hP).clm_apply continuous_const
  have hx : ∫ x in (0 : ℝ)..ℓ, ∫ a in (0 : ℝ)..2 * π,
      fderiv ℝ g (torusPoint t x a) (Pi.single 0 1) = 0 := by
    refine intervalIntegral_deriv_eq_zero (fun x => hasDerivAt_intervalIntegral_param
      (G := fun x a => g (torusPoint t x a)) (fun x a =>
        (hgd _).hasFDerivAt.comp_hasDerivAt x (hasDerivAt_torusPoint t x a).2.1)
      (hgd.continuous.comp hP) hc x)
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc _ _)
      (intervalIntegral.integral_congr fun a _ => (hgper a).symm)
  have ha : ∀ x, ∫ a in (0 : ℝ)..2 * π, fderiv ℝ g (torusPoint t x a) (angularVec t a) = 0 :=
    fun x => intervalIntegral_deriv_eq_zero (g := fun a => g (torusPoint t x a))
      (fun a => (hgd _).hasFDerivAt.comp_hasDerivAt a (hasDerivAt_torusPoint t x a).2.2.1)
      (((hgc.comp hP).clm_apply hz).comp (by fun_prop : Continuous fun a : ℝ => (x, a)))
      (by simp [torusPoint])
  have hD0 : ∀ x a, frameD q s 0 g (torusPoint t x a) =
      fderiv ℝ g (torusPoint t x a) (Pi.single 0 1) -
        s * fderiv ℝ g (torusPoint t x a) (angularVec t a) := fun x a => by
    rw [← smul_eq_mul, ← map_smul, ← map_sub, frameD]
    congr 1
    funext i
    fin_cases i <;> simp [frameField, torusPoint, angularVec]
  rw [torusAverage, intervalIntegral.integral_congr (fun x _ => ?_), hx]
  show ∫ a in (0 : ℝ)..2 * π, frameD q s 0 g (torusPoint t x a) = _
  simp only [hD0]
  have e : Continuous fun a : ℝ => (x, a) := by fun_prop
  have j1 : IntervalIntegrable (fun a => fderiv ℝ g (torusPoint t x a) (Pi.single 0 1)) volume 0
      (2 * π) := (hc.comp e).intervalIntegrable _ _
  have j2 : IntervalIntegrable (fun a => s * fderiv ℝ g (torusPoint t x a) (angularVec t a)) volume
      0 (2 * π) :=
    ((((hgc.comp hP).clm_apply hz).comp e).intervalIntegrable _ _).const_mul s
  rw [intervalIntegral.integral_sub j1 j2, intervalIntegral.integral_const_mul, ha, mul_zero,
    sub_zero]

include hqs hq in
/-- **The averages over the tori of a periodic subharmonic function do not decrease.** -/
theorem monotone_torusAverage (hℓ : 0 < ℓ) {u : (Fin 3 → ℝ) → ℝ} (hu : ContDiff ℝ 2 u)
    (hper : ∀ y, u (y + Pi.single 0 ℓ) = u y) (hlap : ∀ y, 0 ≤ torusLap q s u y) :
    Monotone (torusAverage ℓ u) := by
  have hud : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hDd : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hDc : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by norm_num)
  have hDDc : Continuous (fderiv ℝ (fderiv ℝ u)) :=
    (hu.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  have hPc := continuous_torusPoint
  set G₁ := fun t x a => fderiv ℝ u (torusPoint t x a) (radialVec t a)
  set G₂ := fun t x a => fderiv ℝ (fderiv ℝ u) (torusPoint t x a) (radialVec t a) (radialVec t a) +
    fderiv ℝ u (torusPoint t x a) (radialVec t a)
  have hG : Continuous fun p : ℝ × ℝ × ℝ => u (torusPoint p.1 p.2.1 p.2.2) :=
    hu.continuous.comp hPc
  have hG₁ : Continuous fun p : ℝ × ℝ × ℝ => G₁ p.1 p.2.1 p.2.2 :=
    (hDc.comp hPc).clm_apply continuous_radialVec
  have hG₂ : Continuous fun p : ℝ × ℝ × ℝ => G₂ p.1 p.2.1 p.2.2 :=
    (((hDDc.comp hPc).clm_apply continuous_radialVec).clm_apply continuous_radialVec).add hG₁
  set A := fun t => ∫ x in (0 : ℝ)..ℓ, ∫ a in (0 : ℝ)..2 * π, G₁ t x a
  have hA₁ : ∀ t, HasDerivAt (torusAverage ℓ u) (A t) t := fun t =>
    hasDerivAt_torusIntegral hG hG₁ (fun t x a =>
      (hud _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_torusPoint t x a).1) ℓ t
  have hA₂ := fun t => hasDerivAt_torusIntegral hG₁ hG₂ (fun t x a =>
    ((hDd _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_torusPoint t x a).1).clm_apply
      (hasDerivAt_torusPoint t x a).2.2.2.1) ℓ t
  -- the second derivative is the integral of the Laplacian
  have hnn : ∀ t, 0 ≤ ∫ x in (0 : ℝ)..ℓ, ∫ a in (0 : ℝ)..2 * π, G₂ t x a := fun t => by
    set c := exp t ^ 2 / radialScale q (exp (2 * t)) ^ 2
    have hP : Continuous fun p : ℝ × ℝ => torusPoint t p.1 p.2 :=
      hPc.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (t, p.1, p.2))
    have e : ∀ x : ℝ, Continuous fun a : ℝ => (t, x, a) := fun x => by fun_prop
    set K := frameD q s 0 (frameD q s 0 u)
    have hlap' : ∀ z, torusLap q s u z - K z = scale q z ^ 2 *
        (fderiv ℝ (fderiv ℝ u) z (Pi.single 1 1) (Pi.single 1 1) +
          fderiv ℝ (fderiv ℝ u) z (Pi.single 2 1) (Pi.single 2 1)) := fun z => by
      rw [torusLap_eq hqs hq hu, add_sub_cancel_left]
    have hKc : Continuous K := ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply
      ((contDiff_frameField hqs hq 0).of_le (WithTop.coe_le_coe.2 le_top))
      |>.continuous_fderiv (by norm_num)).clm_apply (contDiff_frameField hqs hq 0).continuous
    have hLc : Continuous fun z => torusLap q s u z := by
      simp only [torusLap_eq hqs hq hu]
      exact hKc.add (((contDiff_scale hqs hq).continuous.pow 2).mul
        (((hDDc.clm_apply continuous_const).clm_apply continuous_const).add
          ((hDDc.clm_apply continuous_const).clm_apply continuous_const)))
    set Ga := fun x a =>
      fderiv ℝ (fderiv ℝ u) (torusPoint t x a) (angularVec t a) (angularVec t a) -
        fderiv ℝ u (torusPoint t x a) (radialVec t a)
    have hGac : ∀ x, Continuous (Ga x) := fun x =>
      ((((hDDc.comp hPc).clm_apply continuous_angularVec).clm_apply
        continuous_angularVec).sub hG₁).comp (e x)
    have hza : ∀ x, ∫ a in (0 : ℝ)..2 * π, Ga x a = 0 := fun x =>
      intervalIntegral_deriv_eq_zero (g := fun a =>
        fderiv ℝ u (torusPoint t x a) (angularVec t a))
        (fun a => (((hDd _).hasFDerivAt.comp_hasDerivAt a
          (hasDerivAt_torusPoint t x a).2.2.1).clm_apply
            (hasDerivAt_torusPoint t x a).2.2.2.2).congr_deriv (by
          simp only [Ga, Function.comp_apply, map_neg]
          ring)) (hGac x) (by simp [torusPoint, angularVec])
    have hid : ∀ x a, G₂ t x a =
        c * (torusLap q s u (torusPoint t x a) - K (torusPoint t x a)) - Ga x a := fun x a => by
      have hsc : scale q (torusPoint t x a) = radialScale q (exp (2 * t)) := by
        rw [scale, coreDistSq_torusPoint]
      have hc0 : radialScale q (exp (2 * t)) ≠ 0 :=
        hsc ▸ (scale_pos hq (torusPoint t x a)).ne'
      have hlin : ∀ (v : Fin 3 → ℝ), v 0 = 0 →
          v = v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1 := fun v hv => by
        funext i
        fin_cases i <;> simp [hv]
      simp only [Ga, G₂, hlap', hsc]
      rw [show radialVec t a = (exp t * cos a) • Pi.single 1 1 + (exp t * sin a) • Pi.single 2 1
          from hlin _ rfl,
        show angularVec t a = (-(exp t * sin a)) • Pi.single 1 1 + (exp t * cos a) • Pi.single 2 1
          from hlin _ rfl]
      simp only [c, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      field_simp
      linear_combination
        (exp t * (fderiv ℝ (fderiv ℝ u) (torusPoint t x a) (Pi.single 1 1) (Pi.single 1 1) +
          fderiv ℝ (fderiv ℝ u) (torusPoint t x a) (Pi.single 2 1) (Pi.single 2 1))) *
            cos_sq_add_sin_sq a
    have hin : ∀ x, ∫ a in (0 : ℝ)..2 * π, G₂ t x a =
        c * (∫ a in (0 : ℝ)..2 * π, torusLap q s u (torusPoint t x a)) -
          c * ∫ a in (0 : ℝ)..2 * π, K (torusPoint t x a) := fun x => by
      have i0 : IntervalIntegrable (fun a => torusLap q s u (torusPoint t x a)) volume 0 (2 * π) :=
        (hLc.comp (hPc.comp (e x))).intervalIntegrable _ _
      have i1 : IntervalIntegrable (fun a => K (torusPoint t x a)) volume 0 (2 * π) :=
        (hKc.comp (hPc.comp (e x))).intervalIntegrable _ _
      have i2 := (hGac x).intervalIntegrable (μ := volume) 0 (2 * π)
      rw [intervalIntegral.integral_congr fun a _ => hid x a,
        intervalIntegral.integral_sub ((i0.sub i1).const_mul c) i2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_sub i0 i1, hza, sub_zero,
        mul_sub]
    simp only [hin]
    have hI : ∀ {F : (Fin 3 → ℝ) → ℝ}, Continuous F →
        Continuous fun x => ∫ a in (0 : ℝ)..2 * π, F (torusPoint t x a) := fun {F} hF =>
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun x a => F (torusPoint t x a)) (hF.comp hP) _ _
    rw [intervalIntegral.integral_sub (((hI hLc).intervalIntegrable _ _).const_mul c)
      (((hI hKc).intervalIntegrable _ _).const_mul c)]
    simp only [intervalIntegral.integral_const_mul]
    rw [show ∫ x in (0 : ℝ)..ℓ, ∫ a in (0 : ℝ)..2 * π, K (torusPoint t x a) = 0 from
      torusAverage_frameD_frameD hqs hq hu hper t, mul_zero, sub_zero]
    exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hℓ.le fun x _ =>
      intervalIntegral.integral_nonneg (by positivity) fun a _ => hlap _)
  -- convex and bounded at the core, they do not decrease
  have hAm : Monotone A := monotone_of_hasDerivAt_nonneg hA₂ hnn
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (![0, -1, -1] : Fin 3 → ℝ))
    (b := ![ℓ, 1, 1])).exists_bound_of_continuousOn hu.continuous.continuousOn
  have hbd : ∀ t ≤ 0, torusAverage ℓ u t ≤ ℓ * (2 * π * C) := fun t ht => by
    have hu' : Continuous fun p : ℝ × ℝ => u (torusPoint t p.1 p.2) :=
      hG.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (t, p.1, p.2))
    refine (intervalIntegral.integral_mono_on hℓ.le
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun x a => u (torusPoint t x a)) hu' _ _).intervalIntegrable _ _)
      intervalIntegrable_const fun x hx =>
      (intervalIntegral.integral_mono_on (g := fun _ => C) (by positivity)
        ((hu'.comp (by fun_prop : Continuous fun a : ℝ => (x, a))).intervalIntegrable _ _)
        intervalIntegrable_const fun a _ =>
        (le_abs_self _).trans (hC _ ?_))).trans (le_of_eq (by simp; ring))
    have hb : ∀ r, |r| ≤ 1 → |exp t * r| ≤ 1 := fun r hr => by
      rw [abs_mul, abs_exp]
      exact mul_le_one₀ (exp_le_one_iff.2 ht) (abs_nonneg _) hr
    exact ⟨fun i => by
        fin_cases i <;> simp [torusPoint, hx.1, (abs_le.1 (hb _ (abs_cos_le_one a))).1,
          (abs_le.1 (hb _ (abs_sin_le_one a))).1],
      fun i => by
        fin_cases i <;> simp [torusPoint, hx.2, (abs_le.1 (hb _ (abs_cos_le_one a))).2,
          (abs_le.1 (hb _ (abs_sin_le_one a))).2]⟩
  refine monotone_of_hasDerivAt_nonneg hA₁ fun t => ?_
  by_contra hneg
  rw [not_le] at hneg
  set τ := min (min t 0) (t - (ℓ * (2 * π * C) - torusAverage ℓ u t + 1) / (-A t))
  have hτ : τ ≤ t := (min_le_left _ _).trans (min_le_left _ _)
  have hAd : Differentiable ℝ (torusAverage ℓ u) := fun τ => (hA₁ τ).differentiableAt
  have h := (convex_Icc τ t).mul_sub_le_image_sub_of_le_deriv (f := fun σ => -torusAverage ℓ u σ)
    hAd.continuous.neg.continuousOn hAd.neg.differentiableOn (C := -A t) (fun σ hσ => by
      rw [deriv.fun_neg, (hA₁ σ).deriv]
      exact neg_le_neg (hAm (interior_subset hσ).2)) τ (left_mem_Icc.2 hτ) t
      (right_mem_Icc.2 hτ) hτ
  have h1 := hbd τ ((min_le_left _ _).trans (min_le_right _ _))
  have h2 : τ ≤ t - (ℓ * (2 * π * C) - torusAverage ℓ u t + 1) / (-A t) := min_le_right _ _
  have h3 : ℓ * (2 * π * C) - torusAverage ℓ u t + 1 ≤ (t - τ) * (-A t) :=
    (div_le_iff₀ (neg_pos.2 hneg)).1 (by linarith)
  linarith

/-- A continuous function which vanishes off the core is zero. -/
theorem eq_zero_of_forall_coreDistSq_pos {g : (Fin 3 → ℝ) → ℝ} (hg : Continuous g)
    (h : ∀ y, 0 < coreDistSq y → g y = 0) (y : Fin 3 → ℝ) : g y = 0 := by
  rcases (coreDistSq_nonneg y).lt_or_eq with hy | hy
  · exact h y hy
  have h1 : y 1 = 0 ∧ y 2 = 0 := by
    unfold coreDistSq at hy
    exact ⟨by nlinarith, by nlinarith⟩
  have hc : Tendsto (fun t : ℝ => g (y + t • Pi.single 1 1)) (𝓝[≠] 0) (𝓝 (g y)) :=
    ((hg.comp (continuous_const.add (continuous_id.smul continuous_const))).tendsto' 0 (g y)
      (by simp)).mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique hc (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  refine (h _ ?_).symm
  simp [coreDistSq, h1.1, h1.2]
  positivity

include hqs hq in
/-- **Maximum principle in the mean**: a periodic function which is nowhere negative, whose
Laplacian is nowhere negative and whose integrals over tori arbitrarily far out are arbitrarily
small is zero. -/
theorem eq_zero_of_torusLap_nonneg (hℓ : 0 < ℓ) {u : (Fin 3 → ℝ) → ℝ} (hu : ContDiff ℝ 2 u)
    (hper : ∀ y, u (y + Pi.single 0 ℓ) = u y) (h0 : ∀ y, 0 ≤ u y)
    (hlap : ∀ y, 0 ≤ torusLap q s u y)
    (hsmall : ∀ ε > 0, ∀ T, ∃ t, T ≤ t ∧ torusAverage ℓ u t ≤ ε) (y₀ : Fin 3 → ℝ) :
    u y₀ = 0 := by
  refine eq_zero_of_forall_coreDistSq_pos hu.continuous (fun y hy => ?_) y₀
  set t := log (sqrt (coreDistSq y))
  have ht : exp t = sqrt (coreDistSq y) := exp_log (sqrt_pos.2 hy)
  have hzero : torusAverage ℓ u t ≤ 0 := le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨τ, hτ, hτε⟩ := hsmall ε hε t
    rw [zero_add]
    exact (monotone_torusAverage hqs hq hℓ hu hper hlap hτ).trans hτε
  have hu' : Continuous fun p : ℝ × ℝ => u (torusPoint t p.1 p.2) := hu.continuous.comp
    (continuous_torusPoint.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (t, p.1, p.2)))
  have hI := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x a => u (torusPoint t x a)) hu' (μ := volume) 0 (2 * π)
  obtain ⟨x, hx, hxy⟩ := (show Function.Periodic (fun x => u ![x, y 1, y 2]) ℓ from fun x => by
    show u ![x + ℓ, y 1, y 2] = u ![x, y 1, y 2]
    rw [← hper ![x, y 1, y 2] ]
    congr 1
    funext i
    fin_cases i <;> simp).exists_mem_Ico₀ hℓ (y 0)
  set z : ℂ := ⟨y 1, y 2⟩
  have hz : ‖z‖ = exp t := by
    rw [ht, Complex.norm_def, Complex.normSq_apply]
    simp [z, coreDistSq, sq]
  obtain ⟨a, ha, hay⟩ := (show Function.Periodic (fun a => u (torusPoint t x a)) (2 * π) from
    fun a => by simp [torusPoint]).exists_mem_Ico₀ two_pi_pos z.arg
  have hy0 : u (torusPoint t x a) = u y := by
    rw [← hay]
    refine Eq.trans ?_ (hxy.symm.trans (congrArg u (funext fun i => by fin_cases i <;> rfl)))
    simp only [torusPoint, ← hz, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg, z]
  rw [← hy0]
  by_contra hne
  have hpos := lt_of_le_of_ne (h0 _) (Ne.symm hne)
  refine absurd hzero (not_le.2 (intervalIntegral.integral_pos hℓ hI.continuousOn
    (fun ξ _ => intervalIntegral.integral_nonneg two_pi_pos.le fun _ _ => h0 _)
    ⟨x, Ico_subset_Icc_self hx, intervalIntegral.integral_pos two_pi_pos
      (hu'.comp (by fun_prop : Continuous fun a : ℝ => (x, a))).continuousOn
      (fun _ _ => h0 _) ⟨a, Ico_subset_Icc_self ha, hpos⟩⟩))

end SeibergWitten.SolidTorus

end
