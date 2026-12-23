/-
Symmetric divided differences of smooth curves and of smooth families of curves.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Analysis.SmoothDivision
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Symmetric divided differences

A double point of a curve `g` with parameters `m - d` and `m + d` is a zero of the symmetric
difference quotient `(g (m + d) - g (m - d)) / (2 d)`.  To follow the double points that are born
at a cusp, where the two parameters merge, one needs this quotient as a smooth function of the
midpoint `m` and of the half-length `d`, up to and including `d = 0`, and smooth in the parameter
of a family of curves as well.  This file provides it in integral form, together with its
derivatives in `m` and in `d`; the derivative in `d` vanishes at `d = 0`, which is the reason why
double points are born in a fold there.

## Main definitions

* `Reidemeister.Smooth.centralMean`: the symmetric difference quotient of a curve in integral
  form, equal to the velocity at `d = 0`.
* `Reidemeister.Smooth.centralThird`: the quotient of the derivative of the central mean in `d`
  by `d`, equal to a third of the third derivative at `d = 0`.

## Main results

* `Reidemeister.Smooth.sub_eq_smul_centralMean`: the central mean is the symmetric difference
  quotient.
* `Reidemeister.Smooth.contDiff_centralMean`, `Reidemeister.Smooth.contDiff_centralThird`: both
  are smooth functions of the parameter of the family, the midpoint and the half-length.
* `Reidemeister.Smooth.hasDerivAt_centralMean`, `Reidemeister.Smooth.hasDerivAt_centralMean_left`:
  the derivatives in the half-length and in the midpoint.
* `Reidemeister.Smooth.deriv_add_eq`, `Reidemeister.Smooth.deriv_sub_eq`: the velocities at the
  two ends in terms of the central terms.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Reidemeister.Smooth

section Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The velocity `(u, t) ↦ ∂ c / ∂ t` of a smooth family of curves `c u` is a smooth family. -/
theorem contDiff_deriv_snd {c : ℝ → ℝ → E} (hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 p.2) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (c p.1) p.2 := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => fderiv ℝ (fun q : ℝ × ℝ => c q.1 q.2) p (0, 1) :=
    (hc.fderiv_right (by simp)).clm_apply contDiff_const
  have h2 : ∀ p : ℝ × ℝ, deriv (c p.1) p.2 = fderiv ℝ (fun q : ℝ × ℝ => c q.1 q.2) p (0, 1) := by
    intro p
    have h3 : HasDerivAt (fun t : ℝ => ((p.1, t) : ℝ × ℝ)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    have h4 := ((hc.differentiable (by simp)) (p.1, p.2)).hasFDerivAt.comp_hasDerivAt p.2 h3
    exact h4.deriv
  exact (funext h2) ▸ h1

/-- Each curve of a smooth family is smooth. -/
theorem contDiff_family_apply {c : ℝ → ℝ → E} (hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 p.2)
    (u : ℝ) : ContDiff ℝ ∞ (c u) :=
  hc.comp (contDiff_const.prodMk contDiff_id)

end Family

section Central

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The central mean of the derivative of a curve `g`: the mean over `θ ∈ [0, 1]` of the
average of the velocities at `m + θ d` and `m - θ d`. For smooth `g` it is the symmetric
difference quotient `(g (m + d) - g (m - d)) / (2 d)`, continued to `d = 0` by the velocity
at `m`. -/
noncomputable def centralMean (g : ℝ → E) (m d : ℝ) : E :=
  ∫ θ in (0 : ℝ)..1, (1 / 2 : ℝ) • (deriv g (m + θ * d) + deriv g (m - θ * d))

/-- The central mean at `d = 0` is the velocity. -/
theorem centralMean_zero [CompleteSpace E] (g : ℝ → E) (m : ℝ) :
    centralMean g m 0 = deriv g m := by
  simp only [centralMean, mul_zero, add_zero, sub_zero, intervalIntegral.integral_const,
    sub_zero, one_smul]
  rw [← two_smul ℝ (deriv g m), smul_smul]
  norm_num

/-- The symmetric difference of a smooth curve is the central mean of its derivative, times the
length of the interval. -/
theorem sub_eq_smul_centralMean [CompleteSpace E] {g : ℝ → E} (hg : ContDiff ℝ ∞ g)
    (m d : ℝ) : g (m + d) - g (m - d) = (2 * d) • centralMean g m d := by
  have hd : ∀ x, HasDerivAt g (deriv g x) x := fun x =>
    (hg.differentiable (by simp) x).hasDerivAt
  have hg' : Continuous (deriv g) := (contDiff_infty_iff_deriv.1 hg).2.continuous
  have h1 : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun θ : ℝ => g (m + θ * d) - g (m - θ * d))
      (d • (deriv g (m + θ * d) + deriv g (m - θ * d))) θ := by
    intro θ _
    have h2 : HasDerivAt (fun θ : ℝ => m + θ * d) d θ := by
      simpa using ((hasDerivAt_id θ).mul_const d).const_add m
    have h3 : HasDerivAt (fun θ : ℝ => m - θ * d) (-d) θ := by
      simpa using ((hasDerivAt_id θ).mul_const d).const_sub m
    have h4 := ((hd (m + θ * d)).scomp θ h2).sub ((hd (m - θ * d)).scomp θ h3)
    have h6 : d • (deriv g (m + θ * d) + deriv g (m - θ * d)) =
        d • deriv g (m + θ * d) - -d • deriv g (m - θ * d) := by
      rw [smul_add, neg_smul, sub_neg_eq_add]
    rw [h6]
    exact h4
  have hint : IntervalIntegrable
      (fun θ : ℝ => d • (deriv g (m + θ * d) + deriv g (m - θ * d))) volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    fun_prop
  have h5 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1 hint
  simp only [one_mul, zero_mul, add_zero, sub_zero, sub_self] at h5
  rw [← h5, centralMean, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [smul_smul]
  congr 1
  ring

/-- The central mean of the velocities of a smooth family of curves depends smoothly on the
parameter of the family, the midpoint and the half-length. -/
theorem contDiff_centralMean [CompleteSpace E] {c : ℝ → ℝ → E}
    (hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 p.2) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => centralMean (c q.1) q.2.1 q.2.2 := by
  have h' := contDiff_deriv_snd hc
  refine contDiff_intervalIntegral_of_contDiff (ψ := fun (q : ℝ × ℝ × ℝ) (θ : ℝ) =>
    (1 / 2 : ℝ) • (deriv (c q.1) (q.2.1 + θ * q.2.2) + deriv (c q.1) (q.2.1 - θ * q.2.2))) ?_
  have h1 : ContDiff ℝ ∞ fun x : (ℝ × ℝ × ℝ) × ℝ => (x.1.1, x.1.2.1 + x.2 * x.1.2.2) :=
    contDiff_fst.fst.prodMk (contDiff_fst.snd.fst.add (contDiff_snd.mul contDiff_fst.snd.snd))
  have h2 : ContDiff ℝ ∞ fun x : (ℝ × ℝ × ℝ) × ℝ => (x.1.1, x.1.2.1 - x.2 * x.1.2.2) :=
    contDiff_fst.fst.prodMk (contDiff_fst.snd.fst.sub (contDiff_snd.mul contDiff_fst.snd.snd))
  exact ((h'.comp h1).add (h'.comp h2)).const_smul _

/-- The central mean of the derivative of a smooth curve is a smooth function of the midpoint
and the half-length. -/
theorem contDiff_centralMean_curve [CompleteSpace E] {g : ℝ → E} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => centralMean g q.1 q.2 := by
  have h1 := contDiff_centralMean (c := fun _ => g) (hg.comp contDiff_snd)
  exact h1.comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)

/-- The third-order central term of a curve `g`: a weighted mean of the central means of the
third derivative. It is the coefficient of `d ^ 2` in the comparison of the central mean of the
velocity with the average of the velocities at the two end points. -/
noncomputable def centralThird (g : ℝ → E) (m d : ℝ) : E :=
  ∫ θ in (0 : ℝ)..1, (θ ^ 2) • centralMean (deriv (deriv g)) m (θ * d)

/-- The third-order central term at `d = 0` is a third of the third derivative. -/
theorem centralThird_zero [CompleteSpace E] (g : ℝ → E) (m : ℝ) :
    centralThird g m 0 = (1 / 3 : ℝ) • deriv (deriv (deriv g)) m := by
  simp only [centralThird, mul_zero, centralMean_zero]
  rw [intervalIntegral.integral_smul_const]
  congr 1
  rw [integral_pow]
  norm_num

/-- The third-order central term of a smooth family of curves depends smoothly on the parameter
of the family, the midpoint and the half-length. -/
theorem contDiff_centralThird [CompleteSpace E] {c : ℝ → ℝ → E}
    (hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 p.2) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => centralThird (c q.1) q.2.1 q.2.2 := by
  have h' := contDiff_centralMean (c := fun u => deriv (deriv (c u)))
    (contDiff_deriv_snd (c := fun u => deriv (c u)) (contDiff_deriv_snd hc))
  refine contDiff_intervalIntegral_of_contDiff (ψ := fun (q : ℝ × ℝ × ℝ) (θ : ℝ) =>
    (θ ^ 2) • centralMean (deriv (deriv (c q.1))) q.2.1 (θ * q.2.2)) ?_
  have h1 : ContDiff ℝ ∞ fun x : (ℝ × ℝ × ℝ) × ℝ => (x.1.1, x.1.2.1, x.2 * x.1.2.2) :=
    contDiff_fst.fst.prodMk (contDiff_fst.snd.fst.prodMk (contDiff_snd.mul contDiff_fst.snd.snd))
  exact (contDiff_snd.pow 2).smul (h'.comp h1)

/-- The derivative of the central mean with respect to the half-length is the half-length times
the third-order central term. -/
theorem hasDerivAt_centralMean [CompleteSpace E] {g : ℝ → E} (hg : ContDiff ℝ ∞ g) (m d : ℝ) :
    HasDerivAt (fun d => centralMean g m d) (d • centralThird g m d) d := by
  have hg1 : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hg).2
  have hg2 : ContDiff ℝ ∞ (deriv (deriv g)) := (contDiff_infty_iff_deriv.1 hg1).2
  have hd1 : ∀ x, HasDerivAt (deriv g) (deriv (deriv g) x) x := fun x =>
    (hg1.differentiable (by simp) x).hasDerivAt
  have hF : ∀ x θ : ℝ, HasDerivAt
      (fun x : ℝ => (1 / 2 : ℝ) • (deriv g (m + θ * x) + deriv g (m - θ * x)))
      (x • (θ ^ 2) • centralMean (deriv (deriv g)) m (θ * x)) x := by
    intro x θ
    have h2 : HasDerivAt (fun x : ℝ => m + θ * x) θ x := by
      simpa using ((hasDerivAt_id x).const_mul θ).const_add m
    have h3 : HasDerivAt (fun x : ℝ => m - θ * x) (-θ) x := by
      simpa using ((hasDerivAt_id x).const_mul θ).const_sub m
    have h4 := (((hd1 (m + θ * x)).scomp x h2).add ((hd1 (m - θ * x)).scomp x h3)).const_smul
      (1 / 2 : ℝ)
    have h5 : (1 / 2 : ℝ) • (θ • deriv (deriv g) (m + θ * x) + -θ • deriv (deriv g) (m - θ * x)) =
        x • (θ ^ 2) • centralMean (deriv (deriv g)) m (θ * x) := by
      have h6 := sub_eq_smul_centralMean hg2 m (θ * x)
      rw [neg_smul, ← sub_eq_add_neg, ← smul_sub, h6]
      simp only [smul_smul]
      congr 1
      ring
    rw [← h5]
    exact h4
  have hFc : ∀ x : ℝ, Continuous fun θ : ℝ =>
      (1 / 2 : ℝ) • (deriv g (m + θ * x) + deriv g (m - θ * x)) := by
    intro x
    have := hg1.continuous
    fun_prop
  have hF' : Continuous (Function.uncurry fun x θ : ℝ =>
      x • (θ ^ 2) • centralMean (deriv (deriv g)) m (θ * x)) := by
    have h7 : Continuous fun q : ℝ × ℝ => centralMean (deriv (deriv g)) q.1 q.2 :=
      (contDiff_centralMean_curve hg2).continuous
    have h8 : Continuous fun p : ℝ × ℝ => centralMean (deriv (deriv g)) m (p.2 * p.1) :=
      h7.comp (continuous_const.prodMk (continuous_snd.mul continuous_fst))
    exact continuous_fst.smul ((continuous_snd.pow 2).smul h8)
  have key := SmoothDivision.hasDerivAt_intervalIntegral_of_continuous hF hFc hF' 0 1 d
  have h9 : (∫ θ in (0 : ℝ)..1, d • (θ ^ 2) • centralMean (deriv (deriv g)) m (θ * d)) =
      d • centralThird g m d := by
    rw [centralThird, intervalIntegral.integral_smul]
  rw [← h9]
  exact key

/-- The sum of the velocities of a smooth curve at the two ends of an interval is twice the
central mean plus a term of second order in the half-length. -/
theorem add_eq_centralMean_add [CompleteSpace E] {g : ℝ → E} (hg : ContDiff ℝ ∞ g) (m d : ℝ) :
    deriv g (m + d) + deriv g (m - d) =
      (2 : ℝ) • centralMean g m d + (2 * d ^ 2) • centralThird g m d := by
  have hd : ∀ x, HasDerivAt g (deriv g x) x := fun x =>
    (hg.differentiable (by simp) x).hasDerivAt
  -- differentiate `x • centralMean g m x = (1 / 2) • (g (m + x) - g (m - x))` in two ways
  have h1 : HasDerivAt (fun x : ℝ => x • centralMean g m x)
      (d • d • centralThird g m d + (1 : ℝ) • centralMean g m d) d :=
    (hasDerivAt_id d).smul (hasDerivAt_centralMean hg m d)
  have h2 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) • (g (m + x) - g (m - x)))
      ((1 / 2 : ℝ) • (deriv g (m + d) + deriv g (m - d))) d := by
    have h5 := (((hd (m + d)).comp_const_add m d).sub
      ((hd (m - d)).comp_const_sub m d)).const_smul (1 / 2 : ℝ)
    rw [sub_neg_eq_add] at h5
    exact h5
  have h6 : (fun x : ℝ => x • centralMean g m x) =
      fun x : ℝ => (1 / 2 : ℝ) • (g (m + x) - g (m - x)) := by
    funext x
    rw [sub_eq_smul_centralMean hg, smul_smul]
    congr 1
    ring
  rw [h6] at h1
  have h7 := h2.unique h1
  have h8 : deriv g (m + d) + deriv g (m - d) =
      (2 : ℝ) • ((1 / 2 : ℝ) • (deriv g (m + d) + deriv g (m - d))) := by
    rw [smul_smul]
    norm_num
  rw [h8, h7, smul_add, one_smul, add_comm]
  congr 1
  simp only [smul_smul]
  congr 1
  ring

/-- The derivative of the central mean with respect to the midpoint is the central mean of the
derivative. -/
theorem hasDerivAt_centralMean_left [CompleteSpace E] {g : ℝ → E} (hg : ContDiff ℝ ∞ g)
    (m d : ℝ) : HasDerivAt (fun m => centralMean g m d) (centralMean (deriv g) m d) m := by
  have hg1 : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hg).2
  have hd0 : ∀ x, HasDerivAt g (deriv g x) x := fun x =>
    (hg.differentiable (by simp) x).hasDerivAt
  rcases eq_or_ne d 0 with rfl | hd
  · simp only [centralMean_zero]
    exact (hg1.differentiable (by simp) m).hasDerivAt
  · have h1 : (fun m => centralMean g m d) = fun m => (2 * d)⁻¹ • (g (m + d) - g (m - d)) := by
      funext x
      rw [sub_eq_smul_centralMean hg, smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hd),
        one_smul]
    have h2 : centralMean (deriv g) m d = (2 * d)⁻¹ • (deriv g (m + d) - deriv g (m - d)) := by
      rw [sub_eq_smul_centralMean hg1, smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hd),
        one_smul]
    rw [h1, h2]
    exact (((hd0 (m + d)).comp_add_const m d).sub ((hd0 (m - d)).comp_sub_const m d)).const_smul _

/-- The velocity of a smooth curve at the upper end point in terms of the central terms. -/
theorem deriv_add_eq [CompleteSpace E] {g : ℝ → E} (hg : ContDiff ℝ ∞ g) (m d : ℝ) :
    deriv g (m + d) = centralMean g m d + (d ^ 2) • centralThird g m d +
      d • centralMean (deriv g) m d := by
  have hg1 : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hg).2
  have h1 := add_eq_centralMean_add hg m d
  have h2 := sub_eq_smul_centralMean hg1 m d
  have h3 : deriv g (m + d) = (1 / 2 : ℝ) • ((deriv g (m + d) + deriv g (m - d)) +
      (deriv g (m + d) - deriv g (m - d))) := by
    rw [add_add_sub_cancel, ← two_smul ℝ, smul_smul]
    norm_num
  rw [h3, h1, h2]
  simp only [smul_add, smul_smul]
  congr 1
  · congr 1
    · norm_num
    · congr 1
      ring
  · congr 1
    ring

/-- The velocity of a smooth curve at the lower end point in terms of the central terms. -/
theorem deriv_sub_eq [CompleteSpace E] {g : ℝ → E} (hg : ContDiff ℝ ∞ g) (m d : ℝ) :
    deriv g (m - d) = centralMean g m d + (d ^ 2) • centralThird g m d -
      d • centralMean (deriv g) m d := by
  have hg1 : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hg).2
  have h1 := deriv_add_eq hg m d
  have h2 := sub_eq_smul_centralMean hg1 m d
  have h3 : deriv g (m - d) = deriv g (m + d) - (deriv g (m + d) - deriv g (m - d)) := by
    abel
  rw [h3, h2, h1, mul_smul, two_smul]
  abel

end Central

end Reidemeister.Smooth
