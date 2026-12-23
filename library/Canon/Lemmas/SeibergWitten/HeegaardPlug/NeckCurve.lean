/-
The curves from edges to handles, and the vectors that follow them, in the neck.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuideVector

/-!
# The curve from an edge to a handle, in the neck

Behind the front we measure the time from the handle on, in units of the size of the handle. Then
the curve from an edge to the handle and the vector that follows it are given by functions that do
not depend on the size, except for small terms.

## Main definitions

* `SeibergWitten.HeegaardPlug.neckFade`: the factor by which the curve is brought to the line `0`.
* `SeibergWitten.HeegaardPlug.neckArea`: the integral that gives the second coordinate of the curve.
* `SeibergWitten.HeegaardPlug.neckAngle`: the angle by which the lines have to turn.

## Main results

* `SeibergWitten.HeegaardPlug.edgeCurve_eq`: the curve.
* `SeibergWitten.HeegaardPlug.vector_edgeGuide`: the vector.
-/

open Complex MeasureTheory Set
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The factor by which the curve is brought to the line `0`, at the distance `r` from the
handle. -/
def neckFade (d r : ℝ) : ℝ := Real.smoothTransition ((r - 1) / (d - 2))

/-- The integral of the squares of the factors `S`, as far as the curve is not on the line `0`. -/
def neckArea (S : ℝ → ℝ) (d r : ℝ) : ℝ := ∫ x in 0..r, neckFade d x * S x ^ 2

/-- The part of the vector along the lines, before it gets the length one. -/
def neckRun (S : ℝ → ℝ) (μ d : ℝ) (θ : ℝ → ℝ) (y : ℝ × ℝ) : ℝ :=
  1 + μ ^ 2 * ((neckFade d y.2 * S y.2 * deriv θ y.1) ^ 2 -
    θ y.1 * deriv (deriv θ) y.1 * (deriv (neckFade d) y.2 * neckArea S d y.2))

/-- The tangent of the angle by which the lines turn in the neck. -/
def neckTangent (S : ℝ → ℝ) (μ d : ℝ) (θ : ℝ → ℝ) (y : ℝ × ℝ) : ℝ :=
  (S y.2 * deriv (neckFade d) y.2 * θ y.1 +
    μ ^ 2 * deriv (deriv θ) y.1 * neckArea S d y.2 * (S y.2)⁻¹) * (neckRun S μ d θ y)⁻¹

/-- The angle by which the lines turn in the neck. -/
def neckAngle (S : ℝ → ℝ) (μ d : ℝ) (θ : ℝ → ℝ) (y : ℝ × ℝ) : ℝ :=
  Real.arctan (neckTangent S μ d θ y)

variable {σ κ ℓ μ d D s t : ℝ} {C : ℕ → ℝ} {S : ℝ → ℝ} {ν : ℂ × ℝ → ℂ} {f : ℝ × ℝ → ℂ}

/-- The factor is smooth. -/
theorem contDiff_neckFade (d : ℝ) : ContDiff ℝ ∞ (neckFade d) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The derivative of the integral. -/
theorem hasDerivAt_neckArea (hS : ContDiff ℝ ∞ S) (d r : ℝ) :
    HasDerivAt (neckArea S d) (neckFade d r * S r ^ 2) r := by
  have h1 : Continuous fun r => neckFade d r * S r ^ 2 :=
    (contDiff_neckFade d).continuous.mul (hS.continuous.pow 2)
  exact intervalIntegral.integral_hasDerivAt_right (h1.intervalIntegrable _ _)
    (h1.stronglyMeasurableAtFilter _ _) h1.continuousAt

/-- The integral is smooth. -/
theorem contDiff_neckArea (hS : ContDiff ℝ ∞ S) (d : ℝ) : ContDiff ℝ ∞ (neckArea S d) := by
  refine contDiff_infty_iff_deriv.2 ⟨fun r => (hasDerivAt_neckArea hS d r).differentiableAt, ?_⟩
  rw [funext fun r => (hasDerivAt_neckArea hS d r).deriv]
  exact (contDiff_neckFade d).mul (hS.pow 2)

/-- The integral of the height, as far as the curve is not on the line `0`. -/
theorem integral_neckHeight (hμ : 0 < μ) (t : ℝ) :
    ∫ x in t..D, neckCut μ d D x * neckHeight S μ D x = μ ^ 3 * neckArea S d ((D - t) / μ) := by
  have h1 := intervalIntegral.integral_comp_sub_div
    (fun r => neckFade d r * (μ ^ 2 * S r ^ 2)) hμ.ne' (D / μ) (a := t) (b := D)
  simp only [← sub_div, sub_self] at h1
  rw [neckArea, ← intervalIntegral.integral_const_mul]
  refine h1.trans ?_
  rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
  congr 1 with r
  ring

/-- The curve behind the front. -/
theorem edgeCurve_eq (hμ : 0 < μ) (ht : μ ≤ t) (htD : t ≤ D) :
    edgeCurve σ μ d D (stripTurn μ ν (neckHeight S μ D)) f (s, t) =
      ⟨neckFade d ((D - t) / μ) * (f (s, 0)).re,
        σ * deriv (fun s => (f (s, 0)).re) s * (μ ^ 3 * neckArea S d ((D - t) / μ))⟩ := by
  rw [edgeCurve_eq_of_ge hμ ht htD, integral_neckHeight hμ, mk_eq_add_mul_I,
    show neckCut μ d D t = neckFade d ((D - t) / μ) from rfl]
  push_cast
  ring

/-- **The vector that follows the curve** behind the front. -/
theorem vector_edgeGuide (w : ℝ) (hf : IsEdge σ κ ℓ C ν f) (hℓ : 0 < ℓ) (hσ : σ ^ 2 = 1)
    (hμ : 0 < μ) (ht : t ∈ Ioo μ D) (hS : ContDiff ℝ ∞ S) (hS0 : 0 < S ((D - t) / μ))
    (hN : 0 < neckRun S μ d (fun s => (f (s, 0)).re) (s, (D - t) / μ)) :
    let β := neckAngle S μ d (fun s => (f (s, 0)).re) (s, (D - t) / μ)
    (edgeGuide w σ μ d D ν (neckHeight S μ D) f).vector (s, t) =
      (((-Real.sin β / (μ * S ((D - t) / μ)) : ℝ) : ℂ), Real.cos β) := by
  intro β
  have h1 : (edgeGuide w σ μ d D ν (neckHeight S μ D) f).turn
      ((edgeGuide w σ μ d D ν (neckHeight S μ D) f).curve (s, t), t) = neckHeight S μ D t * I :=
    if_neg ht.1.not_gt
  obtain ⟨h2, h3⟩ := hf.fderiv_edgeCurve (d := d) hℓ hμ (contDiff_neckHeight hS).continuous
    (x := (s, t)) ht
  have h4 : deriv (neckCut μ d D) t = -(deriv (neckFade d) ((D - t) / μ) / μ) := by
    have h5 : HasDerivAt (fun t => (D - t) / μ) (-1 / μ) t := by
      simpa using ((hasDerivAt_id t).const_sub D).div_const μ
    have h6 := ((contDiff_neckFade d).differentiable (by simp) ((D - t) / μ)).hasDerivAt
    refine (h6.comp t h5).deriv.trans ?_
    ring
  rw [integral_neckHeight hμ] at h2
  rw [h4] at h3
  rw [show neckCut μ d D t = neckFade d ((D - t) / μ) from rfl] at h2 h3
  simp only [Guide.vector]
  rw [h1]
  simp only [edgeGuide]
  rw [h2, h3]
  set θ : ℝ → ℝ := fun s => (f (s, 0)).re
  set r := (D - t) / μ
  set A := S r * deriv (neckFade d) r * θ s +
    μ ^ 2 * deriv (deriv θ) s * neckArea S d r * (S r)⁻¹ with hA
  set N := neckRun S μ d θ (s, r) with hN'
  have h5 : neckHeight S μ D t = (μ * S r) ^ 2 := by rw [neckHeight, mul_pow]
  have h6 (v : ℂ × ℝ) (hv : v = (((-A / (μ * S r) : ℝ) : ℂ), N)) :
      (√(turnSq (neckHeight S μ D t * I) v))⁻¹ • v =
        (((-Real.sin β / (μ * S r) : ℝ) : ℂ), Real.cos β) := by
    have h7 : turnSq (neckHeight S μ D t * I) v = N ^ 2 * (1 + (A * N⁻¹) ^ 2) := by
      rw [turnSq_mul_I (h5 ▸ pow_ne_zero 2 (mul_pos hμ hS0).ne'), hv, h5]
      simp only [ofReal_re, ofReal_im]
      field_simp
      ring
    have h8 : β = Real.arctan (A * N⁻¹) := rfl
    rw [h7, Real.sqrt_mul (sq_nonneg N), Real.sqrt_sq hN.le, hv, h8, Real.sin_arctan,
      Real.cos_arctan]
    have h9 : √(1 + (A * N⁻¹) ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    refine Prod.ext ?_ ?_
    · rw [Prod.smul_fst, real_smul, ← ofReal_mul]
      congr 1
      field_simp
    · rw [Prod.smul_snd, smul_eq_mul]
      field_simp
  generalize hG : μ ^ 3 * neckArea S d r = G
  refine h6 _ (Prod.ext (Complex.ext ?_ ?_) ?_)
  · rw [ofReal_re, hA]
    simp [quarterTurn]
    rw [h5, ← hG]
    field_simp
    linear_combination (-(μ ^ 2 * deriv (deriv θ) s * neckArea S d r)) * hσ
  · rw [ofReal_im]
    simp [quarterTurn]
    ring
  · rw [hN', neckRun]
    simp
    rw [h5, ← hG]
    field_simp
    linear_combination (neckFade d r ^ 2 * S r ^ 2 * deriv θ s ^ 2 -
      deriv (neckFade d) r * θ s * deriv (deriv θ) s * neckArea S d r) * μ ^ 2 * hσ

end SeibergWitten.HeegaardPlug
