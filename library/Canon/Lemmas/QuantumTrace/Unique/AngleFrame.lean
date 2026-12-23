/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Unique.AngleBand

/-!
# The frame of a band in the plane of barycentric directions

Pointwise algebra behind the angle which the transversal of a band over a diagram makes with
the vertical.  Along the core of the band, `v` is the velocity of the core in barycentric
coordinates and `e` the derivative of its height, `(w, ζ)` is the transversal derivative of the
band, and `μ` is the factor by which the shadow of an angle band (`Skein.angleShadow`) is
scaled.  In the plane of directions (the vectors whose coordinates add up to zero) `v` and its
quarter turn `Skein.baryTurn v` are orthogonal, and the quarter turn has `3` times the square
norm of `v`; so `w` is expanded along the two, and the polar form of the two coefficients gives
the transversal derivative of the angle band as a combination of `(v, e)` and `(w, ζ)`.

## Main results

* `Skein.sum_sq_smul_eq`: the expansion of a direction along `v` and `baryTurn v`.
* `Skein.angleFrame_eq`: the frame equation, from the polar form of the two coefficients.
* `Skein.angleFrame_ne_zero`: the two coefficients do not vanish together when `(v, e)` and
  `(w, ζ)` are independent.
-/

namespace Skein

/-- In the plane of directions (coordinates adding up to zero) `v` and its quarter turn are
orthogonal and `|baryTurn v|² = 3 |v|²`: the expansion of `w`. -/
theorem sum_sq_smul_eq {v w : Fin 3 → ℝ} (hv : v 0 + v 1 + v 2 = 0) (hw : w 0 + w 1 + w 2 = 0) :
    (∑ i, v i ^ 2) • w =
      (∑ i, w i * v i) • v + ((∑ i, w i * baryTurn v i) / 3) • baryTurn v := by
  have hv2 : v 2 = -v 0 - v 1 := by linarith
  have hw2 : w 2 = -w 0 - w 1 := by linarith
  funext i
  fin_cases i <;>
    simp only [baryTurn, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd, Fin.isValue, zero_add, hv2,
      hw2] <;>
    ring

/-- **The frame equation.** -/
theorem angleFrame_eq {v w : Fin 3 → ℝ} {e ζ μ R θ : ℝ} (hv : v 0 + v 1 + v 2 = 0)
    (hw : w 0 + w 1 + w 2 = 0) (hR : 0 < R)
    (hp : μ * ((∑ i, v i ^ 2) * ζ - (∑ i, w i * v i) * e) = R * Real.cos θ)
    (hq : (∑ i, w i * baryTurn v i) / 3 = R * Real.sin θ) :
    (((Real.sin θ * μ) • baryTurn v, Real.cos θ) : (Fin 3 → ℝ) × ℝ) =
      (-(μ * ∑ i, w i * v i) / R) • ((v, e) : (Fin 3 → ℝ) × ℝ) +
        (μ * (∑ i, v i ^ 2) / R) • ((w, ζ) : (Fin 3 → ℝ) × ℝ) := by
  have hR' : R ≠ 0 := hR.ne'
  have hexp := sum_sq_smul_eq hv hw
  rw [hq] at hexp
  refine Prod.ext ?_ ?_
  · have hw' : (μ * (∑ i, v i ^ 2) / R) • w = (μ / R) • ((∑ i, v i ^ 2) • w) := by
      rw [smul_smul]
      congr 1
      ring
    simp only [Prod.smul_mk, Prod.mk_add_mk]
    rw [hw', hexp, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
    have h1 : -(μ * ∑ i, w i * v i) / R + μ / R * ∑ i, w i * v i = 0 := by ring
    have h2 : μ / R * (R * Real.sin θ) = Real.sin θ * μ := by field_simp
    rw [h1, h2, zero_smul, zero_add]
  · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    field_simp
    linear_combination -hp

/-- The direction of the frame does not vanish when velocity and transversal are independent. -/
theorem angleFrame_ne_zero {v w : Fin 3 → ℝ} {e ζ μ : ℝ} (hv : v 0 + v 1 + v 2 = 0)
    (hw : w 0 + w 1 + w 2 = 0) (hμ : μ ≠ 0) (hne : ∃ i, v i ≠ 0)
    (hind : ∀ a b : ℝ, a • ((v, e) : (Fin 3 → ℝ) × ℝ) + b • ((w, ζ) : (Fin 3 → ℝ) × ℝ) = 0 →
      b = 0) :
    μ * ((∑ i, v i ^ 2) * ζ - (∑ i, w i * v i) * e) ≠ 0 ∨
      (∑ i, w i * baryTurn v i) / 3 ≠ 0 := by
  by_contra hcon
  obtain ⟨hp, hq⟩ := not_or.mp hcon
  rw [not_not] at hp hq
  have hexp := sum_sq_smul_eq hv hw
  rw [hq, zero_smul, add_zero] at hexp
  have hζ : (∑ i, v i ^ 2) * ζ - (∑ i, w i * v i) * e = 0 :=
    (mul_eq_zero.mp hp).resolve_left hμ
  have hzero : (∑ i, v i ^ 2 : ℝ) = 0 := by
    refine hind (-(∑ i, w i * v i)) _ (Prod.ext ?_ ?_)
    · simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.fst_zero]
      rw [hexp, neg_smul, neg_add_cancel]
    · simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.snd_zero, smul_eq_mul]
      linear_combination hζ
  obtain ⟨i, hi⟩ := hne
  exact hi <| (pow_eq_zero_iff two_ne_zero).mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (v j)).mp hzero i (Finset.mem_univ i)

end Skein
