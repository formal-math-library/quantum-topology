import Canon.Lemmas.Braid.ClosedBraid.FigureEight
import Canon.Lemmas.ColoredJones.FigureEightSum
import Canon.Lemmas.ColoredJones.OfLink
import Canon.Lemmas.VolumeConjecture.FigureEightValue.Sum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The values of the coloured Jones polynomials of the figure-eight knot near a root of unity

By Habiro's formula the `N`-th coloured Jones polynomial of the figure-eight knot is
`∑_{k < N} ∏_{i = 1}^{k} (q^N + q^{-N} - q^i - q^{-i})`.  At `q = exp (2πi a / N)`, `a` real, the
factors are the real numbers `2 cos (2πa) - 2 cos (2πa i / N)`.  This file identifies their sum
of products, `VolumeConjecture.figureEightSum`, with the value of the coloured Jones
polynomial of every knot of the 3-sphere that is isotopic to the figure-eight knot.

## Main results

* `VolumeConjecture.eval₂_ofLink_figureEight`: the value at `T = exp (2πi / (4k))`, `k = N / a`, of
  the `N`-th coloured Jones polynomial of a figure-eight knot is `figureEightSum a N`.
-/

open scoped Manifold

open LaurentPolynomial

namespace VolumeConjecture

/-- For a unit `ζ` of `ℂ`, the value at `T = ζ` of the factor
`T^(4N) + T^(-4N) - T^(4i) - T^(-4i)` of Habiro's formula. -/
theorem eval₂_habiroFactor (ζ : ℂˣ) (N i : ℤ) :
    eval₂ (Int.castRingHom ℂ) ζ (T (4 * N) + T (-(4 * N)) - T (4 * i) - T (-(4 * i)) : ℤ[T;T⁻¹]) =
      (ζ : ℂ) ^ (4 * N) + (ζ : ℂ) ^ (-(4 * N)) - (ζ : ℂ) ^ (4 * i) - (ζ : ℂ) ^ (-(4 * i)) := by
  simp only [map_add, map_sub, eval₂_T, Units.val_zpow_eq_zpow_val]

/-- The value at `T = exp (2πi / (4k))`, `k = N / a`, of the `N`-th coloured Jones polynomial of a
knot of the 3-sphere that is isotopic to the figure-eight knot is the real number
`figureEightSum a N`. -/
theorem eval₂_ofLink_figureEight
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB Knot.figureEight.toSphere) {a : ℝ} (ha : a ≠ 0) {N : ℕ} (hN : N ≠ 0) :
    eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / (((N : ℝ) / a : ℝ) : ℂ) / 4))
          (Complex.exp_ne_zero _))
        (ColoredJones.ofLink K N) = ((figureEightSum a N : ℝ) : ℂ) := by
  have hcl : Braid.IsClosure (Braid.BraidGroup.mk 3
      (FreeGroup.mk [(0, true), (1, false), (0, true), (1, false)])) Knot.figureEight := by
    rw [Braid.ClosedBraid.mk_figureEightWord]
    exact Braid.ClosedBraid.isClosure_figureEight
  rw [ColoredJones.eval₂_ofLink hcl hK.symm, ColoredJones.normalized_figureEight_eq_sum, map_sum,
    figureEightSum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_prod, figureEightProd, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have e := eval₂_habiroFactor
    (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / (((N : ℝ) / a : ℝ) : ℂ) / 4))
      (Complex.exp_ne_zero _))⁻¹ N ((i : ℤ) + 1)
  rw [e]
  simp only [Units.val_inv_eq_inv_val, Units.val_mk0, ← Complex.exp_neg, ← Complex.exp_int_mul]
  rw [figureEightFactor]
  push_cast
  rw [Complex.cos, Complex.cos]
  have e1 : (4 * (N : ℂ)) * -(2 * Real.pi * Complex.I / ((N : ℂ) / a) / 4) =
      -(2 * Real.pi * a * Complex.I) := by
    field_simp
  have e2 : -(4 * (N : ℂ)) * -(2 * Real.pi * Complex.I / ((N : ℂ) / a) / 4) =
      2 * Real.pi * a * Complex.I := by
    field_simp
  have e3 : (4 * ((i : ℂ) + 1)) * -(2 * Real.pi * Complex.I / ((N : ℂ) / a) / 4) =
      -(2 * Real.pi * a * ((i : ℂ) + 1) / N * Complex.I) := by
    field_simp
  have e4 : -(4 * ((i : ℂ) + 1)) * -(2 * Real.pi * Complex.I / ((N : ℂ) / a) / 4) =
      2 * Real.pi * a * ((i : ℂ) + 1) / N * Complex.I := by
    field_simp
  rw [e1, e2, e3, e4]
  ring_nf

end VolumeConjecture
