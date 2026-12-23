/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Straightening between two lines of a chart at fixed level: the plan view

Let `Λ` (the level) and `Y` be two real functions on a convex set `R` of the plane of the
coordinates `q = (x₀, x₁)` of a chart.  The *straightening* at the rate `ϑ` replaces `Y q` by its
convex combination with the point, ruled by `x₁`, of the segment from `y₁` (over the line
`x₁ = -1`) to `y₀` (over the line `x₁ = 1`); the level is kept.  If the mixed Jacobians of `Λ`
and `Y` on `R` are positive and `Λ` varies with `x₀` in the direction of `y₀ - y₁`, then for
every rate which is a function of the level with values in `[0, 1]` the map
`q ↦ (Λ q, straightened Y)` is injective on `R`, and it is an immersion.  So a curve of `R`
which is embedded stays embedded, in the plane of the level and the second coordinate, while
it is straightened.

## Main definitions

* `Skein.Bigon.straightenY Y y₀ y₁ ϑ`: the straightened second coordinate.

## Main statements

* `Skein.Bigon.injOn_prodMk_of_mixedJacobian_ne_zero`: a pair of functions on a convex set of
  the plane whose mixed Jacobians do not vanish is injective (two mean value theorems).
* `Skein.Bigon.injOn_straighten`: the plan view of the straightening is injective.
* `Skein.Bigon.straighten_deriv_ne_zero`: it is immersed.
-/

open Set

noncomputable section

namespace Skein.Bigon

/-- A pair of real functions on a convex set of the plane whose *mixed Jacobians* do not vanish
(the determinant of the derivative of the first at one point and of the derivative of the second
at another point) is injective. -/
theorem injOn_prodMk_of_mixedJacobian_ne_zero {R : Set (ℝ × ℝ)} (hR : Convex ℝ R)
    {ℓ W : ℝ × ℝ → ℝ} {ℓ' W' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ}
    (hℓ : ∀ q ∈ R, HasFDerivWithinAt ℓ (ℓ' q) R q)
    (hW : ∀ q ∈ R, HasFDerivWithinAt W (W' q) R q)
    (h : ∀ ξ ∈ R, ∀ η ∈ R, ℓ' ξ (1, 0) * W' η (0, 1) - ℓ' ξ (0, 1) * W' η (1, 0) ≠ 0) :
    InjOn (fun q => (ℓ q, W q)) R := by
  intro q hq q' hq' heq
  obtain ⟨ξ, hξ, h1⟩ := domain_mvt hℓ hR hq hq'
  obtain ⟨η, hη, h2⟩ := domain_mvt hW hR hq hq'
  have e1 : ℓ q' - ℓ q = 0 := by rw [(Prod.mk.inj heq).1, sub_self]
  have e2 : W q' - W q = 0 := by rw [(Prod.mk.inj heq).2, sub_self]
  rw [e1] at h1
  rw [e2] at h2
  have hξR := hR.segment_subset hq hq' hξ
  have hηR := hR.segment_subset hq hq' hη
  have hd : q' - q = (q'.1 - q.1) • ((1 : ℝ), (0 : ℝ)) + (q'.2 - q.2) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hd, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1 h2
  have hne := h ξ hξR η hηR
  have hb : q'.2 - q.2 = 0 := by
    by_contra hb
    apply hne
    have : (q'.2 - q.2) * (ℓ' ξ (1, 0) * W' η (0, 1) - ℓ' ξ (0, 1) * W' η (1, 0)) = 0 := by
      linear_combination (ℓ' ξ (1, 0)) * h2.symm - (W' η (1, 0)) * h1.symm
    exact (mul_eq_zero.1 this).resolve_left hb
  have ha : q'.1 - q.1 = 0 := by
    by_contra ha
    apply hne
    have : (q'.1 - q.1) * (ℓ' ξ (1, 0) * W' η (0, 1) - ℓ' ξ (0, 1) * W' η (1, 0)) = 0 := by
      linear_combination (W' η (0, 1)) * h1.symm - (ℓ' ξ (0, 1)) * h2.symm
    exact (mul_eq_zero.1 this).resolve_left ha
  exact Prod.ext (by linarith) (by linarith)

/-- The second coordinate of a point `q = (x₀, x₁)` of the chart, *straightened* at the rate
`ϑ` towards the segment from `y₁` (over the line `x₁ = -1`) to `y₀` (over the line `x₁ = 1`):
the convex combination of `Y q` and of the point of the segment ruled by `x₁`. -/
def straightenY (Y : ℝ × ℝ → ℝ) (y₀ y₁ ϑ : ℝ) (q : ℝ × ℝ) : ℝ :=
  (1 - ϑ) * Y q + ϑ * ((1 - q.2) / 2 * y₁ + (1 + q.2) / 2 * y₀)

/-- The derivative of the straightened second coordinate, at a constant rate. -/
theorem hasFDerivWithinAt_straightenY {R : Set (ℝ × ℝ)} {Y : ℝ × ℝ → ℝ}
    {Y' : ℝ × ℝ →L[ℝ] ℝ} {q : ℝ × ℝ} (hY : HasFDerivWithinAt Y Y' R q) (y₀ y₁ ϑ : ℝ) :
    HasFDerivWithinAt (straightenY Y y₀ y₁ ϑ)
      ((1 - ϑ) • Y' + (ϑ * ((y₀ - y₁) / 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) R q := by
  have h2 : HasFDerivWithinAt (fun q : ℝ × ℝ => (1 - q.2) / 2 * y₁ + (1 + q.2) / 2 * y₀)
      (((y₀ - y₁) / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) R q := by
    have hs : HasFDerivWithinAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) R q :=
      hasFDerivWithinAt_snd
    have h3 := (hs.const_mul ((y₀ - y₁) / 2)).const_add ((y₁ + y₀) / 2)
    have e : (fun q : ℝ × ℝ => (1 - q.2) / 2 * y₁ + (1 + q.2) / 2 * y₀) =
        fun q : ℝ × ℝ => (y₁ + y₀) / 2 + (y₀ - y₁) / 2 * q.2 := by
      funext q
      ring
    rw [e]
    exact h3
  have h4 := (hY.const_mul (1 - ϑ)).add (h2.const_mul ϑ)
  have e' : ((1 - ϑ) • Y' + ϑ • ((y₀ - y₁) / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) =
      ((1 - ϑ) • Y' + (ϑ * ((y₀ - y₁) / 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    rw [smul_smul]
  rw [← e']
  exact h4

/-- **The plan view of the straightening is injective.**  Let the level `Λ` and the second
coordinate `Y` of a chart have, on a convex set `R` of the chart, positive mixed Jacobians, and
let the level vary along the first coordinate in the direction in which `y₀ - y₁` has the sign
of `∂Λ/∂x₀`.  Then for every rate which is a function with values in `[0, 1]` of the level, the
map `q ↦ (Λ q, straightened second coordinate)` is injective on `R`. -/
theorem injOn_straighten {R : Set (ℝ × ℝ)} (hR : Convex ℝ R) {Λ Y : ℝ × ℝ → ℝ}
    {Λ' Y' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ} (hΛ : ∀ q ∈ R, HasFDerivWithinAt Λ (Λ' q) R q)
    (hY : ∀ q ∈ R, HasFDerivWithinAt Y (Y' q) R q) {y₀ y₁ : ℝ}
    (hJ : ∀ ξ ∈ R, ∀ η ∈ R, 0 < Λ' ξ (1, 0) * Y' η (0, 1) - Λ' ξ (0, 1) * Y' η (1, 0))
    (hL : ∀ ξ ∈ R, 0 < Λ' ξ (1, 0) * (y₀ - y₁)) {ϑ : ℝ → ℝ} (hϑ : ∀ v, ϑ v ∈ Icc (0 : ℝ) 1) :
    InjOn (fun q => (Λ q, straightenY Y y₀ y₁ (ϑ (Λ q)) q)) R := by
  intro q hq q' hq' heq
  have e1 : Λ q = Λ q' := (Prod.mk.inj heq).1
  have e2 : straightenY Y y₀ y₁ (ϑ (Λ q)) q = straightenY Y y₀ y₁ (ϑ (Λ q)) q' := by
    have h2 : straightenY Y y₀ y₁ (ϑ (Λ q)) q = straightenY Y y₀ y₁ (ϑ (Λ q')) q' :=
      (Prod.mk.inj heq).2
    rw [h2, e1]
  obtain ⟨h0, h1⟩ := hϑ (Λ q)
  refine injOn_prodMk_of_mixedJacobian_ne_zero hR hΛ
    (fun p hp => hasFDerivWithinAt_straightenY (hY p hp) y₀ y₁ (ϑ (Λ q))) (fun ξ hξ η hη => ?_)
    hq hq' (Prod.ext e1 e2)
  have hJ' := hJ ξ hξ η hη
  have hL' := hL ξ hξ
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero, add_zero]
  have key : Λ' ξ (1, 0) * ((1 - ϑ (Λ q)) * Y' η (0, 1) + ϑ (Λ q) * ((y₀ - y₁) / 2)) -
      Λ' ξ (0, 1) * ((1 - ϑ (Λ q)) * Y' η (1, 0)) =
      (1 - ϑ (Λ q)) * (Λ' ξ (1, 0) * Y' η (0, 1) - Λ' ξ (0, 1) * Y' η (1, 0)) +
        ϑ (Λ q) / 2 * (Λ' ξ (1, 0) * (y₀ - y₁)) := by ring
  rw [key]
  rcases eq_or_lt_of_le h0 with h0' | h0'
  · rw [← h0']
    simpa using hJ'.ne'
  · have : 0 < ϑ (Λ q) / 2 * (Λ' ξ (1, 0) * (y₀ - y₁)) := by positivity
    have h3 : 0 ≤ (1 - ϑ (Λ q)) * (Λ' ξ (1, 0) * Y' η (0, 1) - Λ' ξ (0, 1) * Y' η (1, 0)) :=
      mul_nonneg (by linarith) hJ'.le
    linarith

/-- **The plan view of the straightening is immersed.**  Under the hypotheses of
`injOn_straighten`, at a point `q` of `R` and for a vector `v ≠ 0`, the derivative of the level
in the direction `v` and the derivative of the straightened second coordinate, at the constant
rate `ϑ ∈ [0, 1]`, plus any multiple of the derivative of the level, do not both vanish. -/
theorem straighten_deriv_ne_zero {R : Set (ℝ × ℝ)} {Λ' Y' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ} {y₀ y₁ : ℝ}
    (hJ : ∀ ξ ∈ R, ∀ η ∈ R, 0 < Λ' ξ (1, 0) * Y' η (0, 1) - Λ' ξ (0, 1) * Y' η (1, 0))
    (hL : ∀ ξ ∈ R, 0 < Λ' ξ (1, 0) * (y₀ - y₁)) {q : ℝ × ℝ} (hq : q ∈ R) {ϑ : ℝ}
    (hϑ : ϑ ∈ Icc (0 : ℝ) 1) (k : ℝ) {v : ℝ × ℝ} (hv : v ≠ 0) :
    ¬(Λ' q v = 0 ∧
      (1 - ϑ) * Y' q v + ϑ * ((y₀ - y₁) / 2) * v.2 + k * Λ' q v = 0) := by
  rintro ⟨h1, h2⟩
  rw [h1, mul_zero, add_zero] at h2
  have hd : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have h1' : v.1 * Λ' q (1, 0) + v.2 * Λ' q (0, 1) = 0 := by
    rw [hd, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1
    simpa using h1
  have hY : Y' q v = v.1 * Y' q (1, 0) + v.2 * Y' q (0, 1) := by
    conv_lhs => rw [hd, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hY] at h2
  have hJ' := hJ q hq q hq
  have hL' := hL q hq
  set D : ℝ := (1 - ϑ) * (Λ' q (1, 0) * Y' q (0, 1) - Λ' q (0, 1) * Y' q (1, 0)) +
    ϑ / 2 * (Λ' q (1, 0) * (y₀ - y₁)) with hD
  have hDpos : 0 < D := by
    rcases eq_or_lt_of_le hϑ.1 with h0' | h0'
    · rw [hD, ← h0']
      simpa using hJ'
    · have : 0 < ϑ / 2 * (Λ' q (1, 0) * (y₀ - y₁)) := by positivity
      have h3 : 0 ≤ (1 - ϑ) * (Λ' q (1, 0) * Y' q (0, 1) - Λ' q (0, 1) * Y' q (1, 0)) :=
        mul_nonneg (by linarith [hϑ.2]) hJ'.le
      rw [hD]
      linarith
  have hv2 : v.2 * D = 0 := by
    rw [hD]
    linear_combination (Λ' q (1, 0)) * h2 - ((1 - ϑ) * Y' q (1, 0)) * h1'
  have hv1 : v.1 * D = 0 := by
    rw [hD]
    linear_combination ((1 - ϑ) * Y' q (0, 1) + ϑ * ((y₀ - y₁) / 2)) * h1' - (Λ' q (0, 1)) * h2
  apply hv
  exact Prod.ext ((mul_eq_zero.1 hv1).resolve_right hDpos.ne')
    ((mul_eq_zero.1 hv2).resolve_right hDpos.ne')

end Skein.Bigon

end
