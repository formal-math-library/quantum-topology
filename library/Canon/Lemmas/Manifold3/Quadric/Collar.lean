/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold3.Quadric.Basic
import Canon.Lemmas.Quaternion.AdPair

/-!
# The collar of the disc bundle of the quadric

A point of the quadric `z₁² + z₂² + z₃² = 1` is a pair `(a, b)` of orthogonal vectors of `ℝ³`
with `|a|² = 1 + |b|²`.  For two orthogonal imaginary quaternions `u`, `v` of norm one and a
real `t`, the pair `(√(1 + t²) u, t v)` is such a point, with `|b| = |t|`.  Since the pairs
`(u, v)` are the points of real projective three-space, this gives the map
`(s, ±p) ↦ (√(1 + t²) p i p̄, t p j p̄)`, `t = 1/8 - s`, of `ℝ × ℝP³` into the quadric, a
bicollar of the sphere bundle `|b| = 1/8`.

## Main definitions

* `Manifold3.Quadric.imVec`: the vector of the imaginary coordinates of a quaternion.
* `Manifold3.Quadric.collarPair`: the pair `(√(1 + t²) u, t v)`.
* `Manifold3.Quadric.collar`: the map `ℝ × ℝP³ → Space` (with `s` clipped to `[-1/16, 1/16]`).
-/

open Metric
open scoped Quaternion

noncomputable section

namespace Manifold3

namespace Quadric

/-- The vector of the three imaginary coordinates of a quaternion. -/
def imVec (q : ℍ[ℝ]) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q.imI, q.imJ, q.imK]

/-- The first coordinate of the vector of a quaternion is its coordinate along `i`. -/
@[simp]
theorem imVec_apply_zero (q : ℍ[ℝ]) : imVec q 0 = q.imI := rfl

/-- The second coordinate of the vector of a quaternion is its coordinate along `j`. -/
@[simp]
theorem imVec_apply_one (q : ℍ[ℝ]) : imVec q 1 = q.imJ := rfl

/-- The third coordinate of the vector of a quaternion is its coordinate along `k`. -/
@[simp]
theorem imVec_apply_two (q : ℍ[ℝ]) : imVec q 2 = q.imK := rfl

/-- The pair `(√(1 + t²) u, t v)` of vectors of `ℝ³` of a pair `(u, v)` of quaternions. -/
def collarPair (t : ℝ) (r : ℍ[ℝ] × ℍ[ℝ]) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (√(1 + t ^ 2) • imVec r.1, t • imVec r.2)

/-- A square root of `-1` in the quaternions is imaginary of norm one. -/
theorem re_eq_zero_and_of_mul_self {a : ℍ[ℝ]} (ha : a * a = -1) :
    a.re = 0 ∧ a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 = 1 := by
  have h1 := congrArg QuaternionAlgebra.re ha
  have h2 := congrArg QuaternionAlgebra.imI ha
  have h3 := congrArg QuaternionAlgebra.imJ ha
  have h4 := congrArg QuaternionAlgebra.imK ha
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg,
    Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one] at h1 h2 h3 h4
  have hre : a.re = 0 := by
    by_contra hne
    have hI : a.imI = 0 := by
      have : a.re * a.imI = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hne
    have hJ : a.imJ = 0 := by
      have : a.re * a.imJ = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hne
    have hK : a.imK = 0 := by
      have : a.re * a.imK = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hne
    rw [hI, hJ, hK] at h1
    nlinarith [mul_self_nonneg a.re]
  refine ⟨hre, ?_⟩
  rw [hre] at h1
  linarith

/-- The pair `(√(1 + t²) u, t v)` of two anticommuting square roots of `-1` is a point of the
region `|b| < 1/4` of the quadric when `t² < 1/16`. -/
theorem collarPair_mem_region {t : ℝ} (ht : t ^ 2 < 1 / 16) {r : ℍ[ℝ] × ℍ[ℝ]}
    (hr : r ∈ Quaternion.ImPairs) : collarPair t r ∈ region := by
  obtain ⟨ha, hb, hab⟩ := hr
  obtain ⟨ha0, ha1⟩ := re_eq_zero_and_of_mul_self ha
  obtain ⟨hb0, hb1⟩ := re_eq_zero_and_of_mul_self hb
  have h1 := congrArg QuaternionAlgebra.re hab
  simp only [Quaternion.re_mul, Quaternion.re_neg, ha0, hb0] at h1
  have hdot : r.1.imI * r.2.imI + r.1.imJ * r.2.imJ + r.1.imK * r.2.imK = 0 := by linarith
  have hs : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · simp only [collarPair, PiLp.smul_apply, smul_eq_mul, imVec_apply_zero, imVec_apply_one,
      imVec_apply_two]
    linear_combination (√(1 + t ^ 2) * t) * hdot
  · simp only [collarPair, PiLp.smul_apply, smul_eq_mul, imVec_apply_zero, imVec_apply_one,
      imVec_apply_two]
    linear_combination (r.1.imI ^ 2 + r.1.imJ ^ 2 + r.1.imK ^ 2) * hs + (1 + t ^ 2) * ha1 -
      t ^ 2 * hb1
  · simp only [collarPair, PiLp.smul_apply, smul_eq_mul, imVec_apply_zero, imVec_apply_one,
      imVec_apply_two]
    have : (t * r.2.imI) ^ 2 + (t * r.2.imJ) ^ 2 + (t * r.2.imK) ^ 2 = t ^ 2 := by
      linear_combination t ^ 2 * hb1
    rw [this]
    exact ht

/-- The parameter `1/8 - s`, with `s` clipped to `[-1/16, 1/16]`. -/
def collarParam (s : ℝ) : ℝ :=
  1 / 8 - max (-(1 / 16)) (min s (1 / 16))

/-- For `|s| < 1/16` the parameter is `1/8 - s`. -/
theorem collarParam_of_abs_lt {s : ℝ} (hs : |s| < 1 / 16) : collarParam s = 1 / 8 - s := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hs
  rw [collarParam, min_eq_left h2.le, max_eq_right h1.le]

/-- The square of the parameter is less than `1/16`. -/
theorem collarParam_sq_lt (s : ℝ) : collarParam s ^ 2 < 1 / 16 := by
  have h1 : -(1 / 16 : ℝ) ≤ max (-(1 / 16)) (min s (1 / 16)) := le_max_left _ _
  have h2 : max (-(1 / 16)) (min s (1 / 16)) ≤ (1 / 16 : ℝ) :=
    max_le (by norm_num) (min_le_right _ _)
  unfold collarParam
  nlinarith

/-- **The collar of the sphere bundle `|b| = 1/8` in the quadric**: the map
`(s, ±p) ↦ (√(1 + t²) p i p̄, t p j p̄)` with `t = 1/8 - s` (and `s` clipped to
`[-1/16, 1/16]`). -/
def collar (p : ℝ × SphereQuotient Quaternion.signSubgroup) : Space :=
  Space.mk (collarPair (collarParam p.1) (Quaternion.adPairHomeomorph p.2 : ℍ[ℝ] × ℍ[ℝ]))
    (collarPair_mem_region (collarParam_sq_lt p.1) (Quaternion.adPairHomeomorph p.2).2)

/-- The pair of vectors of a point of the collar: the pair `(√(1 + t²) u, t v)` for the parameter
`t` of the first coordinate and the pair `(u, v)` of quaternions of the second. -/
theorem collar_val (p : ℝ × SphereQuotient Quaternion.signSubgroup) :
    (collar p).val =
      collarPair (collarParam p.1) (Quaternion.adPairHomeomorph p.2 : ℍ[ℝ] × ℍ[ℝ]) :=
  Space.val_mk _ _

/-- On `|s| < 1/16` the collar is `(s, ±p) ↦ (√(1 + t²) p i p̄, t p j p̄)`, `t = 1/8 - s`. -/
theorem collar_val_mk {s : ℝ} (hs : |s| < 1 / 16) (q : sphere (0 : ℍ[ℝ]) 1) :
    (collar (s, SphereQuotient.mk Quaternion.signSubgroup q)).val =
      collarPair (1 / 8 - s) (Quaternion.adPair q) := by
  rw [collar_val, collarParam_of_abs_lt hs, Quaternion.coe_adPairHomeomorph_mk]

end Quadric

end Manifold3
