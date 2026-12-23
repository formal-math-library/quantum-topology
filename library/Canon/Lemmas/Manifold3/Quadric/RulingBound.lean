/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold3.Quadric.PoleParam

/-!
# The two pole parametrisations stay nearly opposite

The points `northParam (q₀, q₁)` and `southParam (q₂, q₃)` of the sphere are `(p, 1)/r` and
`(p', -1)/r'`, where `p = (q₀ - 4/5, q₁ - 3/5)/16`, `p' = (q₂ - 2/5, q₃ - 1/5)/16`,
`r² = 1 + |p|²` and `r'² = 1 + |p'|²`.  For `q` at distance less than `2` from
`(4/5, 3/5, 2/5, 1/5)` one has `|p|² + |p'|² < 1/64`, so `p ⬝ p' < 1/128` and `r r' < 129/128`,
and the scalar product `(p ⬝ p' - 1)/(r r')` of the two points is less than `-15/17`.

## Main results

* `Manifold3.Quadric.northParam_mul_southParam_lt`: the bound `-15/17` of the scalar product.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3

namespace Quadric

/-- For two vectors `p = (a, b)` and `p' = (c, d)` of the plane with `|p|² + |p'|² < 1/64`, the
unit vectors `(p, 1)/√(1 + |p|²)` and `(p', -1)/√(1 + |p'|²)` of `ℝ³` have scalar product less
than `-15/17`. -/
theorem inv_sqrt_mul_inv_sqrt_lt {a b c d : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 < 1 / 64) :
    (√(1 + a ^ 2 + b ^ 2))⁻¹ * a * ((√(1 + c ^ 2 + d ^ 2))⁻¹ * c) +
        (√(1 + a ^ 2 + b ^ 2))⁻¹ * b * ((√(1 + c ^ 2 + d ^ 2))⁻¹ * d) +
      (√(1 + a ^ 2 + b ^ 2))⁻¹ * 1 * ((√(1 + c ^ 2 + d ^ 2))⁻¹ * (-1)) < -(15 / 17) := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = √(1 + a ^ 2 + b ^ 2) := ⟨_, rfl⟩
  obtain ⟨r', hr'⟩ : ∃ r' : ℝ, r' = √(1 + c ^ 2 + d ^ 2) := ⟨_, rfl⟩
  have hr2 : r ^ 2 = 1 + a ^ 2 + b ^ 2 := by
    rw [hr]
    exact Real.sq_sqrt (by positivity)
  have hr2' : r' ^ 2 = 1 + c ^ 2 + d ^ 2 := by
    rw [hr']
    exact Real.sq_sqrt (by positivity)
  have hr0 : 0 < r := by
    rw [hr]
    exact Real.sqrt_pos.2 (by positivity)
  have hr0' : 0 < r' := by
    rw [hr']
    exact Real.sqrt_pos.2 (by positivity)
  rw [← hr, ← hr']
  have h1 : r⁻¹ * a * (r'⁻¹ * c) + r⁻¹ * b * (r'⁻¹ * d) + r⁻¹ * 1 * (r'⁻¹ * (-1)) =
      (a * c + b * d - 1) / (r * r') := by
    field_simp
    ring
  rw [h1, div_lt_iff₀ (mul_pos hr0 hr0')]
  nlinarith [sq_nonneg (r - r'), sq_nonneg (a - c), sq_nonneg (b - d)]

/-- **The two pole parametrisations stay nearly opposite**: for `q` at distance less than `2`
from `(4/5, 3/5, 2/5, 1/5)`, the scalar product of the points `northParam (q₀, q₁)` and
`southParam (q₂, q₃)` of the sphere is less than `-15/17`. -/
theorem northParam_mul_southParam_lt {q : EuclideanSpace ℝ (Fin 4)}
    (hq : (q 0 - 4 / 5) ^ 2 + (q 1 - 3 / 5) ^ 2 + (q 2 - 2 / 5) ^ 2 + (q 3 - 1 / 5) ^ 2 < 4) :
    (northParam !₂[q 0, q 1] : EuclideanSpace ℝ (Fin 3)) 0 *
          (southParam !₂[q 2, q 3] : EuclideanSpace ℝ (Fin 3)) 0 +
        (northParam !₂[q 0, q 1] : EuclideanSpace ℝ (Fin 3)) 1 *
          (southParam !₂[q 2, q 3] : EuclideanSpace ℝ (Fin 3)) 1 +
        (northParam !₂[q 0, q 1] : EuclideanSpace ℝ (Fin 3)) 2 *
          (southParam !₂[q 2, q 3] : EuclideanSpace ℝ (Fin 3)) 2 < -(15 / 17) := by
  rw [coe_northParam, coe_southParam]
  exact inv_sqrt_mul_inv_sqrt_lt (a := (q 0 - 4 / 5) / 16) (b := (q 1 - 3 / 5) / 16)
    (c := (q 2 - 2 / 5) / 16) (d := (q 3 - 1 / 5) / 16) (by linarith)

end Quadric

end Manifold3
