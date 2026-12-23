/-
The points of the torus knot pushed off the Clifford torus.
-/
import Canon.Lemmas.Manifold3.TrefoilDiagram.Knot
import Canon.Lemmas.Manifold3.TrefoilDiagram.Profile

/-!
# Points pushed off the Clifford torus

The points `(cos ψ e^{2 i t}, sin ψ e^{3 i t})` with `ψ = π / 4 + δ` are the points of the torus
knot `θ₁ = 2 t`, `θ₂ = 3 t` pushed off the Clifford torus by the angle `δ`: the point with
`δ = 0` lies on the torus, a push by an angle in `(0, 1 / 2]` leads into the solid torus
`|z₁| ≤ |z₂|` and off the other one, and a push by an angle in `[-1 / 2, 0)` into the other
solid torus and off the first.  The knot `Manifold3.TrefoilDiagram.knot` consists of such
points.

## Main definitions

* `Manifold3.TrefoilDiagram.pushPoint`: the point of the torus knot at `t` pushed by `δ`.

## Main results

* `Manifold3.TrefoilDiagram.pushPoint_eq`: pushed points with small pushes coincide only for
  equal pushes and parameters that differ by a multiple of `2 π`.
* `Manifold3.TrefoilDiagram.knot_eq_pushPoint`: the knot is the torus knot pushed by the angle
  `(cos t - cos (2 π / 5)) / 4`.
-/

open Real Metric Set Topology Knot

namespace Manifold3

namespace TrefoilDiagram

/-- The point `(cos ψ e^{2 i t}, sin ψ e^{3 i t})` of the three-sphere with `ψ = π / 4 + δ`:
the point of the torus knot `θ₁ = 2 t`, `θ₂ = 3 t` at `t`, pushed off the Clifford torus by the
angle `δ`. -/
noncomputable def pushPoint (t δ : ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨torusPoint (cos (π / 4 + δ)) (sin (π / 4 + δ)) (2 * t) (3 * t),
    torusPoint.mem_sphere _ _ (cos_sq_add_sin_sq _)⟩

/-- The pushed point depends continuously on the parameter and on the push. -/
theorem continuous_pushPoint : Continuous fun p : ℝ × ℝ => pushPoint p.1 p.2 := by
  refine Continuous.subtype_mk ?_ _
  have h : ContDiff ℝ 0 fun p : ℝ × ℝ =>
      torusPoint (cos (π / 4 + p.2)) (sin (π / 4 + p.2)) (2 * p.1) (3 * p.1) :=
    torusPoint.contDiff (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  exact h.continuous

/-- The squared norms of the two complex coordinates of a pushed point differ by `sin (2 δ)`:
`|z₂|² - |z₁|² = sin (2 δ)`. -/
theorem pushPoint_sq_sub (t δ : ℝ) :
    (pushPoint t δ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
        (pushPoint t δ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 -
      ((pushPoint t δ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
        (pushPoint t δ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) = sin (2 * δ) := by
  change (sin (π / 4 + δ) * cos (3 * t)) ^ 2 + (sin (π / 4 + δ) * sin (3 * t)) ^ 2 -
    ((cos (π / 4 + δ) * cos (2 * t)) ^ 2 + (cos (π / 4 + δ) * sin (2 * t)) ^ 2) = sin (2 * δ)
  have h1 : sin (2 * δ) = -cos (2 * (π / 4 + δ)) := by
    rw [show 2 * (π / 4 + δ) = 2 * δ + π / 2 by ring, cos_add_pi_div_two, neg_neg]
  rw [h1, cos_two_mul (π / 4 + δ)]
  linear_combination sin (π / 4 + δ) ^ 2 * sin_sq_add_cos_sq (3 * t) -
    cos (π / 4 + δ) ^ 2 * sin_sq_add_cos_sq (2 * t) + sin_sq_add_cos_sq (π / 4 + δ)

/-- Two pushed points with small pushes coincide only if the pushes are equal and the
parameters differ by a multiple of `2 π`. -/
theorem pushPoint_eq {t t' δ δ' : ℝ} (hδ : |δ| ≤ 1 / 2) (hδ' : |δ'| ≤ 1 / 2)
    (h : pushPoint t δ = pushPoint t' δ') : δ = δ' ∧ ∃ k : ℤ, t - t' = k * (2 * π) := by
  have hπ := pi_gt_three
  have h1 := pushPoint_sq_sub t δ
  rw [h, pushPoint_sq_sub] at h1
  have hδ2 := abs_le.1 hδ
  have hδ2' := abs_le.1 hδ'
  have e : δ = δ' := by
    have h2 := injOn_sin ⟨by linarith [hδ2'.1], by linarith [hδ2'.2]⟩
      ⟨by linarith [hδ2.1], by linarith [hδ2.2]⟩ h1
    linarith
  subst e
  refine ⟨rfl, ?_⟩
  have hc : cos (π / 4 + δ) ≠ 0 :=
    (cos_pos_of_mem_Ioo ⟨by linarith [hδ2.1], by linarith [hδ2.2]⟩).ne'
  have hs : sin (π / 4 + δ) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (by linarith [hδ2.1]) (by linarith [hδ2.2])).ne'
  have h3 := torusPoint.eq_iff.1 (congrArg Subtype.val h)
  obtain ⟨k, hk⟩ := h3.1.resolve_left hc
  obtain ⟨l, hl⟩ := h3.2.resolve_left hs
  exact ⟨l - k, by push_cast; linarith⟩

/-- A point that is not pushed is the point of the torus knot on the Clifford torus. -/
theorem pushPoint_zero (t : ℝ) : pushPoint t 0 = cliffordAngles (2 * t) (3 * t) := by
  have h : (√2 : ℝ) / 2 = 1 / √2 := by
    rw [div_eq_div_iff two_ne_zero (Real.sqrt_pos.2 two_pos).ne', one_mul,
      Real.mul_self_sqrt zero_le_two]
  refine Subtype.ext ?_
  change torusPoint (cos (π / 4 + 0)) (sin (π / 4 + 0)) (2 * t) (3 * t) =
    torusPoint (1 / √2) (1 / √2) (2 * t) (3 * t)
  rw [add_zero, cos_pi_div_four, sin_pi_div_four, h]

/-- The knot is the torus knot pushed by the angle `(cos t - cos (2 π / 5)) / 4`. -/
theorem knot_eq_pushPoint (t : ℝ) :
    knot 0 t = pushPoint t ((cos t - cos (2 * π / 5)) / 4) :=
  Subtype.ext rfl

/-- A point pushed by an angle in `[0, 1 / 2]` lies in the solid torus `|z₁| ≤ |z₂|`. -/
theorem pushPoint_mem_lower (t : ℝ) {δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1 / 2) :
    pushPoint t δ ∈ {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2} := by
  have hπ := pi_gt_three
  have h := pushPoint_sq_sub t δ
  have h2 : 0 ≤ sin (2 * δ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [mem_ofPred_eq]
  linarith

/-- A point pushed by an angle in `[-1 / 2, 0]` lies in the solid torus `|z₂| ≤ |z₁|`. -/
theorem pushPoint_mem_upper (t : ℝ) {δ : ℝ} (h₀ : δ ≤ 0) (h₁ : -(1 / 2) ≤ δ) :
    pushPoint t δ ∈ {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2} := by
  have hπ := pi_gt_three
  have h := pushPoint_sq_sub t δ
  have h2 : sin (2 * δ) ≤ 0 :=
    sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
  rw [mem_ofPred_eq]
  linarith

/-- A point pushed by a positive angle, at most `1 / 2`, is not in the solid torus
`|z₂| ≤ |z₁|`. -/
theorem pushPoint_notMem_upper (t : ℝ) {δ : ℝ} (h₀ : 0 < δ) (h₁ : δ ≤ 1 / 2) :
    pushPoint t δ ∉ {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2} := by
  have hπ := pi_gt_three
  have h := pushPoint_sq_sub t δ
  have h2 : 0 < sin (2 * δ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [mem_ofPred_eq]
  linarith

/-- A point pushed by a negative angle, at least `-1 / 2`, is not in the solid torus
`|z₁| ≤ |z₂|`. -/
theorem pushPoint_notMem_lower (t : ℝ) {δ : ℝ} (h₀ : δ < 0) (h₁ : -(1 / 2) ≤ δ) :
    pushPoint t δ ∉ {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2} := by
  have hπ := pi_gt_three
  have h := pushPoint_sq_sub t δ
  have h2 : sin (2 * δ) < 0 := sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  rw [mem_ofPred_eq]
  linarith

end TrefoilDiagram

end Manifold3
