import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.ConeLift

/-!
# The product of forms

The coordinates of Hermitian forms of order two carry the bilinear product whose square is the
determinant. This file has its algebra, its values on the forms of points, and the compactness of
the cone forms of trace two.

## Main definitions

* `Canon.UpperHalfSpace3.formBilin`: the product as a bilinear map.
* `Canon.UpperHalfSpace3.formCLM`: the product as a continuous bilinear map.

## Main results

* `Canon.UpperHalfSpace3.formTrace_lorentzPoint`
* `Canon.UpperHalfSpace3.isCompact_coneForm`
-/

noncomputable section

open Set

namespace Canon.UpperHalfSpace3

/-- The product, as a bilinear map. -/
def formBilin : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ formInner (fun x y z => by simp [formInner]; ring)
    (fun c x y => by simp [formInner]; ring) (fun x y z => by simp [formInner]; ring)
    fun c x y => by simp [formInner]; ring

/-- The bilinear map is the product. -/
@[simp]
theorem formBilin_apply (x y : Fin 4 → ℝ) : formBilin x y = formInner x y :=
  rfl

/-- The product is linear in its second argument. -/
theorem formInner_add_right (x y z : Fin 4 → ℝ) :
    formInner x (y + z) = formInner x y + formInner x z := (formBilin x).map_add y z

/-- The product is linear in its second argument. -/
theorem formInner_smul_right (c : ℝ) (x y : Fin 4 → ℝ) :
    formInner x (c • y) = c * formInner x y := (formBilin x).map_smul c y

/-- The product is linear in its first argument. -/
theorem formInner_smul_left (c : ℝ) (x y : Fin 4 → ℝ) :
    formInner (c • x) y = c * formInner x y := by
  rw [formInner_comm, formInner_smul_right, formInner_comm]

/-- The square of a sum. -/
theorem formInner_add_smul_self (x y : Fin 4 → ℝ) (t : ℝ) :
    formInner (x + t • y) (x + t • y) =
      formInner x x + 2 * t * formInner x y + t ^ 2 * formInner y y := by
  simp only [formInner, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- The square of the form of a point is one. -/
theorem formInner_lorentzPoint_self (p : UpperHalfSpace3) :
    formInner (lorentzPoint p) (lorentzPoint p) = 1 := by
  rw [formInner_lorentzPoint, dist_self, Real.cosh_zero]

/-- The product, as a continuous bilinear map. -/
def formCLM : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ :=
  (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ formBilin).toContinuousLinearMap

/-- The continuous bilinear map is the product. -/
@[simp]
theorem formCLM_apply (x y : Fin 4 → ℝ) : formCLM x y = formInner x y :=
  rfl

/-- The product is continuous in both forms. -/
@[fun_prop]
theorem continuous_formInner {X : Type*} [TopologicalSpace X] {f g : X → Fin 4 → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => formInner (f x) (g x) :=
  (formCLM.continuous.comp hf).clm_apply hg

/-- A form of the cone of positive square is timelike. -/
theorem IsConeForm.mem_timelike {b : Fin 4 → ℝ} (hb : IsConeForm b) (h : 0 < formInner b b) :
    b ∈ timelike := by
  obtain ⟨-, b1, -, -⟩ := hb
  have hlt : b 2 ^ 2 + b 3 ^ 2 < b 0 * b 1 := by simp only [formInner] at h; linarith
  exact ⟨b1.lt_of_ne fun he => by rw [← he] at hlt; nlinarith, hlt⟩

/-- The product with the form of `(0, 1)` is half the trace. -/
theorem formInner_lorentzPoint_default (x : Fin 4 → ℝ) :
    formInner (lorentzPoint default) x = formTrace x / 2 := by
  simp [formInner, lorentzPoint_eq, default_eq, axisPoint, formTrace]
  ring

/-- The trace of the form of a point is twice the hyperbolic cosine of its distance from
`(0, 1)`. -/
theorem formTrace_lorentzPoint (p : UpperHalfSpace3) :
    formTrace (lorentzPoint p) = 2 * Real.cosh (dist default p) := by
  rw [← formInner_lorentzPoint, formInner_lorentzPoint_default]
  ring

/-- Positive multiples of a form have the same point. -/
theorem rayPoint_smul {x : Fin 4 → ℝ} (hx : x ∈ timelike) {c : ℝ} (hc : 0 < c) :
    rayPoint (c • x) = rayPoint x := by
  conv_lhs => rw [eq_smul_lorentzPoint hx, smul_smul]
  exact rayPoint_smul_lorentzPoint (mul_pos hc (Real.sqrt_pos.2 (formInner_self_pos hx))) _

/-- The form of the point of a form is the form normalised. -/
theorem lorentzPoint_rayPoint {x : Fin 4 → ℝ} (hx : x ∈ timelike) :
    lorentzPoint (rayPoint x) = (√(formInner x x))⁻¹ • x := by
  conv_rhs => arg 2; rw [eq_smul_lorentzPoint hx]
  rw [smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.2 (formInner_self_pos hx)).ne', one_smul]

/-- The forms of the cone of trace two. -/
theorem isCompact_coneForm : IsCompact {x : Fin 4 → ℝ | IsConeForm x ∧ formTrace x = 2} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have : {x : Fin 4 → ℝ | IsConeForm x ∧ formTrace x = 2} =
        {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 2 ^ 2 + x 3 ^ 2 ≤ x 0 * x 1 ∧ formTrace x = 2} := by
      ext x
      constructor
      · rintro ⟨⟨a, b, c, -⟩, d⟩; exact ⟨a, b, c, d⟩
      · rintro ⟨a, b, c, d⟩; exact ⟨⟨a, b, c, by rw [d]; norm_num⟩, d⟩
    rw [this]
    exact (isClosed_le continuous_const (continuous_apply 0)).inter
      ((isClosed_le continuous_const (continuous_apply 1)).inter
        ((isClosed_le (((continuous_apply 2).pow 2).add ((continuous_apply 3).pow 2))
          ((continuous_apply 0).mul (continuous_apply 1))).inter
          (isClosed_eq formTrace.continuous_of_finiteDimensional continuous_const)))
  · refine (Metric.isBounded_closedBall (x := (0 : Fin 4 → ℝ)) (r := 2)).subset ?_
    rintro x ⟨⟨h0, h1, h2, -⟩, ht⟩
    have ht' : x 0 + x 1 = 2 := ht
    simp only [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg
      (zero_le_two : (0 : ℝ) ≤ 2), Real.norm_eq_abs, abs_le]
    intro k
    fin_cases k <;> constructor <;> simp <;>
      nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 2), sq_nonneg (x 3)]

end Canon.UpperHalfSpace3

end
