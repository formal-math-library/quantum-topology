/-
Quotients of normal fields by tangent vectors of the curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Conormal

/-!
# Quotients of normal fields

A tangent vector `h` of the curve takes conormal spinors to normal fields. Conversely, a spinor `w`
is conormal if the product of `h ≠ 0` and `w` is a normal field.

## Main results

* `SeibergWitten.VortexSurface.inner_star_normalVector_mul_eq_zero`: such spinors are conormal.
-/

open SeibergWitten.LargeField Set
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {p : ℝ × Y}

/-- A quaternion that commutes with a unit vector is orthogonal to the quaternions that are
orthogonal to this vector and to `1`. -/
private theorem inner_eq_zero_of_mul_eq {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) {c q : ℍ[ℝ]}
    (hq : imQ v * q = q * imQ v) (h0 : c.re = 0) (h1 : ⟪imQ v, c⟫ = 0) : ⟪c, q⟫ = 0 := by
  rw [dotProduct, Fin.sum_univ_three] at hv
  have h2 := congrArg QuaternionAlgebra.imI hq
  have h3 := congrArg QuaternionAlgebra.imJ hq
  have h4 := congrArg QuaternionAlgebra.imK hq
  simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star, imQ_re, imQ_imI, imQ_imJ, imQ_imK, h0] at h1 h2 h3 h4 ⊢
  linear_combination -(c.imI * q.imI + c.imJ * q.imJ + c.imK * q.imK) * hv +
    (v 0 * q.imI + v 1 * q.imJ + v 2 * q.imK) * h1 + 1 / 2 * (v 1 * c.imK - v 2 * c.imJ) * h2 +
    1 / 2 * (v 2 * c.imI - v 0 * c.imK) * h3 + 1 / 2 * (v 0 * c.imJ - v 1 * c.imI) * h4

/-- Spinors that a tangent vector of the curve takes to the line bundle are conormal. -/
theorem inner_star_normalVector_mul_eq_zero
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
    (h0 : σ p.1 p.2 = 0) (hp : p ∈ Ω) {h w b : ℍ[ℝ]} (hh0 : h ≠ 0) (hh : derivMap e σ p h = 0)
    (hw : h * w ∈ lineSpace (v p.1 p.2) (direction he u p.2))
    (hb : imQ (v p.1 p.2) * b = b * imQ (direction he u p.2)) (a : ℍ[ℝ]) :
    ⟪w, star (normalVector e σ p.1 p.2 a) * b⟫ = 0 := by
  set n := normalVector e σ p.1 p.2 a
  set q := b * star (h * w)
  have hw' : imQ (v p.1 p.2) * (h * w) = h * w * imQ (direction he u p.2) := hw
  have hv2 := imQ_mul_self_of_dotProduct_self (hv1 p.1 p.2)
  -- `q` commutes with the field
  have h1 : imQ (v p.1 p.2) * q = q * imQ (v p.1 p.2) := by
    have h2 := congrArg star hw'
    simp only [star_mul, star_imQ, mul_neg, neg_mul, neg_inj] at h2
    simp only [q, ← mul_assoc, hb, star_mul]
    simp only [mul_assoc, h2]
  have h2 : ⟪n * star h, q⟫ = 0 := by
    refine inner_eq_zero_of_mul_eq (hv1 p.1 p.2) h1 ?_ ?_
    · rw [← Quaternion.inner_def, inner_normalVector, hh, inner_zero_right]
    · have h3 : ⟪imQ (v p.1 p.2), n * star h⟫ = ⟪n, imQ (v p.1 p.2) * h⟫ := by
        simp only [Quaternion.inner_def, star_mul, star_star, Quaternion.re_mul, Quaternion.imI_mul,
          Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
          Quaternion.imJ_star, Quaternion.imK_star]
        ring
      rw [h3, inner_normalVector, hσ.derivMap_imQ_mul hn hn1 hv hv1 h0 hp, hh, mul_zero, neg_zero,
        inner_zero_right]
  have h3 : ⟪n * star h, q⟫ = ‖h‖ ^ 2 * ⟪w, star n * b⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [q, Quaternion.inner_def, star_mul, star_star, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star]
    ring
  exact (mul_eq_zero.1 (h3.symm.trans h2)).resolve_left (by positivity)

end SeibergWitten.VortexSurface
