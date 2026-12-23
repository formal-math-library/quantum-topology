import Canon.Lemmas.Manifold3.ComplexSphere
import Canon.Lemmas.Topology.SphereProjectivization
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The cyclic quotient of the sphere of `ℂ²` for `ζ = -1` is real projective three-space

For `ζ = -1` and `m` odd the orbits of `(z, w) ↦ (ζ z, ζ ^ m w)` on the unit sphere of `ℂ²` are
the pairs of antipodal points. Hence a quotient map of the sphere with these fibres, such as the
projection onto the lens space `L(2, 1)`, identifies its target with the real projective space of
the four-dimensional real vector space `ℂ²`.
-/

open Topology

namespace Manifold3.ComplexSphere

/-- An integer power of a point `ζ = -1` of the circle is `1` for an even exponent. -/
theorem zpow_eq_one_of_even {ζ : Circle} (hζ : (ζ : ℂ) = -1) {k : ℤ} (hk : Even k) :
    ζ ^ k = 1 := by
  obtain ⟨j, rfl⟩ := hk
  have h2 : ζ * ζ = 1 := Circle.ext (by rw [Circle.coe_mul, hζ, Circle.coe_one]; norm_num)
  rw [zpow_add, ← mul_zpow, h2, one_zpow]

/-- An integer power of a point `ζ = -1` of the circle is `ζ` for an odd exponent. -/
theorem zpow_eq_self_of_odd {ζ : Circle} (hζ : (ζ : ℂ) = -1) {k : ℤ} (hk : Odd k) :
    ζ ^ k = ζ := by
  obtain ⟨j, rfl⟩ := hk
  rw [zpow_add, zpow_one, zpow_eq_one_of_even hζ (even_two_mul j), one_mul]

/-- For `ζ = -1` and `m` odd, the orbits of `(z, w) ↦ (ζ z, ζ ^ m w)` on the unit sphere of `ℂ²`
are the pairs of antipodal points. -/
theorem exists_zpow_iff_eq_or_eq_neg {ζ : Circle} (hζ : (ζ : ℂ) = -1) {m : ℤ} (hm : Odd m)
    (x y : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (m * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1) ↔
      y = x ∨ y = -x := by
  constructor
  · rintro ⟨k, h₀, h₁⟩
    rcases Int.even_or_odd k with hk | hk
    · left
      rw [zpow_eq_one_of_even hζ hk, Circle.coe_one, one_mul] at h₀
      rw [zpow_eq_one_of_even hζ (hk.mul_left m), Circle.coe_one, one_mul] at h₁
      exact ext h₀ h₁
    · right
      rw [zpow_eq_self_of_odd hζ hk, hζ, neg_one_mul] at h₀
      rw [zpow_eq_self_of_odd hζ (hm.mul hk), hζ, neg_one_mul] at h₁
      exact ext h₀ h₁
  · rintro (rfl | rfl)
    · exact ⟨0, by simp, by simp⟩
    · refine ⟨1, ?_, ?_⟩
      · rw [zpow_one, hζ, neg_one_mul]; rfl
      · rw [mul_one, zpow_eq_self_of_odd hζ hm, hζ, neg_one_mul]; rfl

/-- As a real vector space, `ℂ²` has dimension four. -/
theorem finrank_real : Module.finrank ℝ (EuclideanSpace ℂ (Fin 2)) = 4 := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin 2)), Complex.finrank_real_complex,
    finrank_euclideanSpace_fin]

/-- A quotient of the unit sphere of `ℂ²` whose fibres are the orbits of
`(z, w) ↦ (ζ z, ζ ^ m w)`, for `ζ = -1` and `m` odd, is real projective three-space: sending the
image of `x` to the real line through `x` is a bijection onto the set of real lines of `ℂ²`, and
a homeomorphism for the quotient topology of that set, in which a set `U` of lines is open when
the set of non-zero vectors spanning a line of `U` is open. -/
theorem exists_equiv_projectivization {X : Type*} [TopologicalSpace X]
    {f : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → X} (hf : IsQuotientMap f) {ζ : Circle}
    (hζ : (ζ : ℂ) = -1) {m : ℤ} (hm : Odd m)
    (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (m * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1) :
    ∃ e : X ≃ Projectivization ℝ (EuclideanSpace ℂ (Fin 2)),
      (∀ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
        e (f x) = Projectivization.mk ℝ (x : EuclideanSpace ℂ (Fin 2))
          (ne_zero_of_mem_unit_sphere x)) ∧
      ∀ U : Set (Projectivization ℝ (EuclideanSpace ℂ (Fin 2))),
        IsOpen (e ⁻¹' U) ↔ IsOpen (Projectivization.mk' ℝ ⁻¹' U) :=
  Projectivization.exists_equiv_of_antipodal hf fun x y =>
    (hfib x y).trans (exists_zpow_iff_eq_or_eq_neg hζ hm x y)

end Manifold3.ComplexSphere
