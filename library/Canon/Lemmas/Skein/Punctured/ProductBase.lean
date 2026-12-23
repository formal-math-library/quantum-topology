/-
The product of the classes of the curves of slopes `(1, 0)` and `(0, 1)` of the punctured torus.
-/
import Canon.Lemmas.Skein.Punctured.CoefficientMatch
import Canon.Lemmas.Skein.Punctured.LineProduct
import Canon.Surface.Torus

/-!
# The product of the two basic slope classes of the punctured torus

In the skein algebra of the once-punctured torus the product of the classes of the curves of
slopes `(1, 0)` and `(0, 1)`, which cross once, is the sum of two multiples of monomials: the
classes of the two smoothings of the crossing.  This file identifies the two terms, over a
nontrivial ring in which `δ = A² + A⁻²` is not a unit, from an algebra map `φ` to the skein
algebra of the torus which sends the family `Skein.Punctured.slopeBasis` to a linearly
independent family and the class of the loop round the puncture to `-δ`: the image of the
product is `A • φ x_((1,0) + ε (0,1)) + A⁻¹ • φ x_((1,0) - ε (0,1))`, both coefficients are
units, so neither of the two monomials contains the loop round the puncture, and the comparison
of coefficients gives the product itself.

## Main statements

* `Skein.Punctured.slopeClass_mul_slopeClass_base_of_isStd`: the identification, for a product
  which is a sum of two multiples of monomials.
* `Skein.Punctured.slopeClass_mul_slopeClass_base`: the product
  `x_(1,0) * x_(0,1) = A • x_((1,0) + ε (0,1)) + A⁻¹ • x_((1,0) - ε (0,1))`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Punctured

open Skein.TorusProductToSum

variable (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- The slopes `(1, 0) + ε • (0, 1)` and `(1, 0) - ε • (0, 1)`, for `ε = ± 1`, are two different
chosen slopes. -/
theorem exists_slope_add_sub {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    ∃ sp sm : Slope, sp.1 = (1, 0) + ε • (0, 1) ∧ sm.1 = (1, 0) - ε • (0, 1) ∧ sp ≠ sm := by
  have hp1 : ((1, 0) + ε • (0, 1) : ℤ × ℤ).1 = 1 := by simp
  have hm1 : ((1, 0) - ε • (0, 1) : ℤ × ℤ).1 = 1 := by simp
  refine ⟨⟨(1, 0) + ε • (0, 1), by rw [hp1]; exact isCoprime_one_left,
      Or.inl (by rw [hp1]; exact one_pos)⟩,
    ⟨(1, 0) - ε • (0, 1), by rw [hm1]; exact isCoprime_one_left,
      Or.inl (by rw [hm1]; exact one_pos)⟩, rfl, rfl, ?_⟩
  intro h
  have h2 := congrArg (fun s : Slope => s.1.2) h
  simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul, mul_one, zero_add,
    zero_sub] at h2
  rcases hε with rfl | rfl <;> omega

/-- **The product of the two basic slope classes, from its shape.**  Let `δ = A² + A⁻²` be no
unit of the nontrivial ring `R`, and let `φ` be an algebra map from the skein algebra of the
punctured torus to that of the torus which sends the family `Skein.Punctured.slopeBasis` to a
linearly independent family, the class of the loop round the puncture to `-δ`, and for which
`φ x_(1,0) * φ x_(0,1) = A • φ x_((1,0) + ε (0,1)) + A⁻¹ • φ x_((1,0) - ε (0,1))`, `ε = ± 1`.
If `x_(1,0) * x_(0,1)` is the sum of two multiples of monomials, then
`x_(1,0) * x_(0,1) = A • x_((1,0) + ε (0,1)) + A⁻¹ • x_((1,0) - ε (0,1))`. -/
theorem slopeClass_mul_slopeClass_base_of_isStd [Nontrivial R]
    (hδ : ¬ IsUnit ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) {ε : ℤ}
    {φ : SkeinAlgebra o' R A →ₐ[R] SkeinAlgebra Surface.torusOrientation R A}
    (hε : ε = 1 ∨ ε = -1)
    (hli : LinearIndependent R (fun i => φ (slopeBasis o' R A i)))
    (hpun : φ (punctureClass o' R A) =
        -(((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) •
          (1 : SkeinAlgebra Surface.torusOrientation R A)))
    (h1 : φ (slopeClass o' R A (1, 0)) * φ (slopeClass o' R A (0, 1)) =
          (A : R) • φ (slopeClass o' R A ((1, 0) + ε • (0, 1))) +
            ((A⁻¹ : Rˣ) : R) • φ (slopeClass o' R A ((1, 0) - ε • (0, 1))))
    {n : ℕ} {y₀ y₁ : SkeinAlgebra o' R A} (h₀ : IsStd o' R A n y₀) (h₁ : IsStd o' R A n y₁)
    (hy : slopeClass o' R A (1, 0) * slopeClass o' R A (0, 1) = y₀ + y₁) :
    slopeClass o' R A (1, 0) * slopeClass o' R A (0, 1) =
      (A : R) • slopeClass o' R A ((1, 0) + ε • (0, 1)) +
        ((A⁻¹ : Rˣ) : R) • slopeClass o' R A ((1, 0) - ε • (0, 1)) := by
  obtain ⟨sp, sm, hsp, hsm, hspm⟩ := exists_slope_add_sub hε
  have hne : (some (0, sp) : Option (ℕ × Slope)) ≠ some (0, sm) := by
    intro h
    exact hspm (Prod.mk.inj (Option.some.inj h)).2
  obtain ⟨r₀, m₀, j₀, e₀, f₀⟩ := h₀.exists_map_eq φ hpun
  obtain ⟨r₁, m₁, j₁, e₁, f₁⟩ := h₁.exists_map_eq φ hpun
  -- the image of the product, in the linearly independent family
  have hφ : (r₀ * (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) ^ m₀) • φ (slopeBasis o' R A j₀) +
      (r₁ * (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) ^ m₁) • φ (slopeBasis o' R A j₁) =
      (A : R) • φ (slopeBasis o' R A (some (0, sp))) +
        ((A⁻¹ : Rˣ) : R) • φ (slopeBasis o' R A (some (0, sm))) := by
    rw [← f₀, ← f₁, ← map_add, ← hy, map_mul, h1, slopeBasis_some_zero, slopeBasis_some_zero,
      hsp, hsm]
  -- a unit coefficient belongs to a monomial without the loop round the puncture
  have hunit : ∀ {r : R} {m : ℕ} {a : Rˣ},
      r * (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) ^ m = (a : R) → m = 0 ∧ r = a := by
    intro r m a h
    have hm : m = 0 := eq_zero_of_isUnit_mul_neg_pow hδ (by rw [h]; exact a.isUnit)
    subst hm
    rw [pow_zero, mul_one] at h
    exact ⟨rfl, h⟩
  rcases eq_and_eq_of_smul_add_smul_eq hli hne A.ne_zero (A⁻¹).ne_zero hφ with
    ⟨rfl, rfl, c₀, c₁⟩ | ⟨rfl, rfl, c₀, c₁⟩
  · obtain ⟨rfl, rfl⟩ := hunit c₀
    obtain ⟨rfl, rfl⟩ := hunit c₁
    rw [hy, e₀, e₁, pow_zero, one_mul, one_mul, slopeBasis_some_zero, slopeBasis_some_zero,
      hsp, hsm]
  · obtain ⟨rfl, rfl⟩ := hunit c₀
    obtain ⟨rfl, rfl⟩ := hunit c₁
    rw [hy, e₀, e₁, pow_zero, one_mul, one_mul, slopeBasis_some_zero, slopeBasis_some_zero,
      hsp, hsm, add_comm]

/-- **The product of the two basic slope classes** (A1).  Let `δ = A² + A⁻²` be no unit of the
nontrivial ring `R`, and let `φ` be an algebra map from the skein algebra of the punctured torus
to that of the torus which sends the family `Skein.Punctured.slopeBasis` to a linearly
independent family, the class of the loop round the puncture to `-δ`, and for which
`φ x_(1,0) * φ x_(0,1) = A • φ x_((1,0) + ε (0,1)) + A⁻¹ • φ x_((1,0) - ε (0,1))`, `ε = ± 1`.
Then `x_(1,0) * x_(0,1) = A • x_((1,0) + ε (0,1)) + A⁻¹ • x_((1,0) - ε (0,1))`. -/
theorem slopeClass_mul_slopeClass_base [Nontrivial R]
    (hδ : ¬ IsUnit ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) {ε : ℤ}
    {φ : SkeinAlgebra o' R A →ₐ[R] SkeinAlgebra Surface.torusOrientation R A}
    (hε : ε = 1 ∨ ε = -1)
    (hli : LinearIndependent R (fun i => φ (slopeBasis o' R A i)))
    (hpun : φ (punctureClass o' R A) =
        -(((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) •
          (1 : SkeinAlgebra Surface.torusOrientation R A)))
    (h1 : φ (slopeClass o' R A (1, 0)) * φ (slopeClass o' R A (0, 1)) =
          (A : R) • φ (slopeClass o' R A ((1, 0) + ε • (0, 1))) +
            ((A⁻¹ : Rˣ) : R) • φ (slopeClass o' R A ((1, 0) - ε • (0, 1)))) :
    slopeClass o' R A (1, 0) * slopeClass o' R A (0, 1) =
      (A : R) • slopeClass o' R A ((1, 0) + ε • (0, 1)) +
        ((A⁻¹ : Rˣ) : R) • slopeClass o' R A ((1, 0) - ε • (0, 1)) := by
  obtain ⟨n, y₀, y₁, h₀, h₁, hy⟩ := exists_isStd_slopeClass_mul_slopeClass o' R A
  exact slopeClass_mul_slopeClass_base_of_isStd o' R A hδ hε hli hpun h1 h₀ h₁ hy

end Skein.Punctured
