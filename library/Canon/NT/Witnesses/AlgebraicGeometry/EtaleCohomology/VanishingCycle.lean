import Canon.AlgebraicGeometry.EtaleCohomology.VanishingCycle
import Mathlib.RingTheory.MvPolynomial.Basic

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme MvPolynomial

noncomputable section

namespace NT.Witnesses.AlgebraicGeometry.EtaleCohomology.VanishingCycle

/-- The equation `y² - x²(x + 1)` of the nodal cubic, `x = X 0`, `y = X 1`. -/
def nodalEquation : MvPolynomial (Fin 2) ℂ :=
  X 1 ^ 2 - X 0 ^ 2 * (X 0 + 1)

/-- The coordinate ring `ℂ[x, y]/(y² - x²(x + 1))` of the nodal cubic. -/
abbrev NodalRing : Type :=
  MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {nodalEquation}

/-- The parametrisation `x ↦ t² - 1`, `y ↦ t(t² - 1)` on polynomials. -/
def paramPoly : MvPolynomial (Fin 2) ℂ →+* Polynomial ℂ :=
  (aeval (R := ℂ) ![Polynomial.X ^ 2 - 1, Polynomial.X * (Polynomial.X ^ 2 - 1)]).toRingHom

theorem paramPoly_nodalEquation : paramPoly nodalEquation = 0 := by
  simp only [paramPoly, nodalEquation, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub,
    map_pow, map_mul, map_add, map_one, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The normalisation `ℂ[x, y]/(y² - x²(x + 1)) → ℂ[t]` of the nodal cubic on rings. -/
def normalisationRingHom : NodalRing →+* Polynomial ℂ :=
  Ideal.Quotient.lift _ paramPoly fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, paramPoly_nodalEquation, mul_zero]

/-- The normalisation `ν : 𝔸¹_ℂ → C` of the nodal cubic `C : y² = x²(x + 1)`. -/
def normalisation : Spec (.of (Polynomial ℂ)) ⟶ Spec (.of NodalRing) :=
  Spec.map (CommRingCat.ofHom normalisationRingHom)

/-- The unit `ℤ/2ⁿ → ν_*(ℤ/2ⁿ)` on the étale site of the nodal cubic, for `ν` its
normalisation: the morphism of `2`-adic systems inducing `H¹(C, ℚ₂) → H¹(C, ν_*ℚ₂)`.
Original citation: Milne (2013), Lectures on Étale Cohomology, §32.
See more: Stacks Project, chapter brauer; Mustaţă, Zeta functions in algebraic geometry. -/
def nodalNormalisationUnit :
    ((Spec (.of NodalRing)).constantEllAdicSystem 2).Hom
      (((Spec (.of (Polynomial ℂ))).constantEllAdicSystem 2).directImage normalisation) :=
  normalisation.constantEllAdicUnit 2

end NT.Witnesses.AlgebraicGeometry.EtaleCohomology.VanishingCycle
