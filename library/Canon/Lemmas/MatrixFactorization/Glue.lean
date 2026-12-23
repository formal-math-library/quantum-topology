import Canon.Lemmas.MatrixFactorization.ComplexEquiv
import Canon.Lemmas.MatrixFactorization.Rename

/-!
# Gluing a complex of factorizations to a complex over more variables

Let `k : μ → lam` be a map from interface variables to outside variables and `f₀ : κ → lam` the
injection of the boundary variables.  A complex `Y` of graded factorizations over the interface
variables is glued to a complex `X₀` over the outside variables by renaming the variables of `Y`
along `k`, tensoring with `X₀` over the polynomial ring in the outside variables, and regarding
the result over the polynomial ring in the boundary variables.  This is the operation by which a
local part of a wiring enters the complex of the whole wiring; it keeps the equivalence of
complexes.

* `MatrixFactorization.glueComplex`: the gluing.
* `MatrixFactorization.ComplexEquiv.glueComplex`: gluings of equivalent complexes are
  equivalent.
-/

open CategoryTheory

namespace MatrixFactorization

variable {κ μ lam : Type} {n : ℕ}

/-- The gluing of a complex `Y` over the interface variables `μ` to a complex `X₀` over the
outside variables `lam`: the base change of `Y` along `k : μ → lam`, tensored with `X₀`, seen
over the boundary variables `κ` along `f₀ : κ → lam`. -/
noncomputable def glueComplex (k : μ → lam) (f₀ : κ → lam) (hf₀ : Function.Injective f₀)
    {w₁ : MvPolynomial μ ℚ} {u₀ : MvPolynomial lam ℚ} {w : MvPolynomial κ ℚ}
    (X₀ : CochainComplex (GradedFactorization lam n u₀) ℤ)
    (hB : MvPolynomial.rename k w₁ + u₀ = MvPolynomial.rename f₀ w)
    (Y : CochainComplex (GradedFactorization μ n w₁) ℤ) :
    CochainComplex (GradedFactorization κ n w) ℤ :=
  ((ofEqFunctor hB ⋙ restrictFunctor f₀ hf₀ n w).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (tensorComplex (((renameFunctor k n w₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj Y) X₀)

/-- Rewriting the potential and restricting the variables carries equivalent complexes to
equivalent complexes. -/
theorem ComplexEquiv.ofEq_restrict {f₀ : κ → lam} (hf₀ : Function.Injective f₀)
    {v : MvPolynomial lam ℚ} {w : MvPolynomial κ ℚ} (h : v = MvPolynomial.rename f₀ w)
    {Z Z' : CochainComplex (GradedFactorization lam n v) ℤ} (hZ : ComplexEquiv Z Z') :
    ComplexEquiv
      (((ofEqFunctor h ⋙ restrictFunctor f₀ hf₀ n w).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj Z)
      (((ofEqFunctor h ⋙ restrictFunctor f₀ hf₀ n w).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj Z') :=
  (hZ.ofEq h).restrict f₀ hf₀

/-- Gluings of equivalent complexes to one complex are equivalent. -/
theorem ComplexEquiv.glueComplex (k : μ → lam) (f₀ : κ → lam) (hf₀ : Function.Injective f₀)
    {w₁ : MvPolynomial μ ℚ} {u₀ : MvPolynomial lam ℚ} {w : MvPolynomial κ ℚ}
    (X₀ : CochainComplex (GradedFactorization lam n u₀) ℤ)
    (hB : MvPolynomial.rename k w₁ + u₀ = MvPolynomial.rename f₀ w)
    {Y Y' : CochainComplex (GradedFactorization μ n w₁) ℤ} (h : ComplexEquiv Y Y') :
    ComplexEquiv (MatrixFactorization.glueComplex k f₀ hf₀ X₀ hB Y)
      (MatrixFactorization.glueComplex k f₀ hf₀ X₀ hB Y') := by
  unfold MatrixFactorization.glueComplex
  refine ComplexEquiv.ofEq_restrict hf₀ hB (ComplexEquiv.tensorComplex ?_ (ComplexEquiv.refl X₀))
  exact h.map (renameFunctor k n w₁) fun _ _ h' => GradedFactorization.Homotopic.baseChange _ _ h'

end MatrixFactorization
