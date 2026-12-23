import Mathlib.Algebra.Module.LinearMap.Polynomial

/-!
# Linear substitutions in polynomials

A linear map from `kⁿ` to itself acts on the polynomials in `n` variables by substitution.
-/

namespace MvPolynomial

variable {k : Type*} [CommRing k] {n : ℕ}

/-- The polynomial obtained by substituting the coordinates of a linear map `y` has at `v` the
value of the polynomial at `y v`. -/
theorem eval_bind₁_toMvPolynomial (y : Module.End k (Fin n → k)) (r : MvPolynomial (Fin n) k)
    (v : Fin n → k) :
    eval v (bind₁ (LinearMap.toMatrix' y).toMvPolynomial r) = eval (y v) r := by
  have h : (aeval v).comp (bind₁ (LinearMap.toMatrix' y).toMvPolynomial) =
      (aeval (y v) : MvPolynomial (Fin n) k →ₐ[k] k) := by
    ext j
    simp [aeval_eq_eval, Matrix.toMvPolynomial_eval_eq_apply]
  have := DFunLike.congr_fun h r
  simpa [aeval_eq_eval] using this

/-- A linear map is determined by its substitution. -/
theorem bind₁_toMvPolynomial_injective {y z : Module.End k (Fin n → k)}
    (h : bind₁ (LinearMap.toMatrix' y).toMvPolynomial =
      bind₁ (LinearMap.toMatrix' z).toMvPolynomial) : y = z := by
  refine LinearMap.ext fun v => _root_.funext fun j => ?_
  have := congrArg (eval v) (DFunLike.congr_fun h (X j))
  simpa only [eval_bind₁_toMvPolynomial, eval_X] using this

end MvPolynomial
