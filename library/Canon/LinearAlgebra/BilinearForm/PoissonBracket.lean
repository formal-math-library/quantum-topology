/-
The Poisson bracket of two covectors for a bilinear form.
-/
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Poisson brackets at a point

At a point of a symplectic manifold the Poisson bracket of two functions depends on their
differentials and on the symplectic form on the tangent space alone.  It is defined here for a
symplectic bilinear form on a module, one that is alternating and nondegenerate, and two linear
functionals.

## Main definitions

* `LinearMap.BilinForm.IsPoissonBracket Ω df dh b`: the Poisson bracket of functions with
  differentials `df` and `dh` is `b`.
-/

namespace LinearMap.BilinForm

variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]

/-- The **Poisson bracket** `{f, h}` of two functions with differentials `df` and `dh` at a point,
for the symplectic form `Ω` on the tangent space there, has the value `b`: the form is alternating
and nondegenerate, and there is a vector `X`, the value of the Hamiltonian vector field of `h`,
with `Ω (X, Y) = dh Y` for every `Y`, and `df X = b`.  As `Ω` is nondegenerate there is at most
one such `b`.

See more: goldman-invariant-functions p.16
Convention: `Ω (X_h, ·) = dh` and `{f, h} = df (X_h) = Ω (X_f, X_h)`, the sign of `Manifold.IsPoissonBracketAt`. The form may live on a module over any commutative ring; without a symplectic form there is no value, and over a field in finite dimension there is exactly one. -/
def IsPoissonBracket (Ω : LinearMap.BilinForm R V) (df dh : V →ₗ[R] R) (b : R) : Prop :=
  Ω.IsAlt ∧ Ω.Nondegenerate ∧ ∃ X : V, (∀ Y, Ω X Y = dh Y) ∧ df X = b

end LinearMap.BilinForm
