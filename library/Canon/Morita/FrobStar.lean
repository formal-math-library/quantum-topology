/-
Stellar separable symmetric Frobenius algebras and their 1-morphisms.
-/
import Canon.Frobenius.Separable
import Canon.Morita.Compatible
import Canon.Morita.StellarHom

/-!
# Stellar separable symmetric Frobenius algebras

Let `k` be a commutative ring.

## Main definitions

* `Morita.FrobStar k`: the objects of the bicategory `Frob*`, the quintuples `(A, s, σ, e, λ)`
  of a separable `k`-algebra `A` with a stellar structure `(s, σ)` and a symmetric Frobenius
  structure `(e, λ)` which are compatible.
* `Morita.FrobStar.Hom X Y`: the 1-morphisms of `Frob*`, the 1-morphisms `(f, φ)` of stellar
  algebras whose Morita context `f` is compatible with the Frobenius forms.
-/

universe u

open CategoryTheory MulOpposite

open scoped TensorProduct

namespace Morita

open Bimodule

/-- An object of `Frob*`: a *stellar separable symmetric Frobenius algebra* over a commutative
ring `k`, a quintuple `(A, s, σ, e, λ)` in which `A` is a separable `k`-algebra, `(s, σ)` is a
stellar structure on `A` (a Morita context `s = (M, N, ε, η)` between `A` and `Aᵒᵖ` with an
isomorphism `σ` onto its conjugate, `σ̄ ∘ σ` being the canonical isomorphism), `(A, e, λ)` is a
symmetric Frobenius algebra with Frobenius element `e` and Frobenius form `λ`, and the two
structures are compatible: `λ (ε (σ n ⊗ m)) = λ (ε (n ⊗ σ m))` for all `n` in `N` and `m` in
`M`.

Convention: the source's two maps `N ⊗ τ ⊗ M → k` over `A ⊗ A` (`τ` the flip bimodule) are determined by their values on the generators `n ⊗ 1 ⊗ m`, which are `λ (ε (σ n ⊗ m))` and `λ (ε (n ⊗ σ m))`; the compatibility is stated as the equality of these values.

See more: schommer-pries-thesis-2d-extended-tqft p.273 -/
structure FrobStar (k : Type u) [CommRing k] where
  /-- The algebra `A`. -/
  A : Alg2.{u} k
  /-- The stellar structure `(s, σ)` on `A`. -/
  stellar : Stellar A
  /-- The Frobenius element `e` of `A ⊗ A`. -/
  e : A.carrier ⊗[k] A.carrier
  /-- The Frobenius form `λ : A → k`. -/
  form : A.carrier →ₗ[k] k
  /-- `A` is a separable `k`-algebra. -/
  separable : Frobenius.IsSeparableAlgebra k A.carrier
  /-- `(A, e, λ)` is a symmetric Frobenius algebra. -/
  frobenius : Frobenius.IsSymmetricFrobeniusTriple form e
  /-- The stellar structure and the Frobenius form are compatible. -/
  compatible : ∀ (n : stellar.s.N.carrier) (m : stellar.s.M.carrier),
    form (stellar.s.counit.hom (tmul stellar.s.N.str stellar.s.M.str (stellar.σ.hom.g n) m)) =
      form (stellar.s.counit.hom (tmul stellar.s.N.str stellar.s.M.str n (stellar.σ.hom.f m)))

namespace FrobStar

variable {k : Type u} [CommRing k]

/-- A 1-morphism of `Frob*` from `(A, s_A, σ_A, e_A, λ_A)` to `(B, s_B, σ_B, e_B, λ_B)`: a
1-morphism `(f, φ)` of stellar algebras from `(A, s_A, σ_A)` to `(B, s_B, σ_B)` whose Morita
context `f` is compatible with the Frobenius forms `λ_A` and `λ_B`.

Convention: `(f, φ)` is a `Morita.Stellar.Hom`, so it satisfies `σ_B ∘ φ = φ̄ ∘ f_*σ_A`, as entries p.6549 requires of every 1-morphism of stellar algebras; `σ = 1` and `σ = -1` on `k` are thereby not equivalent in `Frob*`, as Theorem 3.54 needs.

See more: schommer-pries-thesis-2d-extended-tqft p.273
See more: schommer-pries-thesis-2d-extended-tqft p.272 -/
structure Hom (X Y : FrobStar k) extends Stellar.Hom X.stellar Y.stellar where
  /-- The Morita context is compatible with the Frobenius forms. -/
  compatible : f.IsCompatible X.form Y.form

end FrobStar

end Morita
