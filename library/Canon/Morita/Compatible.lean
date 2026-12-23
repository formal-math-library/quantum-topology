/-
Morita contexts compatible with linear forms on the two algebras.
-/
import Canon.Morita.Commutator
import Canon.Morita.Context

/-!
# Compatible Morita contexts

Let `A`, `B` be algebras over a commutative ring `k` and `f = (M, N, ε, η)` a Morita context
between them.

## Main definitions

* `Morita.Context.IsCompatible f l_A l_B`: the Morita context `f` is compatible with linear
  forms `l_A` on `A` and `l_B` on `B`: the form `l_B` takes the value `l_A a` on the class of
  `B/[B, B]` which the context attaches to the class of `a` in `A/[A, A]`.
-/

universe u

open CategoryTheory MulOpposite

namespace Morita

variable {k : Type u} [CommRing k]

namespace Context

open Bimodule

variable {A B : Alg2.{u} k}

/-- A Morita context `f = (M, N, ε, η)` between `k`-algebras `A` and `B` is *compatible* with
linear forms `l_A : A → k` and `l_B : B → k` when `l̄_B ∘ f = l̄_A`, where
`f : A/[A, A] → B/[B, B]` is the map of commutator quotients that the context determines:
whenever `ε⁻¹ (1) = ∑ nᵢ ⊗ mᵢ` in `N ⊗_B M`, the class `f [a]` is that of
`∑ η⁻¹ (mᵢ · a ⊗ nᵢ)`. Spelled out on representatives: for every `a : A`, every such finite
family and every `b : B` in the class of `∑ η⁻¹ (mᵢ · a ⊗ nᵢ)` modulo `[B, B]`, one has
`l_B b = l_A a`.

Convention: no symmetry of the forms is assumed, but a form `l_B` that is not symmetric (`l_B (x * y) ≠ l_B (y * x)` for some `x`, `y`) is compatible with no Morita context and no `l_A`, since the condition is on all `b` in a class modulo `[B, B]`.

See more: hesse-schweigert-valentino-frobenius-homotopy-fixed-points p.3
See more: hesse-schweigert-valentino-frobenius-homotopy-fixed-points p.4
See more: hesse-schweigert-valentino-frobenius-homotopy-fixed-points p.3
See more: schommer-pries-thesis-2d-extended-tqft p.265 -/
def IsCompatible (f : Context A B) (lA : A.carrier →ₗ[k] k) (lB : B.carrier →ₗ[k] k) : Prop :=
  ∀ (a : A.carrier) (r : ℕ) (n : Fin r → f.N.carrier) (m : Fin r → f.M.carrier),
    f.counit.inv (1 : A.carrier) = ∑ i, tmul f.N.str f.M.str (n i) (m i) →
    ∀ b : B.carrier,
      Submodule.Quotient.mk (p := Alg2.commutator B) b =
          Submodule.Quotient.mk (p := Alg2.commutator B)
            (∑ i, (f.unit.inv (tmul f.M.str f.N.str (f.M.str.rsmul (op a) (m i)) (n i)) :
              B.carrier)) →
        lB b = lA a

end Context

end Morita
