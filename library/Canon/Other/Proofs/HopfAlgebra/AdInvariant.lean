import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# The adjoint action and the universal quantum trace

A Hopf algebra acts on itself by `h ▷ x = ∑ h' x S(h'')`. The linear functionals invariant under
this action are those that factor through the coinvariants, and the projection to the coinvariants
is the universal quantum trace.

## Main definitions

* `Canon.adjointValue`: the adjoint action.
* `Canon.IsAdInvariant`: the invariant functionals.
* `Canon.adjointCoinvariantsKer`, `Canon.universalQuantumTrace`: the coinvariants and the
  projection to them.
-/

noncomputable section

open scoped TensorProduct

namespace Canon

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- The adjoint action `h ▷ x = ∑ h' x S(h'')`. -/
def adjointValue (h x : H) : H :=
  LinearMap.mul' k H
    (TensorProduct.map (LinearMap.mulRight k x) (HopfAlgebra.antipode k) (Coalgebra.comul h))

/-- A linear functional `χ : H → k` on a Hopf algebra over a commutative ring is ad-invariant if
it is a left `H`-module homomorphism, `H` acting on itself by the adjoint action and trivially on
`k`: `χ (h ▷ x) = ε(h) χ(x)` for all `h` and `x`.


-/
def IsAdInvariant (χ : H →ₗ[k] k) : Prop :=
  ∀ h x : H, χ (adjointValue (k := k) h x) = Coalgebra.counit (R := k) h * χ x

variable (k H) in
/-- The submodule `N` spanned by the differences `h ▷ x - ε(h) x`. -/
def adjointCoinvariantsKer : Submodule k H :=
  Submodule.span k
    (Set.range fun p : H × H =>
      adjointValue (k := k) p.1 p.2 - Coalgebra.counit (R := k) p.1 • p.2)

variable (k H) in
/-- The universal quantum trace `tr_q : H → H/N`, the projection to the coinvariants of the
adjoint action.

-/
def universalQuantumTrace : H →ₗ[k] H ⧸ adjointCoinvariantsKer k H :=
  (adjointCoinvariantsKer k H).mkQ

theorem IsAdInvariant.adjointCoinvariantsKer_le {χ : H →ₗ[k] k} (hχ : IsAdInvariant χ) :
    adjointCoinvariantsKer k H ≤ LinearMap.ker χ :=
  Submodule.span_le.2 <| Set.range_subset_iff.2 fun p => by simp [hχ p.1 p.2]

/-- The functional on the coinvariants given by an ad-invariant functional. -/
def IsAdInvariant.onCoinvariants {χ : H →ₗ[k] k} (hχ : IsAdInvariant χ) :
    (H ⧸ adjointCoinvariantsKer k H) →ₗ[k] k :=
  Submodule.liftQ _ χ hχ.adjointCoinvariantsKer_le

end Canon

end
