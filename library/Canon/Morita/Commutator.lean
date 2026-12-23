/-
The commutator subspace of an algebra.
-/
import Canon.Morita.Bicategory

/-!
# The commutator subspace

* `Morita.Alg2.commutator A`: the commutator subspace `[A, A]` of an algebra `A` over a
  commutative ring `k`, spanned by the elements `a * b - b * a`.
-/

universe u

namespace Morita

variable {k : Type u} [CommRing k]

/-- The commutator subspace `[A, A]` of a `k`-algebra `A`: the `k`-linear span of all
commutators `a * b - b * a`. -/
def Alg2.commutator (A : Alg2.{u} k) : Submodule k A.carrier :=
  Submodule.span k (Set.range fun p : A.carrier × A.carrier => p.1 * p.2 - p.2 * p.1)

end Morita
