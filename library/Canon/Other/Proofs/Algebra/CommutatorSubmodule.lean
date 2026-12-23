import Mathlib.Algebra.Algebra.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The submodule of commutators

The submodule spanned by the commutators of an algebra; its quotient is the universal target of
symmetric traces.
-/

universe u

namespace Canon

variable (k : Type u) [CommRing k] (A : Type u) [Ring A] [Algebra k A]

/-- The submodule of an algebra spanned by the commutators `a * b - b * a`.

-/
def commutatorSubmodule : Submodule k A :=
  Submodule.span k (Set.range fun p : A × A => p.1 * p.2 - p.2 * p.1)

variable {k A}

/-- Commutators vanish in the quotient. -/
lemma mkQ_commutatorSubmodule_comm (a b : A) :
    (commutatorSubmodule k A).mkQ (a * b) = (commutatorSubmodule k A).mkQ (b * a) :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨(a, b), rfl⟩)

end Canon
