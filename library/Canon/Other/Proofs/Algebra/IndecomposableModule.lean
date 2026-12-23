import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Order.Disjoint

/-!
# Indecomposable modules
-/

namespace Canon

/-- A module is indecomposable when it is non-zero and has no two non-zero submodules that are
complements of each other.


-/
def IsIndecomposableModule (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  Nontrivial M ∧ ∀ p q : Submodule R M, IsCompl p q → p = ⊥ ∨ q = ⊥

end Canon
