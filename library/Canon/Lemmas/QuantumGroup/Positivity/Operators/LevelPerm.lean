/-
Permutations of the levels of the vertices.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Operators.Defs

/-!
# Permutations of the levels

A family of permutations of the levels, one for each vertex, permutes the variables of a weight.

* `QuantumGroup.PositivityRoute.levelPerm`: the permutation of the variables.
-/

namespace QuantumGroup.PositivityRoute

/-- A permutation of the levels of the vertices permutes the variables. -/
abbrev levelPerm {I : Type} (ν : I → ℕ) (σ : ∀ i, Equiv.Perm (Fin (ν i))) : Equiv.Perm (Var ν) :=
  Equiv.sigmaCongrRight σ

end QuantumGroup.PositivityRoute
