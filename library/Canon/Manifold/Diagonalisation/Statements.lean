/-
Statement: a negative definite intersection form of a closed smooth four-manifold is diagonal.
-/
import Canon.Bordism.Lagrangian
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Donaldson's diagonalisation theorem

Let `M` be a closed oriented smooth four-manifold and let `T` be the torsion subgroup of
`H²(M; ℤ)`.  The cup product pairing descends to a unique bilinear form `Q` on `H²(M; ℤ) / T`,
the intersection form.  The theorem says that if `Q` is negative definite, then in some basis
its matrix is minus the identity.
-/

open AlgebraicTopology Module

namespace BordismB.ClosedOrientedManifold

/-- **Donaldson's diagonalisation theorem.**  For a closed oriented smooth four-manifold `M`
exactly one bilinear form on `H²(M; ℤ)` modulo torsion induces the cup product pairing of `M`,
and if this form takes a negative value on every nonzero `x` paired with itself, then the group
has a finite basis in which the form is diagonal with every diagonal entry `-1`.

Catalogue: qt-thm-w-step-donaldson-diagonalisation -/
theorem exists_basis_intersectionForm_eq_neg_one (M : ClosedOrientedManifold (2 + 2)) :
    (∃! Q : LinearMap.BilinForm ℤ (singularCohomologyB ℤ M.carrier ℤ 2 ⧸
        Submodule.torsion ℤ (singularCohomologyB ℤ M.carrier ℤ 2)),
      M.IsCupPairing ℤ (Q.compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _))) ∧
    ∀ Q : LinearMap.BilinForm ℤ (singularCohomologyB ℤ M.carrier ℤ 2 ⧸
        Submodule.torsion ℤ (singularCohomologyB ℤ M.carrier ℤ 2)),
      M.IsCupPairing ℤ (Q.compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _)) →
        (∀ x, x ≠ 0 → Q x x < 0) →
          ∃ (n : ℕ) (b : Basis (Fin n) ℤ (singularCohomologyB ℤ M.carrier ℤ 2 ⧸
              Submodule.torsion ℤ (singularCohomologyB ℤ M.carrier ℤ 2))),
            ∀ i j, Q (b i) (b j) = if i = j then -1 else 0 :=
  sorry

end BordismB.ClosedOrientedManifold
