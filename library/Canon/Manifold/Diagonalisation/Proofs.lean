/-
Proofs: a negative definite intersection form of a closed smooth four-manifold is diagonal.
-/
import Canon.Manifold.Diagonalisation.Proofs.FromIndex
import Canon.Manifold.Diagonalisation.Statements
import Canon.Manifold.SpincFour.Index.Proofs

/-!
# Proof of Donaldson's diagonalisation theorem

The index theorem of the spin-c Dirac operator and the Seiberg–Witten equations bound the square
of every characteristic class of a negative definite intersection form by minus the rank, and
Elkies' theorem then makes the form minus the standard one.
-/

open AlgebraicTopology Module

namespace BordismB.ClosedOrientedManifold

/-- **Donaldson's diagonalisation theorem.**

Route: Seiberg–Witten theory and Elkies' theorem in place of Donaldson's moduli spaces of
anti-self-dual connections. Negative definiteness leaves no closed self-dual two-form,
`eq_zero_of_isSelfDual`, so the monopole map becomes one odd compact field on spinors and the
Borsuk–Ulam theorem, `OddCompactField.exists_norm_eq_and_add_eq_zero`, makes the index of every
Dirac operator at most zero, `DeterminantConnection.finrank_ker_le_finrank_coker`. Every
characteristic class is the first Chern class of a spin-c structure,
`exists_isChernSquare_of_integrality`, so with the index theorem, `index_diracOperator_proved`,
and `signature_eq_neg_finrank` its square is at most minus the rank, and the theorem of Elkies,
`QuadraticForm.Elkies.exists_basis_neg_one`, gives the basis. Departures: no moduli space, no
transversality, no quotient by gauge, no reduction to vanishing first Betti number, and the
existence of spin-c structures is proved by an integrality argument on a double instead of the
formula of Wu. The form itself is `existsUnique_intersectionForm`. -/
theorem exists_basis_intersectionForm_eq_neg_one_proved (M : ClosedOrientedManifold (2 + 2)) :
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
  ⟨existsUnique_intersectionForm M, fun _ hQ hneg => exists_basis_neg_one_of_index_theorem
    Manifold.SpincStructureFour.DeterminantConnection.index_diracOperator_proved M hQ hneg⟩

end BordismB.ClosedOrientedManifold
