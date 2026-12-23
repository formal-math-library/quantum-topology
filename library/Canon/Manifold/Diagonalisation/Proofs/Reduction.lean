/-
Diagonalisation of a negative definite intersection form from spin-c structures, the index
formula and the Seiberg-Witten bound on the index.
-/
import Canon.Lemmas.QuadraticForm.Elkies.Basis
import Canon.Manifold.Diagonalisation.Proofs.RealForm
import Canon.Manifold.SpincFour.Index.Statements

/-!
# Reduction of the diagonalisation theorem

By Elkies' theorem a negative definite unimodular form of rank `n` is minus the standard form as
soon as every characteristic class `c` has `c² ≤ -n`.  For a closed oriented four-manifold `X`
this inequality follows from three facts about a metric on `X`: every characteristic class has the
square of the first Chern class of some spin-c structure, the index of its Dirac operator is
`(c² - σ)/8`, and this index is at most zero.

## Main results

* `BordismB.ClosedOrientedManifold.exists_basis_neg_one_of_forall_characteristic`: the algebraic
  reduction.
* `BordismB.ClosedOrientedManifold.apply_self_le_of_spinc`: the inequality from the three facts.
* `BordismB.ClosedOrientedManifold.exists_basis_neg_one_of_spinc`: their combination.
-/

open AlgebraicTopology Bundle Module
open scoped Manifold ContDiff

noncomputable section

namespace BordismB.ClosedOrientedManifold

variable {M : ClosedOrientedManifold (2 + 2)}
  {Q : LinearMap.BilinForm ℤ (singularCohomologyB ℤ M.carrier ℤ 2 ⧸
    Submodule.torsion ℤ (singularCohomologyB ℤ M.carrier ℤ 2))}

/-- If every characteristic class of a negative definite intersection form has square at most
minus the rank, the form is minus the standard one. -/
theorem exists_basis_neg_one_of_forall_characteristic
    (hQ : M.IsCupPairing ℤ (Q.compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _)))
    (hneg : ∀ x, x ≠ 0 → Q x x < 0)
    (hc : ∀ c, (∀ x, Even (Q c x + Q x x)) →
      Q c c ≤ -(finrank ℤ (singularCohomologyB ℤ M.carrier ℤ 2 ⧸
        Submodule.torsion ℤ (singularCohomologyB ℤ M.carrier ℤ 2)) : ℤ)) :
    ∃ (n : ℕ) (b : Basis (Fin n) ℤ (singularCohomologyB ℤ M.carrier ℤ 2 ⧸
        Submodule.torsion ℤ (singularCohomologyB ℤ M.carrier ℤ 2))),
      ∀ i j, Q (b i) (b j) = if i = j then -1 else 0 :=
  have := finite_cohomology_mod_torsion M
  have := free_cohomology_mod_torsion M
  QuadraticForm.Elkies.exists_basis_neg_one (intersectionForm_comm hQ) hneg
    (intersectionForm_bijective hQ) hc

variable {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M.carrier => TangentSpace (𝓡 4) x)}

open Manifold.SpincStructureFour in
/-- If a spin-c structure has `c₁² = Q c c` and its Dirac operator has the index `(c₁² - σ)/8`,
which is at most zero, then `Q c c` is at most minus the rank. -/
theorem apply_self_le_of_spinc
    (hQ : M.IsCupPairing ℤ (Q.compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _)))
    (hneg : ∀ x, x ≠ 0 → Q x x < 0)
    {c : singularCohomologyB ℤ M.carrier ℤ 2 ⧸
      Submodule.torsion ℤ (singularCohomologyB ℤ M.carrier ℤ 2)}
    {S : Manifold.SpincStructureFour g M.orientation}
    {D : S.plusSections →ₗ[ℂ] S.minusSections} {q : ℝ} (hq : q = (Q c c : ℤ))
    (hindex : (D.index : ℝ) = (q - (Manifold.signature 1 M.orientation : ℝ)) / 8)
    (hle : finrank ℂ (LinearMap.ker D) ≤ finrank ℂ (S.minusSections ⧸ LinearMap.range D)) :
    Q c c ≤ -(finrank ℤ (singularCohomologyB ℤ M.carrier ℤ 2 ⧸
        Submodule.torsion ℤ (singularCohomologyB ℤ M.carrier ℤ 2)) : ℤ) := by
  have hi : D.index ≤ 0 := by
    rw [LinearMap.index_eq_finrank_sub]
    omega
  have hi' : (D.index : ℝ) ≤ 0 := by exact_mod_cast hi
  rw [hindex, hq, signature_eq_neg_finrank hQ hneg] at hi'
  have : ((Q c c : ℤ) : ℝ) ≤ ((-(finrank ℤ (singularCohomologyB ℤ M.carrier ℤ 2 ⧸
      Submodule.torsion ℤ (singularCohomologyB ℤ M.carrier ℤ 2)) : ℤ) : ℤ) : ℝ) := by
    push_cast at hi' ⊢
    linarith
  exact_mod_cast this

open Manifold.SpincStructureFour in
/-- The diagonalisation from spin-c structures with every characteristic square, the index
formula and the bound on the index. -/
theorem exists_basis_neg_one_of_spinc
    (hQ : M.IsCupPairing ℤ (Q.compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _)))
    (hneg : ∀ x, x ≠ 0 → Q x x < 0)
    (hex : ∀ c, (∀ x, Even (Q c x + Q x x)) →
      ∃ (S : Manifold.SpincStructureFour g M.orientation) (A : DeterminantConnection S),
        A.lineConnection.IsChernSquare M.orientation ((Q c c : ℤ) : ℝ))
    (hindex : ∀ (S : Manifold.SpincStructureFour g M.orientation) (A : DeterminantConnection S),
      (∃! D, A.IsDiracOperator D) ∧ ∀ D q, A.IsDiracOperator D →
        A.lineConnection.IsChernSquare M.orientation q →
          (D.index : ℝ) = (q - (Manifold.signature 1 M.orientation : ℝ)) / 8)
    (hle : ∀ (S : Manifold.SpincStructureFour g M.orientation) (A : DeterminantConnection S) D,
      A.IsDiracOperator D →
        finrank ℂ (LinearMap.ker D) ≤ finrank ℂ (S.minusSections ⧸ LinearMap.range D)) :
    ∃ (n : ℕ) (b : Basis (Fin n) ℤ (singularCohomologyB ℤ M.carrier ℤ 2 ⧸
        Submodule.torsion ℤ (singularCohomologyB ℤ M.carrier ℤ 2))),
      ∀ i j, Q (b i) (b j) = if i = j then -1 else 0 :=
  exists_basis_neg_one_of_forall_characteristic hQ hneg fun c hc => by
    obtain ⟨S, A, hq⟩ := hex c hc
    obtain ⟨D, hD, -⟩ := (hindex S A).1
    exact apply_self_le_of_spinc hQ hneg rfl ((hindex S A).2 D _ hD hq) (hle S A D hD)

end BordismB.ClosedOrientedManifold
