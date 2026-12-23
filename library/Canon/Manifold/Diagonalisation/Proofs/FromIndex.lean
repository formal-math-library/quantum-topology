/-
Donaldson's diagonalisation from the index theorem of the spin-c Dirac operator.
-/
import Canon.Lemmas.FloerAnalysis.EN.RiemannianMetric
import Canon.Lemmas.Manifold.Diagonalisation.MonopoleMap.DiracIndex
import Canon.Manifold.Diagonalisation.Proofs.Assembly
import Canon.Manifold.Diagonalisation.Proofs.Classes
import Canon.Manifold.Diagonalisation.Proofs.SelfDual

/-!
# Diagonalisation from the index theorem

Given the index theorem of the spin-c Dirac operator on every closed four-manifold, a negative
definite intersection form is minus the standard form: a Riemannian metric is chosen, every
characteristic class is the first Chern class of a spin-c structure, and the monopole map bounds
the index as there are no closed self-dual two-forms.

## Main results

* `BordismB.ClosedOrientedManifold.exists_basis_neg_one_of_index_theorem`: the diagonalisation.
-/

open AlgebraicTopology Bundle Module Manifold.SpincStructureFour
open scoped Manifold ContDiff

noncomputable section

namespace BordismB.ClosedOrientedManifold

/-- **The diagonalisation from the index theorem.** -/
theorem exists_basis_neg_one_of_index_theorem
    (hindexThm : ∀ {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
      [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) ∞ X]
      (g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
        (fun x : X => TangentSpace (𝓡 4) x))
      (o : Manifold.Orientation (𝓡 4) X) (S : Manifold.SpincStructureFour g o)
      (A : DeterminantConnection S),
      (∃! D, A.IsDiracOperator D) ∧ (∃! q, A.lineConnection.IsChernSquare o q) ∧
      ∀ D q, A.IsDiracOperator D → A.lineConnection.IsChernSquare o q →
        Module.Finite ℂ (LinearMap.ker D) ∧
          Module.Finite ℂ (S.minusSections ⧸ LinearMap.range D) ∧
            (D.index : ℝ) = (q - (Manifold.signature 1 o : ℝ)) / 8)
    (M : ClosedOrientedManifold (2 + 2))
    {Q : LinearMap.BilinForm ℤ (singularCohomologyB ℤ M.carrier ℤ 2 ⧸
      Submodule.torsion ℤ (singularCohomologyB ℤ M.carrier ℤ 2))}
    (hQ : M.IsCupPairing ℤ (Q.compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _)))
    (hneg : ∀ x, x ≠ 0 → Q x x < 0) :
    ∃ (n : ℕ) (b : Basis (Fin n) ℤ (singularCohomologyB ℤ M.carrier ℤ 2 ⧸
        Submodule.torsion ℤ (singularCohomologyB ℤ M.carrier ℤ 2))),
      ∀ i j, Q (b i) (b j) = if i = j then -1 else 0 := by
  rcases isEmpty_or_nonempty M.carrier with hM | hM
  · have : Subsingleton (singularCochain M.carrier ℤ 2) := ⟨fun φ ψ => funext fun σ =>
      (IsEmpty.false (SingularSimplex.toMap σ (stdSimplex.vertex 0))).elim⟩
    have : Subsingleton (singularCohomologyB ℤ M.carrier ℤ 2) :=
      Function.Surjective.subsingleton (Submodule.Quotient.mk_surjective _)
    exact ⟨0, Basis.empty _, fun i => i.elim0⟩
  obtain ⟨g⟩ := FloerAnalysis.exists_riemannianMetric (E := EuclideanSpace ℝ (Fin 4))
    (M := M.carrier)
  refine exists_basis_neg_one_of_index (g := g) hQ hneg
    (fun S A => ⟨(hindexThm g M.orientation S A).1, fun D q hD hq =>
      ((hindexThm g M.orientation S A).2.2 D q hD hq).2.2⟩)
    (fun _ c hc => exists_isChernSquare_of_integrality g (fun Y _ _ _ _ _ g' o' =>
      exists_eight_mul_of_index fun S A => ⟨(hindexThm g' o' S A).1, fun D q hD hq =>
        ((hindexThm g' o' S A).2.2 D q hD hq).2.2⟩) hQ hc)
    fun S A D hD => ?_
  obtain ⟨q, hq, -⟩ := (hindexThm g M.orientation S A).2.1
  have := ((hindexThm g M.orientation S A).2.2 D q hD hq).2.1
  exact DeterminantConnection.finrank_ker_le_finrank_coker hD fun η hs hd hsd =>
    eq_zero_of_isSelfDual hQ hneg g hs hsd hd

end BordismB.ClosedOrientedManifold
