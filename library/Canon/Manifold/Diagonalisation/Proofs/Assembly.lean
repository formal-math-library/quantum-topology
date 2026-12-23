/-
Diagonalisation of a negative definite intersection form for a chosen Riemannian metric, from the
index formula, the existence of spin-c structures and the Seiberg-Witten bound.
-/
import Canon.Manifold.Diagonalisation.Proofs.Reduction

/-!
# Assembly of the diagonalisation theorem

The index formula `ind D = (c₁² - σ)/8` makes the squares of two first Chern classes of spin-c
structures differ by a multiple of eight, which is the integrality that the existence of spin-c
structures with prescribed characteristic class uses.

## Main results

* `Manifold.SpincStructureFour.exists_eight_mul_of_index`: Chern squares differ by multiples
  of eight.
* `BordismB.ClosedOrientedManifold.exists_basis_neg_one_of_index`: the diagonalisation from the
  index formula, existence of spin-c structures given that integrality, and the bound on the index.
-/

open AlgebraicTopology Bundle Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.SpincStructureFour

/-- If every spin-c structure of a closed four-manifold has a Dirac operator of index
`(c₁² - σ)/8`, the squares of the first Chern classes of two spin-c structures differ by a multiple
of eight. -/
theorem exists_eight_mul_of_index {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) ∞ X]
    {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : X => TangentSpace (𝓡 4) x)} {o : Orientation (𝓡 4) X}
    (hindex : ∀ (S : SpincStructureFour g o) (A : DeterminantConnection S),
      (∃! D, A.IsDiracOperator D) ∧ ∀ D q, A.IsDiracOperator D →
        A.lineConnection.IsChernSquare o q →
          (D.index : ℝ) = (q - (Manifold.signature 1 o : ℝ)) / 8)
    (S S' : SpincStructureFour g o) (A : DeterminantConnection S)
    (A' : DeterminantConnection S') (q q' : ℝ)
    (hq : A.lineConnection.IsChernSquare o q)
    (hq' : A'.lineConnection.IsChernSquare o q') : ∃ k : ℤ, q' - q = 8 * k := by
  obtain ⟨D, hD, -⟩ := (hindex S A).1
  obtain ⟨D', hD', -⟩ := (hindex S' A').1
  have h := (hindex S A).2 D q hD hq
  have h' := (hindex S' A').2 D' q' hD' hq'
  refine ⟨D'.index - D.index, ?_⟩
  push_cast
  linarith

end Manifold.SpincStructureFour

namespace BordismB.ClosedOrientedManifold

variable {M : ClosedOrientedManifold (2 + 2)}
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M.carrier => TangentSpace (𝓡 4) x)}

open Manifold.SpincStructureFour in
/-- A negative definite intersection form is minus the standard one if, for one metric, the index
formula holds, every characteristic class is the first Chern class of a spin-c structure once
Chern squares differ by multiples of eight, and the index of no Dirac operator is positive. -/
theorem exists_basis_neg_one_of_index
    {Q : LinearMap.BilinForm ℤ (singularCohomologyB ℤ M.carrier ℤ 2 ⧸
      Submodule.torsion ℤ (singularCohomologyB ℤ M.carrier ℤ 2))}
    (hQ : M.IsCupPairing ℤ (Q.compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _)))
    (hneg : ∀ x, x ≠ 0 → Q x x < 0)
    (hindex : ∀ (S : Manifold.SpincStructureFour g M.orientation) (A : DeterminantConnection S),
      (∃! D, A.IsDiracOperator D) ∧ ∀ D q, A.IsDiracOperator D →
        A.lineConnection.IsChernSquare M.orientation q →
          (D.index : ℝ) = (q - (Manifold.signature 1 M.orientation : ℝ)) / 8)
    (hex : (∀ (S S' : Manifold.SpincStructureFour g M.orientation) (A : DeterminantConnection S)
        (A' : DeterminantConnection S') (q q' : ℝ),
        A.lineConnection.IsChernSquare M.orientation q →
          A'.lineConnection.IsChernSquare M.orientation q' → ∃ k : ℤ, q' - q = 8 * k) →
      ∀ c, (∀ x, Even (Q c x + Q x x)) →
        ∃ (S : Manifold.SpincStructureFour g M.orientation) (A : DeterminantConnection S),
          A.lineConnection.IsChernSquare M.orientation ((Q c c : ℤ) : ℝ))
    (hle : ∀ (S : Manifold.SpincStructureFour g M.orientation) (A : DeterminantConnection S) D,
      A.IsDiracOperator D →
        finrank ℂ (LinearMap.ker D) ≤ finrank ℂ (S.minusSections ⧸ LinearMap.range D)) :
    ∃ (n : ℕ) (b : Basis (Fin n) ℤ (singularCohomologyB ℤ M.carrier ℤ 2 ⧸
        Submodule.torsion ℤ (singularCohomologyB ℤ M.carrier ℤ 2))),
      ∀ i j, Q (b i) (b j) = if i = j then -1 else 0 :=
  exists_basis_neg_one_of_spinc hQ hneg
    (hex (Manifold.SpincStructureFour.exists_eight_mul_of_index hindex)) hindex hle

end BordismB.ClosedOrientedManifold
