/-
Statement: the index of the Dirac operator of a spin-c structure on a closed four-manifold.
-/
import Canon.Manifold.ChernSquare
import Canon.Manifold.ClosedSignature
import Canon.Manifold.SpincFour.Dirac
import Mathlib.Algebra.Module.LinearMap.Index

/-!
# The index of the spin-c Dirac operator

On a closed oriented Riemannian four-manifold `X` with a spin-c structure and a unitary
connection `A` on its determinant line `L`, the operator `D_A : Γ(S⁺) → Γ(S⁻)` has finite
dimensional kernel and cokernel, and `dim ker - dim coker = (c₁(L)² - σ(X)) / 8`.
-/

open Bundle Module
open scoped Manifold ContDiff

namespace Manifold.SpincStructureFour.DeterminantConnection

/-- **The index theorem for the spin-c Dirac operator in dimension four.**  Let `X` be a closed
oriented Riemannian four-manifold with a spin-c structure and a unitary connection `A` on the
determinant line `L`.  Then `A` has exactly one Dirac operator from positive to negative
spinors and `c₁(L)²` is one number `q`; the kernel and the cokernel of the operator are finite
dimensional over `ℂ`, and its complex index is `(q - σ(X)) / 8`.

Catalogue: qt-thm-w-step-index-of-the-spin-c-dirac-operator -/
theorem index_diracOperator {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) ∞ X]
    (g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : X => TangentSpace (𝓡 4) x))
    (o : Orientation (𝓡 4) X) (S : SpincStructureFour g o) (A : DeterminantConnection S) :
    (∃! D, A.IsDiracOperator D) ∧ (∃! q, A.lineConnection.IsChernSquare o q) ∧
      ∀ D q, A.IsDiracOperator D → A.lineConnection.IsChernSquare o q →
        Module.Finite ℂ (LinearMap.ker D) ∧
          Module.Finite ℂ (S.minusSections ⧸ LinearMap.range D) ∧
            (D.index : ℝ) = (q - (signature 1 o : ℝ)) / 8 :=
  sorry

end Manifold.SpincStructureFour.DeterminantConnection
