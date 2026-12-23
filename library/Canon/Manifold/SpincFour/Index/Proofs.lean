/-
Proofs: the index of the Dirac operator of a spin-c structure on a closed four-manifold.
-/
import Canon.Manifold.SpincFour.Index.Statements
import Canon.Lemmas.Manifold.HermitianLineConnection.ChernSquare
import Canon.Lemmas.Manifold.SpincFour.DiracPlusHalf
import Canon.Lemmas.Manifold.SpincFour.IndexFormula
import Canon.Lemmas.Manifold.SpincFour.TwistedIndex

/-!
# Proof of the index theorem for the spin-c Dirac operator

The Dirac operator on positive spinors is the first half of the operator of the graded spinor
bundle. Eight times its index plus the index of the same operator twisted by the dual spinors is
the square of the first Chern class, by the local index formula, and the twisted index is the
signature, by the Hodge theorem.
-/

open Bundle Module
open scoped Manifold ContDiff

set_option synthInstance.maxHeartbeats 100000
set_option maxSynthPendingDepth 3

namespace Manifold.SpincStructureFour.DeterminantConnection

/-- **The index theorem for the spin-c Dirac operator in dimension four.**

Route: a heat-trace proof in place of the general index theorem of Atiyah and Singer and of the
Hirzebruch signature theorem. McKean–Singer and the local limit of the supertrace give the index
of a graded Dirac bundle as an integral of a density, `GaugedCharts.index_eq_sum_weightIntegral`;
for the spinors and for the spinors twisted by their dual the densities combine to the Chern–Weil
density of the determinant line, `GaugedCharts.eight_mul_frameDensity_add`, so eight times the
index plus the twisted index is the Chern square, `eight_mul_index_add`; the twisted operator is
`d + δ` on forms, so by Hodge theory its index is the signature, `index_twisted_eq_signature`.
Existence and uniqueness of the operator is `existsUnique_isDiracOperator`, finiteness
`IsDiracOperator.finite_index_eq`, and the Chern square is one number by
`HermitianLineConnection.existsUnique_isChernSquare`. -/
theorem index_diracOperator_proved {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) ∞ X]
    (g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : X => TangentSpace (𝓡 4) x))
    (o : Orientation (𝓡 4) X) (S : SpincStructureFour g o) (A : DeterminantConnection S) :
    (∃! D, A.IsDiracOperator D) ∧ (∃! q, A.lineConnection.IsChernSquare o q) ∧
      ∀ D q, A.IsDiracOperator D → A.lineConnection.IsChernSquare o q →
        Module.Finite ℂ (LinearMap.ker D) ∧
          Module.Finite ℂ (S.minusSections ⧸ LinearMap.range D) ∧
            (D.index : ℝ) = (q - (signature 1 o : ℝ)) / 8 := by
  refine ⟨existsUnique_isDiracOperator A, A.lineConnection.existsUnique_isChernSquare o,
    fun D q hD hq => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hD.finite_index_eq
  refine ⟨h₁, h₂, ?_⟩
  have h := A.eight_mul_index_add hq
  rw [A.index_twisted_eq_signature] at h
  rw [h₃, eq_div_iff (by norm_num : (8 : ℝ) ≠ 0), eq_sub_iff_add_eq, ← h]
  ring

end Manifold.SpincStructureFour.DeterminantConnection
