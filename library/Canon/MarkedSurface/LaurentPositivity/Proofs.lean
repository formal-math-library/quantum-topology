/-
Proof of the positivity of Laurent expansions in cluster algebras of bordered surfaces.
-/
import Canon.Lemmas.Cluster.Farey.TaggedPositive
import Canon.Lemmas.Cluster.SemifieldGroupRing
import Canon.Lemmas.MarkedSurface.ArcCurve.UnfoldedFace
import Canon.MarkedSurface.ClusterComplexIso.Proofs.BorderedAssembly
import Canon.MarkedSurface.LaurentPositivity.Statements
import Canon.Lemmas.MarkedSurface.TaggedArc.EnoughEdges
import Canon.MarkedSurface.TaggedArc.Proofs.PositiveLift

/-!
# Positivity for cluster algebras from surfaces

The proof of `MarkedSurface.clusterVariables_subset_positiveLaurent`.
-/

open Set
open scoped Manifold ContDiff

namespace MarkedSurface

open ClusterAlgebra Cluster

universe u v

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]

/-- **Positivity of Laurent expansions.**

Route: Musiker, Schiffler and Williams deduce positivity from their expansion formula over
perfect matchings, for principal coefficients, to which Fomin and Zelevinsky reduce the others; it
rests on the correspondence of Fomin, Shapiro and Thurston between seeds and tagged triangulations.
Here tagged flips mutate seeds of lengths normalised in the given semifield
(`Cluster.Farey.CuspModel.IsTaggedSeed.mutate`, from `Cluster.Farey.exists_start`), which needs
neither matchings nor that reduction: the turns of the development act by triangular matrices with
positive Laurent entries, and the circuit around a puncture gives the notched ends, so every length
is a positive Laurent expression (`Cluster.Farey.Chart.isLaurentPos_length`).  A closed surface with
one marked point needs no separate case, as only plain flips occur there. -/
theorem clusterVariables_subset_positiveLaurent_proved {o : Manifold.Orientation (𝓡∂ 2) S}
    {M : Finset S} (hS : IsBordered o M) {n : ℕ} (T : Fin n → Arc (𝓡∂ 2) M)
    (hT : Function.Injective T) (hTri : IsIdealTriangulation (Set.range T)) :
    (1 ≤ n ∧ ∀ U : Set (Arc (𝓡∂ 2) M), IsIdealTriangulation U → U.Finite ∧ U.ncard = n) ∧
      (∃! B, IsSignedAdjacencyMatrix o T B) ∧
      (∀ (P : Type u) [CoefficientSemifield P], IsDomain (MonoidAlgebra ℤ P)) ∧
      ∀ {P : Type u} [CoefficientSemifield P] {F : Type v} [Field F]
        [Algebra (MonoidAlgebra ℤ P) F] (S₀ : SemifieldSeed P F (Fin n)),
        IsSignedAdjacencyMatrix o T S₀.B →
          S₀.clusterVariables ⊆ (S₀.positiveLaurent : Set F) := by
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, κ, L, hL⟩ := hS.exists_isPositiveLift
  have := L.isFareyAction
  classical
  have hι := hS.hasEnoughEdges L
  refine ⟨⟨?_, fun U hU => ?_⟩, hL.existsUnique_isSignedAdjacencyMatrix hT hTri,
    fun P _ => CoefficientSemifield.isDomain_groupRing P, fun S₀ hB => ?_⟩
  · obtain ⟨m, T₀, π, h1, h2, h3, h4, -⟩ := L.exists_surface
    have : ConnectedSpace {x : S // x ∉ (↑M : Set S)} :=
      L.isQuotientCoveringMap.surjective.connectedSpace L.isQuotientCoveringMap.continuous
    obtain ⟨e, he⟩ := hS.exists_not_isBoundaryEdge T₀
      (FareySet.IdealTriangulation.reflTransGen_faceLinked_of_connectedSpace T₀)
    have hover : FareySet.IdealTriangulation.LiesOver G L.label T₀.side := ⟨π, h1, h2, h3, h4⟩
    obtain ⟨f⟩ := nonempty_equiv_innerEdge hι hT hTri
    exact Fin.pos (f ⟨e, (hover.isInnerEdge_iff e).2 he⟩)
  · obtain ⟨hfin, hcard⟩ := hL.finite_and_ncard_eq hU hTri
    exact ⟨hfin, hcard.trans ((ncard_range_of_injective hT).trans (Nat.card_fin n))⟩
  · refine Farey.clusterVariables_subset_positiveLaurent hι ((arcOrbit_injective L).comp hT) ?_
      ((hL.isSignedAdjacencyMatrix_iff hT hTri S₀.B).1 hB)
    have h := (isTriangulation_arcOrbit_iff L hι _).2 hTri
    rwa [← range_comp] at h

end MarkedSurface
