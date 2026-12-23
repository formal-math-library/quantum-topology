/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StatementNotions.UpperClusterAlgebra.LaurentRings
import Canon.Lemmas.StatementNotions.UpperClusterAlgebra.Surface
import Canon.MarkedSurface.BandGraph.Proofs.AtSeed
import Canon.MarkedSurface.BandGraph.Proofs.CurveElement
import Canon.MarkedSurface.BandGraph.Proofs.Laurent
import Canon.MarkedSurface.BandGraph.Statements
import Canon.MarkedSurface.SnakeGraph.Proofs

/-!
# The bangles basis

The proof of `MarkedSurface.bangles_basis`.

## Main results

* `MarkedSurface.bangles_basis_proved`
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace MarkedSurface

open ClusterAlgebra Cluster

universe u v

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]

/-- **The bangles basis.**

Route: Musiker, Schiffler and Williams expand bangles by snake and band graphs, get spanning from
skein relations, and get independence from leading terms with distinct g-vectors.  Cluster variables
are those of the arcs, by Fomin, Shapiro and Thurston
(`FurtherTheory.MarkedSurface.exists_isClusterArcCorrespondence`).  Departure: the variables of arcs
and the values of loops, with boundary segments weighted
(`MarkedSurface.Realisation.exists_isRealisedValue`), are traces of the classical skein algebra of
a smooth model, so independence and spanning come from the lamination basis of that algebra
(`MarkedSurface.Realisation.linearIndependent_curveProduct`,
`MarkedSurface.Realisation.prod_mem_span_curveProduct`), and coefficients of full rank follow by
homogeneity (`MarkedSurface.bangles_basis_of_weights`). That they are a basis of the upper cluster
algebra too follows, as for Muller, from its equality with the cluster algebra
(`StatementNotions.UpperClusterAlgebra.mem_clusterAlgebra_iff_forall_mem_laurentRing`). -/
theorem bangles_basis_proved {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S}
    (hS : IsBordered o M) (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hM : 2 ≤ M.card) {n : ℕ}
    (T : Fin n → Arc (𝓡∂ 2) M) (hT : Function.Injective T)
    (hTri : IsIdealTriangulation (Set.range T)) :
    Nonempty (Realisation o T) ∧
    ∀ (R : Realisation o T) {m : ℕ} {P : Type u} [CoefficientSemifield P] (gen : Fin m → P),
      IsTropicalSemifield gen →
      ∀ {F : Type v} [Field F] [Algebra (MonoidAlgebra ℤ P) F] (S₀ : SemifieldSeed P F (Fin n))
        (C : Matrix (Fin m) (Fin n) ℤ),
      ∀ (hB₀ : S₀.B = R.matrix), (∀ j, S₀.y j = ∏ i, gen i ^ C i j) →
      ((Matrix.fromRows S₀.B C).map (fun z : ℤ => (z : ℚ))).rank = n →
      (∃ φ, IsClusterArcCorrespondence T S₀ φ ∧ Function.Bijective fun z => (φ z).arc) ∧
      (∀ c, ∃! z, IsCurveElement R S₀ c z) ∧
        (∀ φ, IsClusterArcCorrespondence T S₀ φ →
          ∀ z, curveElement hS hbd hT hTri R hB₀ (Sum.inl (φ z).arc) = z.1) ∧
        (∀ i, curveElement hS hbd hT hTri R hB₀ (Sum.inl (T i)) = S₀.x i) ∧
        (∀ μ, bangleElement hS hbd hT hTri R hB₀ μ ∈ S₀.clusterAlgebra) ∧
        Function.Injective (bangleElement hS hbd hT hTri R hB₀) ∧
        LinearIndependent (MonoidAlgebra ℤ P) (bangleElement hS hbd hT hTri R hB₀) ∧
        Submodule.span (MonoidAlgebra ℤ P)
            (Set.range (bangleElement hS hbd hT hTri R hB₀)) = S₀.clusterAlgebra.toSubmodule ∧
        Submodule.span (MonoidAlgebra ℤ P) (Set.range (bangleElement hS hbd hT hTri R hB₀)) =
          (StatementNotions.upperClusterAlgebra (MonoidAlgebra.of ℤ P) S₀.algebraicIndependent
            S₀.generates S₀.y S₀.skewSymmetrizable).toSubmodule :=
  ⟨(clusterVariable_eq_snakeGraph_sum_proved.{u, v} hS T hT hTri).1,
    fun R _ _ _ _ hgen _ _ _ S₀ _ hB₀ hy₀ hrank =>
      have ⟨hφ, _, hbasis⟩ := bangles_basis_at hS hbd hM hT hTri R hgen hB₀ hy₀ hrank
      have ⟨harc, hu⟩ := curveElement_spec hS hbd hT hTri R hB₀
      have ⟨φ, hc, hb⟩ := hφ
      have ⟨hx, hmem, hinj, hind, hspan⟩ :=
        hbasis φ (fun γ => curveElement hS hbd hT hTri R hB₀ (Sum.inl γ))
          (fun ℓ => curveElement hS hbd hT hTri R hB₀ (Sum.inr ℓ)) hc (harc φ hc) hu
      have hupper := SetLike.ext fun z =>
        (StatementNotions.UpperClusterAlgebra.mem_clusterAlgebra_iff_forall_mem_laurentRing hbd hM R
          hgen hB₀ hy₀ (by simpa using hrank)).trans
          StatementNotions.UpperClusterAlgebra.mem_upperClusterAlgebra_iff.symm
      ⟨⟨φ, hc, hb⟩, existsUnique_isCurveElement hS hbd hT hTri R hB₀, harc,
        hx, hmem, hinj, hind, hspan, hspan.trans (congrArg _ hupper)⟩⟩

end MarkedSurface

end
