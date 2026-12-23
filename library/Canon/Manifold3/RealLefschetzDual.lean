/-
Poincaré–Lefschetz duality with real coefficients between H¹(N) and H₂(N, ∂N) of a 3-manifold.
-/
import Canon.AlgebraicTopology.CochainCup
import Canon.AlgebraicTopology.RelativeHomology
import Canon.AlgebraicTopology.SingularCohomology
import Canon.Lemmas.SingularCohomology.Simplex
import Canon.Manifold.FundamentalCycle
import Canon.Manifold3.RealClass
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Poincaré–Lefschetz duals of real first cohomology classes

For a compact oriented 3-manifold `N` with fundamental class `[N, ∂N]` the cap product
`v ↦ v ∩ [N, ∂N]` is an isomorphism of `H¹(N; ℝ)` with `H₂(N, ∂N; ℝ)`.  That it is an isomorphism
is a theorem; this file names the relation.

## Main definition

* `Manifold3.IsRealLefschetzDual o v z`: the class `z ∈ H₂(N, ∂N; ℝ)` is `v ∩ [N, ∂N]`.
-/

open scoped Manifold
open AlgebraicTopology CategoryTheory Simplicial Opposite

noncomputable section

namespace Manifold3

universe u

variable {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) 1 N] {x₀ : N}

/-- The image in `S₂(N, ∂N; ℝ)` of the cap product of a real 1-cochain `α` with an integral
3-chain `μ`: each simplex `σ` with coefficient `a` gives `a α(σ₀₁) σ₁₂₃`, the value of `α` on its
front edge times its back face. -/
def relativeCap (α : singularCochain N ℝ 1) (μ : singularChain N 3) :
    (relativeChainComplex ℝ (Set.univ : Set N) ((𝓡∂ 3).boundary N) (Set.subset_univ _)).X 2 :=
  μ.sum fun σ a => ((a : ℝ) * α ((TopCat.toSSet.obj (TopCat.of N)).map (frontFace 1 3).op σ)) •
    ((toRelativeChainComplex ℝ (Set.univ : Set N) ((𝓡∂ 3).boundary N) (Set.subset_univ _)).f 2).hom
      (singularChainComplexB.ofSimplex ℝ 2
        ⟨fun t => ⟨SingularSimplex.toMap
            ((TopCat.toSSet.obj (TopCat.of N)).map (backFace 2 3).op σ) t, Set.mem_univ _⟩,
          (SingularSimplex.toMap
            ((TopCat.toSSet.obj (TopCat.of N)).map (backFace 2 3).op σ)).continuous.subtype_mk _⟩)

/-- The class `z ∈ H₂(N, ∂N; ℝ)` is the **Poincaré–Lefschetz dual** `v ∩ [N, ∂N]` of the class
`v ∈ H¹(N; ℝ)` of a connected 3-manifold `N` with orientation `o`: there are a fundamental cycle `μ` for
`o` and a real singular 1-cocycle `α` whose value on every loop at the base point is that of `v`,
such that the cap product of `α` and `μ`, front edge times back face, is a relative cycle of
`(N, ∂N)` with class `z`.

See more: kitayama-survey-thurston-norm p.5
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.84.
See more: Friedl, Algebraic Topology I–VI (lecture notes), Theorem 88.1; Lemma 83.5; Ranicki, Algebraic
and Geometric Surgery, Theorem 4.8; Miller, Lectures on Algebraic Topology
Convention: in the cap product the cochain is evaluated on the front edge and the back face is kept; a relation, since that the dual exists and is unique is part of the duality theorem. -/
def IsRealLefschetzDual [ConnectedSpace N] (o : Manifold.Orientation (𝓡∂ 3) N)
    (v : RealFirstCohomology N x₀)
    (z : relativeHomology ℝ (Set.univ : Set N) ((𝓡∂ 3).boundary N) (Set.subset_univ _) 2) :
    Prop :=
  ∃ (μ : singularChain N 3) (α : singularCochain N ℝ 1),
    Manifold.IsFundamentalCycle o μ ∧ α ∈ singularCocyclesB ℝ N ℝ 1 ∧
    (∀ γ : Path x₀ x₀, α (SingularSimplex.ofPath γ) =
      v (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))) ∧
    ((relativeChainComplex ℝ (Set.univ : Set N) ((𝓡∂ 3).boundary N) (Set.subset_univ _)).sc 2).g.hom
      (relativeCap α μ) = 0 ∧
    cycleClass ℝ
      (relativeChainComplex ℝ (Set.univ : Set N) ((𝓡∂ 3).boundary N) (Set.subset_univ _)) 2
      (relativeCap α μ) = z

end Manifold3
