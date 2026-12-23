/-
The bound of Kneser and Haken on disjoint spheres.
-/
import Canon.Bridge.Proofs.KneserMilnor.Core
import Canon.Bridge.Proofs.KneserMilnor.PuncturedPiece
import Canon.Bridge.Proofs.KneserMilnor.SphereBound
import Canon.Manifold3.KneserHaken.Statements

/-!
# The Kneser–Haken bound, proved

Disjoint spheres, none bounding a ball and no two parallel, are bounded by the non-planar parts.
-/

open scoped Manifold ContDiff

namespace Manifold3

attribute [local instance 10000] ChainCompletePartialOrder.instOfCompleteLattice
  ChainCompletePartialOrder.toPartialOrder HeytingAlgebra.toOrderBot

/-- In a compact 3-manifold, among enough disjoint smooth spheres in the interior some
complementary component closes up to a punctured 3-cell, and there is a bound on those none of
which bounds a ball and no two of which are parallel.

Route: the source quotes this theorem of Kneser, assuming a known proof by normal surfaces in a
triangulation, and itself only sharpens the number for closed manifolds. As a departure, no
triangulation is used: a mesh, a finite complex smoothly embedded in a manifold around `M`, takes
its place, and what is counted are the non-planar parts (`KneserMilnor.exists_bound_nonplanarParts`:
cuts along discs and pushes across returning arcs bring systems of spheres to normal position in the
mesh). The spheres are collared, and in place of Alexander's theorem stands Brown's, that a collared
sphere in space bounds a ball (`Canon.exists_ball_of_collar`). So a planar piece with one end gives
a ball and one with two ends parallel spheres; the others have three ends or more, and the
transports with values in the group of order two, the first cohomology by which the classical proof
counts twisted bundles, bound the spheres by the parts
(`KneserMilnor.exists_bound_of_hasNonplanarParts`).
Beyond the same parts and classes some planar piece has no sphere twice on its boundary and is a
ball with round holes (`KneserMilnor.exists_bound_roundHoles`). -/
theorem exists_bound_disjoint_spheres_proved
    (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] :
    ∃ c : ℕ, ∀ (m : ℕ) (f : Fin m → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M),
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ (f i)) →
      (∀ i x, (𝓡∂ 3).IsInteriorPoint (f i x)) →
      Pairwise (fun i j => Disjoint (Set.range (f i)) (Set.range (f j))) →
      (c < m → ∃ x ∈ (⋃ i, Set.range (f i))ᶜ,
        IsPuncturedCell (closure (connectedComponentIn (⋃ i, Set.range (f i))ᶜ x))) ∧
      ((∀ i, ¬ BoundsBall (Set.range (f i))) →
        Pairwise (fun i j => ¬ AreParallelSpheres (Set.range (f i)) (Set.range (f j))) →
        m ≤ c) := by
  have hM := KneserMilnor.exists_bound_nonplanarParts M
    TopManifold.IsTopologicalManifold.of_chartedSpace
  obtain ⟨c₁, h₁⟩ := KneserMilnor.exists_bound_roundHoles M hM
  obtain ⟨c₂, h₂⟩ := KneserMilnor.exists_bound_of_hasNonplanarParts M hM
  exact ⟨max c₁ c₂, fun m f hf hint hdis =>
    ⟨fun hm => h₁ m f hf hint hdis ((le_max_left _ _).trans_lt hm),
      fun hball hpar => (h₂ m f hf hint hdis hball hpar).trans (le_max_right _ _)⟩⟩

end Manifold3
