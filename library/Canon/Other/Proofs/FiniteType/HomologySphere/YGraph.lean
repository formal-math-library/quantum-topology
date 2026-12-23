import Canon.Other.Proofs.FiniteType.HomologySphere.FramedSurgery
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# Y-graphs and their surgery links

The standard handlebody of genus three is taken to be `ℝ³` less three skew lines. In it sit the
Borromean rings, three ellipses in the coordinate planes, and three leaves, circles each linking
one ellipse and one of the lines. A Y-graph in an oriented 3-manifold is an orientation-preserving
embedding of this handlebody, and surgery along it is surgery on the image of this six-component
link, all framings zero.
-/

noncomputable section

open Topology Module
open scoped Manifold ContDiff

namespace Canon

/-- The complement in `ℝ³` of three skew lines, one for each cyclic shift `(a, b, c)` of the
coordinates, where it is `a = 7/3, c = 0`: an open handlebody of genus three. -/
def yGraphDomain : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∀ j : Fin 3, ¬(p j = 7 / 3 ∧ p (j + 2) = 0)}

/-- The six curves of the surgery link of the standard Y-graph, as sets: for each cyclic shift
`(a, b, c)` of the coordinates an ellipse `a²/4 + b² = 1, c = 0` of the Borromean rings, and a
leaf, the circle of radius `1/2` about the point `a = 2, b = c = 0` in the plane `b = 0`. -/
def yGraphComponent : Bool × Fin 3 → Set (EuclideanSpace ℝ (Fin 3))
  | (false, j) => {p | p j ^ 2 / 4 + p (j + 1) ^ 2 = 1 ∧ p (j + 2) = 0}
  | (true, j) => {p | (p j - 2) ^ 2 + p (j + 2) ^ 2 = 1 / 4 ∧ p (j + 1) = 0}

/-- Tubes of the surgery link of the standard Y-graph: disjoint oriented tubes inside the
handlebody about the six curves, each with framing zero in `ℝ³`. -/
def IsStandardYGraphTubes (θ : Bool × Fin 3 → Circle × ℂ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ c, IsSeifertFramedTube (standardOrientation 3) (yGraphComponent c) (θ c) ∧
    Set.range (θ c) ⊆ yGraphDomain) ∧
  Pairwise fun c d => Disjoint (Set.range (θ c)) (Set.range (θ d))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- A Y-graph in an oriented 3-manifold, given through its regular neighbourhood: an embedding
of the standard open handlebody of genus three by orientation-preserving local diffeomorphisms.

-/
structure IsYGraph (o : ManifoldOrientation (𝓡 3) M)
    (e : EuclideanSpace ℝ (Fin 3) → M) : Prop where
  isOpenEmbedding : IsOpenEmbedding fun p : yGraphDomain => e p
  isLocalDiffeomorphAt : ∀ p ∈ yGraphDomain,
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ e p
  orientation : ∀ p ∈ yGraphDomain, PreservesOrientation
    (differential (𝓡 3) (𝓡 3) e p).toLinearMap ((standardOrientation 3).orient p) (o.orient (e p))

/-- A family of disjoint Y-graphs in an oriented 3-manifold.
-/
structure IsYGraphFamily {ι : Type*} (o : ManifoldOrientation (𝓡 3) M)
    (e : ι → EuclideanSpace ℝ (Fin 3) → M) : Prop where
  yGraph : ∀ i, IsYGraph o (e i)
  disjoint : Pairwise fun i j => Disjoint (e i '' yGraphDomain) (e j '' yGraphDomain)

/-- The tubes `τ` are a surgery link of the family `e` of disjoint Y-graphs in the oriented
3-manifold `M`: standard tubes in the handlebody, carried into `M` by each of the embeddings.
Surgery along the Y-graphs is surgery on this framed link.

-/
def IsYGraphSurgeryLink {ι : Type*} (o : ManifoldOrientation (𝓡 3) M)
    (e : ι → EuclideanSpace ℝ (Fin 3) → M) (τ : ι × Bool × Fin 3 → Circle × ℂ → M) : Prop :=
  IsYGraphFamily o e ∧ ∃ θ, IsStandardYGraphTubes θ ∧ ∀ i c, τ (i, c) = e i ∘ θ c

end Canon
