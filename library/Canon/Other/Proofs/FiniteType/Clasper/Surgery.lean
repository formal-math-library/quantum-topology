import Canon.Other.Proofs.FiniteType.Clasper.Basic
import Canon.Other.Proofs.FiniteType.HomologySphere.FramedSurgery
import Canon.Other.Proofs.Knot.Manifold.ProperLink

/-!
# Surgery on graph claspers

Surgery on a graph clasper is surgery on its associated framed link, which has two components for
each edge and lies in the regular neighbourhood of the clasper. A clasper is tame when this
surgery gives back the manifold by a map that is the identity outside the neighbourhood; it then
carries links in the manifold to links in the same manifold.
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Canon

open Clasper

namespace GraphClasper

variable {E H H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace H'] {J : ModelWithCorners ℝ E H}
  {J' : ModelWithCorners ℝ E H'} {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J' ∞ N]
  {o : ManifoldOrientation J M}

/-- The tubes `τ` give the framed link of a graph clasper: one component for each half of an
edge, made of hairpins in the charts at its two ends and framed by their planes, so that the
leaves met at a node are Borromean rings and the two halves of an edge clasp.

-/
def IsSurgeryLink (G : GraphClasper o) (τ : Fin G.numEdges × Bool → Circle × ℂ → M) : Prop :=
  IsFramedLinkTubes o τ ∧ ∀ i, range (τ i) ⊆ interior G.region ∧
    coreCircle (τ i) = G.halfEdgeImage i hairpin ∧
    ∀ z, ∀ t ∈ Icc (-1 : ℝ) 1, τ i (z, (t : ℂ)) ∈ G.halfEdgeImage i framingPlane

/-- The oriented manifold `N` is the result `M^G` of surgery on the graph clasper.

-/
def IsSurgery (G : GraphClasper o) (o' : ManifoldOrientation J' N) : Prop :=
  ∃ τ, G.IsSurgeryLink τ ∧ IsFramedSurgery o o' τ

/-- The map `ψ` identifies the result of surgery on the graph clasper with `M` and is the
identity outside the regular neighbourhood of the clasper.

-/
def IsTamingMap (G : GraphClasper o) (ψ : M → M) : Prop :=
  ∃ τ σ, G.IsSurgeryLink τ ∧ IsFramedSurgeryGluing o o τ σ ψ ∧ ∀ x ∉ G.region, ψ x = x

variable [T2Space M] {c a : ℕ}

/-- The link `L'` is the result `L^G` of surgery on the tame clasper `G` for the link `L`, up to
isotopy relative to the end points.

-/
def IsSurgeryResult (G : GraphClasper o) (L L' : ProperLink J M c a) : Prop :=
  G.IsFor L.image ∧ ∃ ψ, G.IsTamingMap ψ ∧ ∃ L'' : ProperLink J M c a,
    (∀ i t, L''.circle i t = ψ (L.circle i t)) ∧
    (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, L''.arc i t = ψ (L.arc i t)) ∧ L''.IsIsotopic L'

end GraphClasper

end Canon
