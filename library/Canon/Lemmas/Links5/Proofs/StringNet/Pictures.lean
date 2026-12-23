/-
Pictures in the upper half of a disc.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.Collar
import Canon.Other.Proofs.QuantumInvariant.StringNet.Graph

/-!
# Pictures in the upper half of a disc

A sliced picture in a disc can be squeezed into the upper half and continued by vertical strands to
the bottom, so that there is room below it.

## Main definitions

* `Links5.StringNet.IsPicture`: in a disc a graph is a picture continued by strands.
-/

open CategoryTheory MonoidalCategory Set

namespace Links5.StringNet

open Canon.StringNet (SlicedNet unitSquare)

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}
  [TopologicalSpace S]

/-- In the disc `g` the graph is the picture `N` squeezed into the upper half, continued by vertical
strands to the bottom. -/
structure IsPicture {B : Canon.StringNet.BoundaryValue S C} (G : Canon.StringNet.GraphData B)
    (g : ℂ → S) {L : List (C × Bool)} (N : SlicedNet C L) : Prop where
  /-- The upper half presents the picture. -/
  presents : G.Presents (g ∘ SlicedNet.squeeze) N
  /-- The strands are pieces of edges. -/
  strand : ∀ i, ∃ e φ, G.RunsAlong g (strand L i) e φ
  /-- The edges meet the disc in the upper half and in the strands alone. -/
  edge_mem : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, G.edge e t ∈ g '' unitSquare →
    G.edge e t ∈ (g ∘ SlicedNet.squeeze) '' unitSquare ∨
      ∃ i, ∃ u ∈ Icc (0 : ℝ) 1, G.edge e t = g ((StringNet.strand L i).path u)
  /-- The vertices in the disc are in the upper half. -/
  vertex_mem : ∀ v, G.vertex v ∈ g '' unitSquare →
    G.vertex v ∈ (g ∘ SlicedNet.squeeze) '' unitSquare

end Links5.StringNet
