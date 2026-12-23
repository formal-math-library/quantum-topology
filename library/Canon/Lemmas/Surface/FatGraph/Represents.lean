/-
Fat maps which represent a mapping class of a punctured surface.
-/
import Canon.Lemmas.Surface.FatGraph.Space
import Canon.Surface.Homeotopy
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Homotopy.Basic

/-!
# Representatives of a mapping class

A fat map of a fat graph to itself represents a mapping class when the thickening of the blown up
graph is the surface and, on that graph, a homeomorphism of the class is homotopic to the induced
map of graphs.  Its growth is measured by the lengths which its image multiplies by at most a
given factor.

* `Surface.FatGraph.Represents`: fat maps representing a mapping class.
* `Surface.FatGraph.FatMap.GrowthLE`, `Surface.FatGraph.FatMap.growth`: the growth.
* `Surface.FatGraph.IsNormal`: no unmarked vertex of valence one or two.
-/

noncomputable section

open scoped Manifold

namespace Surface

namespace FatGraph

variable {G : FatGraph}

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S] {o : Manifold.Orientation (𝓡 2) S}

/-- The fat map `g` represents the mapping class `f`. -/
def Represents (g : FatMap G G) (f : HomeoMod o (∅ : Set S)) : Prop :=
  ∃ (θ : G.blowUp.Thickening ≃ₜ S) (φ : homeoGroup o (∅ : Set S))
    (gb : WalkMap G.blowUp G.blowUp) (F : C(G.blowUp.Space, G.blowUp.Space)),
    (QuotientGroup.mk φ : HomeoMod o (∅ : Set S)) = f ∧
    gb.word = g.blowUpWord ∧ gb.base = g.blowUpBase ∧ gb.IsSpaceMap F ∧
    ((((θ : C(_, _)).comp G.blowUp.toThickening).comp F).Homotopic
      (((φ.1 : C(S, S)).comp (θ : C(_, _))).comp G.blowUp.toThickening))

/-- The edge lengths `w` are positive, the same for a dart and its reverse. -/
def IsLength (G : FatGraph) (w : G.Dart → ℝ) : Prop :=
  (∀ d, 0 < w d) ∧ ∀ d, w (G.τ d) = w d

/-- The images of the edges are at most `r` times as long as the edges, for suitable lengths. -/
def FatMap.GrowthLE (g : FatMap G G) (r : ℝ) : Prop :=
  ∃ w, G.IsLength w ∧ ∀ d, g.stretch w d ≤ r * w d

/-- The growth of a fat map of a graph to itself. -/
def FatMap.growth (g : FatMap G G) : ℝ :=
  sInf {r | g.GrowthLE r}

/-- The matrix of the map leads from every dart to every other edge. -/
def FatMap.IsIrreducible (g : FatMap G G) : Prop :=
  ∀ A : Set G.Dart, A.Nonempty → (∀ d ∈ A, G.τ d ∈ A) →
    (∀ d ∈ A, ∀ e ∈ g.word d, e ∈ A) → A = Set.univ

/-- Every unmarked vertex has valence three or more. -/
def IsNormal (G : FatGraph) : Prop :=
  ∀ d ∉ G.marked, G.σ (G.σ d) ≠ d

end FatGraph

end Surface

end
