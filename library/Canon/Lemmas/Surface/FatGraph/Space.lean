/-
The graph and the thickened graph of a fat graph, as spaces.
-/
import Canon.Lemmas.Surface.FatGraph.Defs
import Mathlib.Data.List.GetD
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Real
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.UnitInterval

/-!
# The spaces of a fat graph

The graph of a fat graph is glued from one interval for each dart, and its thickening, the open
surface of which it is a spine, from one half-infinite strip on the left of each dart.

* `Surface.FatGraph.Space`, `Surface.FatGraph.Thickening`: the two spaces.
* `Surface.FatGraph.toThickening`: the inclusion of the graph.
* `Surface.FatGraph.WalkMap.spaceFun`: the map of spaces given by a map of graphs.
-/

noncomputable section

open unitInterval

namespace Surface

namespace FatGraph

variable {G H : FatGraph}

instance (G : FatGraph) : TopologicalSpace G.Dart := ⊥

instance (G : FatGraph) : DiscreteTopology G.Dart := ⟨rfl⟩

/-- The identifications of the intervals of the darts. -/
inductive Glue (G : FatGraph) : G.Dart × I → G.Dart × I → Prop
  | rev (d : G.Dart) (t : I) : Glue G (d, t) (G.τ d, σ t)
  | vertex (d : G.Dart) : Glue G (d, 0) (G.σ d, 0)

/-- The graph: one interval for each dart, from its tail to its head. -/
def Space (G : FatGraph) : Type :=
  Quot G.Glue

instance (G : FatGraph) : TopologicalSpace G.Space :=
  inferInstanceAs (TopologicalSpace (Quot G.Glue))

/-- The point of a dart at a parameter. -/
def Space.mk (d : G.Dart) (t : I) : G.Space :=
  Quot.mk _ (d, t)

/-- The identifications of the strips of the darts: the bottom of the strip of a dart is the
bottom of the strip of its reverse, and its end is the start of the strip of the next dart along
the boundary. -/
inductive StripGlue (G : FatGraph) : G.Dart × I × NNReal → G.Dart × I × NNReal → Prop
  | bottom (d : G.Dart) (t : I) : StripGlue G (d, t, 0) (G.τ d, σ t, 0)
  | side (d : G.Dart) (y : NNReal) : StripGlue G (d, 1, y) (G.next d, 0, y)

/-- The thickened graph: one strip on the left of each dart, glued into an open surface. -/
def Thickening (G : FatGraph) : Type :=
  Quot G.StripGlue

instance (G : FatGraph) : TopologicalSpace G.Thickening :=
  inferInstanceAs (TopologicalSpace (Quot G.StripGlue))

/-- The point of a strip. -/
def Thickening.mk (d : G.Dart) (t : I) (y : NNReal) : G.Thickening :=
  Quot.mk _ (d, t, y)

/-- The inclusion of the graph into its thickening. -/
def toThickening (G : FatGraph) : C(G.Space, G.Thickening) where
  toFun := Quot.lift (fun p => Thickening.mk p.1 p.2 0) <| by
    rintro _ _ (⟨d, t⟩ | ⟨d⟩)
    · exact Quot.sound (StripGlue.bottom d t)
    · refine (Quot.sound (StripGlue.bottom d 0)).trans ?_
      rw [unitInterval.symm_zero]
      refine (Quot.sound (StripGlue.side (G.τ d) 0)).trans ?_
      rw [next, G.τ_τ]
      rfl
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp (by fun_prop))

/-- The point at the parameter `s ∈ [0, l.length]` of an edge path; the empty path stays at the
vertex of `u`. -/
def pathPoint (G : FatGraph) (u : G.Dart) (l : List G.Dart) (s : ℝ) : G.Space :=
  if l = [] then Space.mk u 0
  else
    let i : ℕ := min ⌊s⌋₊ (l.length - 1)
    Space.mk (l.getD i u) (Set.projIcc 0 1 zero_le_one (s - i))

/-- The map of spaces of a map of graphs: every dart runs at constant speed through its image. -/
def WalkMap.spaceFun (g : WalkMap G H) (p : G.Dart × I) : H.Space :=
  H.pathPoint (g.base p.1) (g.word p.1) ((g.word p.1).length * (p.2 : ℝ))

/-- A map `f` of the graphs' spaces is the map of a map of graphs. -/
def WalkMap.IsSpaceMap (g : WalkMap G H) (f : C(G.Space, H.Space)) : Prop :=
  ∀ d t, f (Space.mk d t) = g.spaceFun (d, t)

end FatGraph

end Surface

end
