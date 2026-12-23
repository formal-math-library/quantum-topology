import Canon.Other.Proofs.Floer.Heegaard.Diagram
import Canon.Other.Proofs.Manifold.BoundaryOrientation
import Canon.Other.Proofs.Manifold.Oriented
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Heegaard diagrams of oriented 3-manifolds

A Heegaard diagram carries an orientation of its surface. It is a diagram of an oriented
3-manifold when the surface is embedded smoothly and a positive frame of it, with a normal vector
pointing from the alpha side to the beta side appended, is a positive frame of the manifold: the
surface is oriented as the boundary of the alpha side.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Floer.Heegaard

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

namespace PointedHeegaardDiagram

/-- `ι` embeds the surface of `Hd` smoothly as the splitting surface of the Heegaard splitting
`U ∪ V` of `M`, the alpha circles bound discs in `U` and the beta circles in `V`, and at every
point a vector `ν` pointing from `U` into `V`, appended to a positive frame of the surface, gives a
positive frame of `M`. In dimension three this is the same as putting `ν` first. -/
def IsOrientedEmbedding (Hd : PointedHeegaardDiagram) (M : ClosedOrientedManifold 3)
    (ι : Hd.surface → M.carrier) (U V : Set M.carrier) : Prop :=
  Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ ι ∧
    IsHeegaardSplitting Hd.genus U V ∧ range ι = U ∩ V ∧
    BoundsDiscSystem U (U ∩ V) (fun i => ι '' Hd.curves.alpha i) ∧
    BoundsDiscSystem V (U ∩ V) (fun i => ι '' Hd.curves.beta i) ∧
    ∀ y, ∃ ν : EuclideanSpace ℝ (Fin 3),
      (∀ᶠ t : ℝ in 𝓝[>] 0,
        (extChartAt (𝓡 3) (ι y)).symm (extChartAt (𝓡 3) (ι y) (ι y) + t • ν) ∈ V \ U) ∧
      (∀ᶠ t : ℝ in 𝓝[<] 0,
        (extChartAt (𝓡 3) (ι y)).symm (extChartAt (𝓡 3) (ι y) (ι y) + t • ν) ∈ U \ V) ∧
      PreservesOrientation (normalFirstMap (𝓡 3) (𝓡 2) ι y ν).toLinearMap
        (prodOrientation realOrientation (Hd.orientation.orient y)) (M.orientation.orient (ι y))

/-- `Hd` is a diagram of the oriented 3-manifold `M`: its surface is smoothly embedded as the
splitting surface of a Heegaard splitting in which the alpha circles bound discs on one side and
the beta circles on the other, and a positive frame of the surface followed by a normal vector
pointing from the alpha side to the beta side is a positive frame of `M`.


-/
def IsOrientedDiagramFor (Hd : PointedHeegaardDiagram) (M : ClosedOrientedManifold 3) : Prop :=
  ∃ (ι : Hd.surface → M.carrier) (U V : Set M.carrier), Hd.IsOrientedEmbedding M ι U V

end PointedHeegaardDiagram

end Canon.Floer.Heegaard
