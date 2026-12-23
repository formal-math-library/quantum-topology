/-
A closed surface on which a surface diagram has bigons and squares away from marked regions.
-/
import Canon.Lemmas.Sutured.Decomposition.DoubledRegion
import Canon.Lemmas.Sutured.Decomposition.Layout
import Canon.Sutured.Diagram
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Nice pictures of surface diagrams

The discs of a nice surface diagram are counted on a closed surface that contains the surface of
the diagram.  There the edges of the region are completed to circles, the edges `A` joining the
upper family and the edges `B` the lower one, and every region of the completed pair is a bigon or
a square unless it is marked; marked are the regions that leave the surface of the diagram and
some of those in its outer regions.

## Main definition

* `Sutured.BalancedDiagram.NicePicture`: the closed surface with the two pairs.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Sutured.BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- A nice picture of the surface diagram given by `D` and `C`: a closed surface containing that
of `D`, with the circles of `D` as a coarse pair and a finer nice pair that bounds the closure of
the region. -/
structure NicePicture (D : BalancedDiagram γ) (C : SurfaceCut D.Surface) where
  /-- The closed surface. -/
  Closed : Type
  [topology : TopologicalSpace Closed]
  [chartedSpace : ChartedSpace ℂ Closed]
  [riemannSurface : RiemannSurface Closed]
  [compactSpace : CompactSpace Closed]
  [preconnectedSpace : PreconnectedSpace Closed]
  /-- The inclusion of the surface of the diagram. -/
  inclusion : D.Surface → Closed
  /-- It is injective. -/
  injective : Function.Injective inclusion
  /-- It is a local biholomorphism. -/
  isLocalDiffeomorph : IsLocalDiffeomorph 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω inclusion
  /-- The number of circles of each kind of the fine pair. -/
  num : ℕ
  /-- The pair of the circles of the diagram. -/
  coarse : FloerAnalysis.Cells.CurvePair Closed D.size
  /-- Its first family is the lower one. -/
  coarse_false : ∀ i t, coarse.curve false i t = inclusion (D.lower i t)
  /-- Its second family is the upper one. -/
  coarse_true : ∀ i t, coarse.curve true i t = inclusion (D.upper i t)
  /-- The pair with the edges completed to circles. -/
  fine : FloerAnalysis.Cells.CurvePair Closed num
  /-- Its circles are smooth. -/
  contMDiff_fine : ∀ c i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => fine.curve c i (Circle.exp θ)
  /-- The marked points. -/
  marked : Set Closed
  /-- They lie off the circles. -/
  marked_subset_off : marked ⊆ fine.off
  /-- The fine pair refines the coarse one. -/
  refinement : coarse.Refinement fine marked
  /-- The region of the diagram is bounded by the added circles. -/
  isBounded : refinement.IsBounded (closure (inclusion '' C.region))
  /-- The edges `A` lie on the second family. -/
  edgeA_subset : inclusion '' C.edgeA ⊆ fine.union true
  /-- The edges `B` lie on the first family. -/
  edgeB_subset : inclusion '' C.edgeB ⊆ fine.union false
  /-- Unmarked regions are bigons and squares. -/
  isNice : fine.IsNice marked
  /-- A marked point is beside every part of a family. -/
  exists_marked : ∀ c, ∀ q ∉ fine.union c, ∃ w ∈ marked,
    w ∈ connectedComponentIn (fine.union c)ᶜ q
  /-- A region with closure not inside the surface of the diagram is marked. -/
  marked_of_leaves : ∀ q ∈ fine.off, ¬closure (fine.regionOf q) ⊆ range inclusion →
    (fine.regionOf q ∩ marked).Nonempty
  /-- A marked point of the surface of the diagram is in an outer region. -/
  mem_outerRegions : ∀ p, inclusion p ∈ marked → p ∈ D.outerRegions

namespace NicePicture

variable {D : BalancedDiagram γ} {C : SurfaceCut D.Surface} (N : NicePicture D C)

instance : TopologicalSpace N.Closed := N.topology

instance : ChartedSpace ℂ N.Closed := N.chartedSpace

instance : RiemannSurface N.Closed := N.riemannSurface

instance : CompactSpace N.Closed := N.compactSpace

instance : PreconnectedSpace N.Closed := N.preconnectedSpace

end NicePicture

end Sutured.BalancedDiagram
