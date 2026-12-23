/-
The points of a stack of two ribbon diagrams over a surface.
-/
import Canon.Lemmas.RibbonGraph.Surface.Category

/-!
# The points of a stack

The stack of two composable ribbon diagrams over a surface is given by its figure. Here its set
of points is computed: the points of the lower diagram retracted to the heights from `0` to
`1 / 2` and the points of the upper diagram retracted to the heights from `1 / 2` to `1`. Over
the open square of the plane every two composable diagrams have a stack.

## Main results

* `RibbonGraphB.SurfaceDiagram.fst_mem_of_mem_support`,
  `RibbonGraphB.SurfaceDiagram.isCompact_support`: the points lie over the surface and form a
  compact set.
* `RibbonGraphB.SurfaceDiagram.support_eq_figure`: the points of a diagram are the points of
  its figure.
* `RibbonGraphB.SurfaceDiagram.IsStack.support_eq`: the points of a stack.
* `RibbonGraphB.SurfaceDiagram.exists_support_eq_of_square`: over the open square two
  composable diagrams have a stack, with these points.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of the image of a figure under a map of `M × ℝ` are the images of its points. -/
theorem SurfaceFigure.points_mapSpace (G : M × ℝ → M × ℝ) (T : SurfaceFigure M C) :
    Prod.fst '' (T.mapSpace G).1 ∪ ⋃ w ∈ (T.mapSpace G).2, range w.1 =
      G '' (Prod.fst '' T.1 ∪ ⋃ w ∈ T.2, range w.1) := by
  simp only [SurfaceFigure.mapSpace, image_union, image_image, image_iUnion, biUnion_image,
    range_comp]

namespace SurfaceDiagram

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {U : Opens M}
  {A B D : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- The points of a diagram over a surface are the points of the ribbons of its figure and the
points of the squares of its figure. -/
theorem support_eq_figure (S : SurfaceDiagram U A B) :
    S.support = Prod.fst '' S.figure.1 ∪ ⋃ w ∈ S.figure.2, range w.1 := by
  have h1 : Prod.fst '' S.figure.1 = ⋃ r, S.strand r '' Icc 0 1 := by
    ext p
    simp only [figure, mem_image, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨_, ⟨r, s, hs, a, -, b, -, c, rfl⟩, rfl⟩
      exact ⟨r, s, hs, rfl⟩
    · rintro ⟨r, s, hs, rfl⟩
      exact ⟨_, ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩
  have h2 : ⋃ w ∈ S.figure.2, range w.1 = ⋃ c, S.plaque c '' unitSquare := by
    simp only [figure, biUnion_range, range_domRestrict]
  rw [h1, h2]
  rfl

/-- The points of a diagram over the surface `U` lie over `U`. -/
theorem fst_mem_of_mem_support {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (S : SurfaceDiagram U A B)
    {p : M × ℝ} (hp : p ∈ S.support) : p.1 ∈ U := by
  rcases hp with hp | hp
  · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hp
    exact S.strand_fst_mem r hs
  · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
    exact (S.plaque_mem c q hq).1

/-- The set of the points of a diagram over a surface is compact. -/
theorem isCompact_support {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (S : SurfaceDiagram U A B) :
    IsCompact S.support := by
  refine IsCompact.union (isCompact_iUnion fun r => ?_) (isCompact_iUnion fun c => ?_)
  · have h : Continuous (S.strand r) :=
      (S.strand_contMDiff r).1.continuous.prodMk (S.strand_contMDiff r).2.continuous
    exact isCompact_Icc.image h
  · have h : Continuous (S.plaque c) :=
      (S.plaque_contMDiff c).1.continuous.prodMk (S.plaque_contMDiff c).2.continuous
    exact (isCompact_Icc.prod isCompact_Icc).image h

/-- The points of a stack of two diagrams over a surface: the points of the lower diagram
retracted to the heights from `0` to `1 / 2`, and the points of the upper diagram retracted to
the heights from `1 / 2` to `1`. -/
theorem IsStack.support_eq {F : SurfaceDiagram U A B} {G : SurfaceDiagram U B D}
    {H : SurfaceDiagram U A D} (h : F.IsStack G H) :
    H.support = (fun p : M × ℝ => (p.1, p.2 / 2)) '' F.support ∪
      (fun p : M × ℝ => (p.1, (1 + p.2) / 2)) '' G.support := by
  have e0 : (fun p : M × ℝ => (p.1, p.2 / 2)) = surfaceSqueeze false := by
    funext p
    simp [surfaceSqueeze, level]
  have e1 : (fun p : M × ℝ => (p.1, (1 + p.2) / 2)) = surfaceSqueeze true := by
    funext p
    simp [surfaceSqueeze, level]
  rw [e0, e1, H.support_eq_figure, F.support_eq_figure, G.support_eq_figure,
    ← SurfaceFigure.points_mapSpace, ← SurfaceFigure.points_mapSpace, h.1, h.2, image_union,
    biUnion_union]
  ac_rfl

/-- Over the open square of the plane every two composable diagrams have a stack: a diagram
from the bottom of the first to the top of the second whose points are the points of the first
retracted to the heights from `0` to `1 / 2` and the points of the second retracted to the
heights from `1 / 2` to `1`. -/
theorem exists_support_eq_of_square {X Y Z : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) openSquareOpens C}
    (F : SurfaceDiagram openSquareOpens X Y) (G : SurfaceDiagram openSquareOpens Y Z) :
    ∃ H : SurfaceDiagram openSquareOpens X Z,
      H.support = (fun p : (ℝ × ℝ) × ℝ => (p.1, p.2 / 2)) '' F.support ∪
        (fun p : (ℝ × ℝ) × ℝ => (p.1, (1 + p.2) / 2)) '' G.support := by
  obtain ⟨A₀, rfl⟩ : ∃ A₀ : Boundary C, A₀.toSurface = X :=
    ⟨_, Boundary.surfaceEquiv.right_inv X⟩
  obtain ⟨B₀, rfl⟩ : ∃ B₀ : Boundary C, B₀.toSurface = Y :=
    ⟨_, Boundary.surfaceEquiv.right_inv Y⟩
  obtain ⟨D₀, rfl⟩ : ∃ D₀ : Boundary C, D₀.toSurface = Z :=
    ⟨_, Boundary.surfaceEquiv.right_inv Z⟩
  obtain ⟨F₀, rfl⟩ : ∃ F₀ : Diagram A₀ B₀, F₀.toSurface = F :=
    ⟨_, Diagram.surfaceEquiv.right_inv F⟩
  obtain ⟨G₀, rfl⟩ : ∃ G₀ : Diagram B₀ D₀, G₀.toSurface = G :=
    ⟨_, Diagram.surfaceEquiv.right_inv G⟩
  obtain ⟨H₀, hH⟩ := F₀.exists_isStack G₀
  exact ⟨H₀.toSurface, ((Diagram.isStack_toSurface_iff F₀ G₀ H₀).2 hH).support_eq⟩

end SurfaceDiagram

end RibbonGraphB
