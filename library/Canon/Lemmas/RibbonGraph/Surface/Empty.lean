/-
The empty boundary and the empty ribbon diagram over a surface.
-/
import Canon.Lemmas.RibbonGraph.Surface.Diagram

/-!
# The empty diagram over a surface

Over every open subset of an oriented surface, also the empty one, there is the boundary with
no point and the ribbon diagram with no ribbon and no coupon, from that boundary to itself. Its
figure is empty.

## Main definitions

* `RibbonGraphB.SurfaceBoundary.empty`: the boundary with no point.
* `RibbonGraphB.SurfaceDiagram.empty`: the diagram with no ribbon and no coupon.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

/-- The boundary over the surface `U` with no point. -/
def SurfaceBoundary.empty (U : Opens M) (C : Type u) : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C where
  pts := ∅
  finite := finite_empty
  mem_surface := fun _ h => absurd h (notMem_empty _)
  framing_ne_zero := fun _ h => absurd h (notMem_empty _)
  position_injective := fun _ h => absurd h (notMem_empty _)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The boundary with no point has no point. -/
theorem SurfaceBoundary.empty_pts (U : Opens M) : (SurfaceBoundary.empty U C).pts = ∅ :=
  rfl

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]

/-- The ribbon diagram over the surface `U` with no ribbon and no coupon, from the boundary with
no point to itself. -/
def SurfaceDiagram.empty (U : Opens M) :
    SurfaceDiagram U (SurfaceBoundary.empty U C) (SurfaceBoundary.empty U C) where
  graph := emptyGraph
  colouring := ⟨fun r => r.elim0, fun c => c.elim0⟩
  strand := fun r => r.elim0
  framing := fun r => r.elim0
  plaque := fun c => c.elim0
  boundary_covered := by
    intro top a ha
    cases top <;> exact absurd ha (notMem_empty _)
  plaque_upward := fun c => c.elim0
  strand_contMDiff := fun r => r.elim0
  framing_contMDiff := fun r => r.elim0
  plaque_contMDiff := fun c => c.elim0
  framing_independent := fun r => r.elim0
  plaque_immersion := fun c => c.elim0
  annular_periodic := fun r => r.elim0
  strand_injective := fun r => r.elim0
  plaque_injective := fun c => c.elim0
  strand_plaque := fun r => r.elim0
  legs_attached := fun c => c.elim0
  strand_mem := fun r => r.elim0
  plaque_mem := fun c => c.elim0
  free_end := fun b => b.1.elim0

/-- The figure of the diagram with no ribbon and no coupon is empty. -/
theorem SurfaceDiagram.figure_empty (U : Opens M) :
    (SurfaceDiagram.empty (C := C) U).figure = (∅, ∅) := by
  refine Prod.ext ?_ ?_
  · ext z
    simp only [SurfaceDiagram.figure, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨r, -⟩
    exact r.elim0
  · ext w
    simp only [SurfaceDiagram.figure, mem_range, mem_empty_iff_false, iff_false]
    rintro ⟨c, -⟩
    exact c.elim0

/-- The diagram with no ribbon and no coupon has no point. -/
theorem SurfaceDiagram.support_empty (U : Opens M) :
    (SurfaceDiagram.empty (C := C) U).support = ∅ := by
  ext z
  simp only [SurfaceDiagram.support, mem_union, mem_iUnion, mem_empty_iff_false, iff_false]
  rintro (⟨r, -⟩ | ⟨c, -⟩)
  · exact r.elim0
  · exact c.elim0

end RibbonGraphB

end
