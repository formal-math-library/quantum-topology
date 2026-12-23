/-
Isotopy classes of ribbon diagrams over an open subset of a surface, read over a larger one, after
Cooke, Excision of skein categories and factorisation homology, Remark 1.6.
-/
import Canon.Lemmas.RibbonGraph.Surface.Category

/-!
# Isotopy classes of ribbon diagrams over larger surfaces

The inclusion of an open subset of an oriented surface into a larger one induces a functor between
the categories of isotopy classes of ribbon diagrams, which reads each diagram over the larger
subset.

## Main definitions

* `RibbonGraphB.isotopyInclusion`: the functor.
-/

open CategoryTheory MonoidalCategory Set TopologicalSpace
open FurtherNotions.RibbonGraphB.SurfaceDiagram (IsDeformationStep)
open scoped ContDiff Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U V : Opens M}

/-- The functor that reads an isotopy class of ribbon diagrams over `U` over a larger open subset
`V` of the same surface. -/
def isotopyInclusion (h : U ≤ V) (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] : (isotopySystem U C).Presented ⥤ (isotopySystem V C).Presented :=
  StackSystem.lift (S := isotopySystem U C)
    (fun A => (isotopySystem V C).obj (A.inclusion h))
    (fun D => (isotopySystem V C).homMk (D.inclusion h))
    (fun r => StackSystem.homMk_eq_of_iso (S := isotopySystem V C)
      (r.imp (·.inclusion h) (SurfaceDiagram.isDeformationStep_inclusion h)))
    (fun r => StackSystem.homMk_comp_homMk (S := isotopySystem V C) (r.inclusion h))
    (fun r => StackSystem.homMk_eq_id (S := isotopySystem V C) (r.inclusion h))

end RibbonGraphB

end
