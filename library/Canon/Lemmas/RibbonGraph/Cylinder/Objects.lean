/-
The objects of the category of ribbon diagrams over a surface are the boundaries over it.
-/
import Canon.RibbonGraph.Skein

/-!
# Objects of the category of ribbon diagrams over a surface

Every object of the category of ribbon diagrams over a surface is the object of exactly one
boundary: `RibbonGraphB.SurfaceRibbonCat.of` is a bijection from the boundaries onto the
objects.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] (k : Type w) [CommRing k] {U : Opens M}

/-- Two boundaries that give the same object of the category of ribbon diagrams are equal. -/
theorem SurfaceRibbonCat.of_injective :
    Function.Injective (SurfaceRibbonCat.of k (U := U) (C := C)) := fun _ _ h =>
  congrArg (fun X : SurfaceRibbonCat k U C => (show Quotient (ribbonRel U C) from X).as) h

/-- Every object of the category of ribbon diagrams over a surface is the object of a
boundary. -/
theorem SurfaceRibbonCat.exists_of_eq (X : SurfaceRibbonCat k U C) :
    ∃ A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C, SurfaceRibbonCat.of k A = X :=
  ⟨(show Quotient (ribbonRel U C) from X).as, rfl⟩

end RibbonGraphB

end
