/-
Isotopy classes of ribbon graphs over the open square of the plane.
-/
import Canon.Lemmas.FurtherNotions.RibbonIsotopy.Stages
import Canon.Lemmas.RibbonGraph.Surface.Category
import Canon.Published3.RibbonGraph.IsotopyCategory

/-!
# Isotopy classes of ribbon graphs over the square

The category `Published3.RibbonIsotopyCat` over the open square of the plane is presented by ribbon
graphs.  Its morphisms are the isotopy classes of ribbon graphs over the square: two graphs give one
morphism exactly when a smooth deformation joins them.

## Main results

* `Published3.Links.SquareClasses.mk_eq_mk_iff`
-/

noncomputable section

open CategoryTheory RibbonGraphB
open Published3.RibbonIsotopyCat (mk of)

universe v u

namespace Published3.Links.SquareClasses

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B D : Boundary C}

variable (C) in
/-- Stacking is a composition law on the isotopy classes of ribbon graphs over the open square. -/
theorem laws : (isotopySystem openSquareOpens C).Laws :=
  (squareSystem_laws C).of_equiv (squareEquiv C)

/-- **The morphisms are isotopy classes**: two ribbon graphs over the square give one morphism
exactly when a deformation joins them. -/
theorem mk_eq_mk_iff {F G : Diagram A B} : mk F.toSurface = mk G.toSurface ↔ F.IsDeformableTo G :=
  (StackSystem.homMk_eq_homMk_iff (laws C) F.toSurface G.toSurface).trans
    ((F.isomorphic_toSurface_iff G).trans
      ⟨FurtherNotions.RibbonIsotopy.isDeformableTo_of_isomorphic, fun h => h.isomorphic⟩)

/-- The morphism of a stack is the composite. -/
theorem mk_comp_mk {F : Diagram A B} {G : Diagram B D} {H : Diagram A D} (h : F.IsStack G H) :
    mk F.toSurface ≫ mk G.toSurface = mk H.toSurface :=
  StackSystem.homMk_comp_homMk (S := isotopySystem openSquareOpens C)
    ((F.isStack_toSurface_iff G H).2 h)

/-- Every morphism between boundaries over the square is that of a ribbon graph over the square. -/
theorem exists_mk_eq (f : of A.toSurface ⟶ of B.toSurface) :
    ∃ F : Diagram A B, mk F.toSurface = f := by
  obtain ⟨F, rfl⟩ := StackSystem.exists_eq_homMk (laws C).exists_isStack (laws C).exists_isUnit f
  exact (Diagram.surfaceEquiv.surjective F).imp fun F h => congrArg mk h

end Published3.Links.SquareClasses
