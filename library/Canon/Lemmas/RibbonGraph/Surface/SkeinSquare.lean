/-
The category of ribbon diagrams over the square maps onto the skein category of the open square of
the plane.
-/
import Canon.Lemmas.FurtherNotions.SurfaceDeformation.Invariance
import Canon.Lemmas.RibbonGraph.Surface.PlaneStacks
import Canon.Lemmas.RibbonGraph.Surface.SquareHom
import Canon.Lemmas.RibbonGraph.Surface.Verticals

/-!
# The skein category of the open square of the plane

A deformation of ribbon diagrams does not change the morphism of the skein category, so this
category is a quotient of the category of ribbon diagrams over the square.

* `RibbonGraphB.SkeinCat.ofSquare`: the functor from the category of ribbon diagrams over the
  square. It is bijective on objects and surjective on the morphisms between every two objects.
-/

open CategoryTheory MonoidalCategory TopologicalSpace
open scoped Manifold

universe w v u

noncomputable section

namespace RibbonGraphB.SkeinCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)

variable {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) openSquareOpens C}
  {T T' : SurfaceDiagram openSquareOpens X Y}

include hθ in
/-- Isotopies and deformations do not change the morphism of the skein category. -/
theorem homMk_eq_of_iso (h : (isotopySystem openSquareOpens C).Iso T T') :
    homMk k θ T = homMk k θ T' :=
  h.elim (homMk_eq_of_isomorphic k θ)
    (FurtherNotions.SurfaceDeformation.homMk_eq_of_isDeformationStep k hθ)

/-- The functor that sends the class of a ribbon diagram over the open square of the plane, up to
isotopies and deformations, to its morphism in the skein category. -/
def ofClass : (isotopySystem openSquareOpens C).Presented ⥤ SkeinCat k θ openSquareOpens :=
  StackSystem.lift (obj k θ) (homMk k θ) (homMk_eq_of_iso k hθ) (homMk_comp_homMk k θ)
    (homMk_eq_id k θ)

theorem ofClass_map_homMk (T : SurfaceDiagram openSquareOpens X Y) :
    (ofClass k hθ).map ((isotopySystem openSquareOpens C).homMk T) = homMk k θ T :=
  StackSystem.lift_map_homMk _ _ (homMk_eq_of_iso k hθ) (homMk_comp_homMk k θ) (homMk_eq_id k θ) T

/-- The functor from the category of ribbon diagrams over the square to the skein category of the
open square of the plane: a boundary over the square goes to the boundary over the open square that
it is, and the morphism of a diagram over the square to the morphism of the diagram over the open
square that it is. -/
def ofSquare : RibbonCat k C ⥤ SkeinCat k θ (openSquareOpens : Opens (ℝ × ℝ)) :=
  RibbonCat.surfaceFunctor k C ⋙ freeLift k (ofClass k hθ)

/-- The functor from the category of ribbon diagrams over the square sends the morphism of a
diagram to the morphism of the diagram over the open square of the plane that it is. -/
theorem ofSquare_map_toHom {A B : Boundary C} (F : Diagram A B) :
    (ofSquare k hθ).map (X := A) (Y := B) (F.toHom k) = homMk k θ F.toSurface :=
  (congrArg (freeLift k (ofClass k hθ)).map (RibbonCat.surfaceFunctor_map_toHom k F)).trans
    ((freeLift_map_embedding k (ofClass k hθ) _).trans (ofClass_map_homMk k hθ F.toSurface))

/-- The functor from the category of ribbon diagrams over the square to the skein category of
the open square of the plane is surjective on the morphisms between every two objects. -/
theorem ofSquare_map_surjective (A B : Boundary C) :
    Function.Surjective ((ofSquare k hθ).map (X := A) (Y := B)) := by
  intro g
  obtain ⟨x, rfl⟩ := proj_map_surjective k θ (SurfaceRibbonCat.of k A.toSurface)
    (SurfaceRibbonCat.of k B.toSurface) g
  have : (ofSquare k hθ).Additive := inferInstanceAs (_ ⋙ freeLift k (ofClass k hθ)).Additive
  have : (ofSquare k hθ).Linear k := inferInstanceAs ((_ ⋙ freeLift k (ofClass k hθ)).Linear k)
  let φ : RibbonCat.Hom k A B →ₗ[k] (obj k θ A.toSurface ⟶ obj k θ B.toSurface) :=
    (ofSquare k hθ).mapLinearMap k (X := A) (Y := B)
  refine ⟨squareHom k x, LinearMap.eqOn_span' (f := φ ∘ₗ squareHom k)
    (g := (proj k θ openSquareOpens).mapLinearMap k) ?_ (SurfaceRibbonCat.mem_span_range_toHom k
      (fun F G => SurfaceDiagram.exists_isStack_of_plane F G) x)⟩
  rintro _ ⟨T, rfl⟩
  obtain ⟨T, rfl⟩ := Diagram.surfaceEquiv.surjective T
  exact (congrArg φ (squareHom_toHom k T)).trans (ofSquare_map_toHom k hθ T)

/-- The functor from the category of ribbon diagrams over the square to the skein category of
the open square of the plane is bijective on objects. -/
theorem ofSquare_obj_bijective : Function.Bijective (ofSquare k hθ (C := C)).obj :=
  (obj_bijective k θ).comp Boundary.surfaceEquiv.bijective

end RibbonGraphB.SkeinCat

end
