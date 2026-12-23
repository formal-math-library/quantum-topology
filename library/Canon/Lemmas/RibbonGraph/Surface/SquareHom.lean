/-
Morphisms of ribbon diagrams over the open square of the plane as morphisms over the square.
-/
import Canon.Lemmas.RibbonGraph.Surface.Category

/-!
# From the open square of the plane to the square

A linear combination of ribbon diagrams over the open square of the plane is one of diagrams over
the square. There a ribbon may also bend away from its coupon, so different morphisms over the open
square can become equal.

* `RibbonGraphB.squareHom`: the linear map on morphisms, which is `RibbonGraphB.RibbonCat.ofSurface`
  on the morphisms of the category of ribbon diagrams.
* `RibbonGraphB.squareHom_comp`: composites go to stacks.
-/

open CategoryTheory MonoidalCategory

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (k : Type w) [CommRing k] {A B X Y : Boundary C}

/-- A morphism of ribbon diagrams over the open square of the plane, as a morphism over the
square. -/
def squareHom : (SurfaceRibbonCat.of k A.toSurface ⟶ SurfaceRibbonCat.of k B.toSurface) →ₗ[k]
    RibbonCat.Hom k A B :=
  RibbonCat.ofSurface k A B

/-- The morphism of a diagram goes to the morphism of the same diagram over the square. -/
theorem squareHom_toHom (F : Diagram A B) : squareHom k (F.toSurface.toHom k) = F.toHom k :=
  RibbonCat.ofSurface_homMk k F

/-- The composite of two morphisms goes to their stack. -/
theorem squareHom_comp (f : SurfaceRibbonCat.of k A.toSurface ⟶ SurfaceRibbonCat.of k X.toSurface)
    (g : SurfaceRibbonCat.of k X.toSurface ⟶ SurfaceRibbonCat.of k B.toSurface) :
    squareHom k (f ≫ g) = RibbonCat.stackHom k (squareHom k f) (squareHom k g) :=
  RibbonCat.ofSurface_comp k f g

/-- Two morphisms that conjugate a diagram to another over the open square do so over the square. -/
theorem toHom_eq_of_toSurface {S : Diagram A B} {H : Diagram X Y}
    {p : SurfaceRibbonCat.of k A.toSurface ⟶ SurfaceRibbonCat.of k X.toSurface}
    {q : SurfaceRibbonCat.of k Y.toSurface ⟶ SurfaceRibbonCat.of k B.toSurface}
    (h : S.toSurface.toHom k = p ≫ H.toSurface.toHom k ≫ q) : S.toHom k =
      RibbonCat.stackHom k (squareHom k p) (RibbonCat.stackHom k (H.toHom k) (squareHom k q)) := by
  rw [← squareHom_toHom, h, squareHom_comp, squareHom_comp, squareHom_toHom]

end RibbonGraphB

end
