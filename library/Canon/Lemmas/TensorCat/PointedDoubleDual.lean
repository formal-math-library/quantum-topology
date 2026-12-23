import Canon.Lemmas.TensorCat.PointedPivotal
import Canon.TensorCat.PivotalStructure

/-!
# Isomorphisms from the identity to the double dual functor of a pointed category

In the pointed category `TensorCat.Pointed b` of a bicharacter on an abelian group `G` a morphism
between objects of different degrees is zero, and the double dual of a morphism has the same
scalar. So every function `κ : G → Rˣ` gives a natural isomorphism from the identity functor to
the double dual functor, with the scalar `κ g` at the objects of degree `g`; it is monoidal only
when `κ` is a character.

* `TensorCat.Pointed.doubleDualNatIso κ`: this natural isomorphism.
-/

universe v u

namespace TensorCat

namespace Pointed

open CategoryTheory MonoidalCategory

variable {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}

/-- The natural isomorphism from the identity functor of the pointed category to its double dual
functor whose component at an object of degree `g` has scalar `κ g`, for any function `κ` from
the group of degrees to the units. -/
def doubleDualNatIso (κ : G → Rˣ) : 𝟭 (Pointed b) ≅ doubleDualFunctor (Pointed b) :=
  NatIso.ofComponents
    (fun x => (isoOfUnit (κ x.deg) (by simp) : x ≅ ((xᘁ : Pointed b)ᘁ : Pointed b)))
    (fun {x y} f => by
      change f ≫ (isoOfUnit (κ y.deg) _ : y ≅ ((yᘁ : Pointed b)ᘁ : Pointed b)).hom =
        (isoOfUnit (κ x.deg) _ : x ≅ ((xᘁ : Pointed b)ᘁ : Pointed b)).hom ≫
          rightAdjointMate (rightAdjointMate f)
      refine hom_ext ?_
      by_cases h : x.deg = y.deg
      · simp only [scalar_comp, scalar_isoOfUnit_hom, scalar_rightAdjointMate]
        rw [h, mul_comm]
      · simp [scalar_eq_zero f h])

/-- The scalar of the component of `doubleDualNatIso κ` at an object. -/
@[simp] theorem scalar_doubleDualNatIso_hom_app (κ : G → Rˣ) (x : Pointed b) :
    scalar ((doubleDualNatIso (b := b) κ).hom.app x) = κ x.deg :=
  rfl

/-- The scalar of the inverse of the component of `doubleDualNatIso κ` at an object. -/
@[simp] theorem scalar_doubleDualNatIso_inv_app (κ : G → Rˣ) (x : Pointed b) :
    scalar ((doubleDualNatIso (b := b) κ).inv.app x) = ↑(κ x.deg)⁻¹ :=
  rfl

end Pointed

end TensorCat
