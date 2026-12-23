import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Natural

/-!
# Cells between readings of bracketed products

The associator and the two unitors, read in front of an object through 1-morphisms on each factor,
differ from the readings of their targets by the pentagonator, the unit 2-cells and the naturality
squares; a square on an equivalence gives one on its inverse.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData

universe w v u

namespace SymmetricMonoidalBicategoryData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryData B]

/-- The left-bracketed and the right-bracketed reading of three factors in front of an object,
each factor read by a 1-morphism, differ by the pentagonator and the associator squares. -/
def rebracketIso {x y z L M M' N : B} (Kz : tensorObj z L ⟶ M) (Ky : tensorObj y M ⟶ M')
    (Kx : tensorObj x M' ⟶ N) :
    (tensorHom (associator x y z).hom (𝟙 L)) ≫ (associator x (tensorObj y z) L).hom ≫
        (tensorHom (𝟙 x) ((associator y z L).hom ≫ (tensorHom (𝟙 y) Kz) ≫ Ky)) ≫ Kx ≅
      (associator (tensorObj x y) z L).hom ≫ (tensorHom (𝟙 (tensorObj x y)) Kz) ≫
        (associator x y M).hom ≫ (tensorHom (𝟙 x) Ky) ≫ Kx :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso
      (comp₃TensorLeft x (associator y z L).hom (tensorHom (𝟙 y) Kz) Ky).symm Kx)) ≪⊗≫
    whiskerRightIso (pentagonator x y z L)
      ((tensorHom (𝟙 x) (tensorHom (𝟙 y) Kz)) ≫ (tensorHom (𝟙 x) Ky) ≫ Kx) ≪⊗≫
    whiskerLeftIso (associator (tensorObj x y) z L).hom
      (whiskerRightIso (associatorNatThird x y Kz).symm ((tensorHom (𝟙 x) Ky) ≫ Kx)) ≪⊗≫
    Iso.refl _

/-- The reading of a left unit in front of a factor differs from that of the factor by the left
unit 2-cell and the left unitor square. -/
def leftUnitIso {x L M : B} (Kx : tensorObj x L ⟶ M) :
    (tensorHom (leftUnitor x).hom (𝟙 L)) ≫ Kx ≅
      (associator unit x L).hom ≫ (tensorHom (𝟙 unit) Kx) ≫ (leftUnitor M).hom :=
  whiskerRightIso (leftUnit x L) Kx ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (leftUnitorNat Kx).symm

/-- The reading of a right unit behind a factor differs from that of the factor by the middle unit
2-cell. -/
def rightUnitIso {x L M : B} (Kx : tensorObj x L ⟶ M) :
    (tensorHom (rightUnitor x).hom (𝟙 L)) ≫ (associator x unit L).hom ≫
        (tensorHom (𝟙 x) (leftUnitor L).hom) ≫ Kx ≅ Kx :=
  whiskerLeftIso _ (α_ _ _ Kx).symm ≪≫ (α_ _ _ Kx).symm ≪≫
    whiskerRightIso (middleUnit x L) Kx ≪≫ λ_ Kx

/-- The square on an inverse: if `f ⊗ L` carries the reading `u` to `v`, its inverse carries `v`
back to `u`. -/
def inverseSquare {x y L M : B} {f : x ⟶ y} {g : y ⟶ x} (i : WeakInverse f g)
    {u : tensorObj x L ⟶ M} {v : tensorObj y L ⟶ M}
    (s : BicatSquare u v (tensorHom f (𝟙 L)) (𝟙 M)) :
    BicatSquare v u (tensorHom g (𝟙 L)) (𝟙 M) :=
  whiskerLeftIso _ ((ρ_ u).symm ≪≫ s.symm) ≪≫ (α_ _ _ v).symm ≪≫
    whiskerRightIso (i.tensorRight L).counit v ≪≫ λ_ v ≪≫ (ρ_ v).symm

end SymmetricMonoidalBicategoryData

end Canon
