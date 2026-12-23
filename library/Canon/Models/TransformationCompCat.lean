import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
import Mathlib.CategoryTheory.Category.Cat

universe w₁ w₂ v u

namespace TransformationCompCat

open CategoryTheory Bicategory

variable {B : Type w₁} [Bicategory.{w₂} B] {V W : StrictPseudofunctor B Cat.{v, u}}
  (app : ∀ a, V.obj a ⟶ W.obj a)
  (N : ∀ {a b : B} (f : a ⟶ b), V.map f ≫ app b ≅ app a ≫ W.map f)

/-- The left side of the law `naturality_comp`, read at `X`. -/
theorem lhs_app {a b d : B} (f : a ⟶ b) (g : b ⟶ d) (X : V.obj a) :
    ((N (f ≫ g)).hom ≫ app a ◁ (W.mapComp f g).hom).toNatTrans.app X =
      (N (f ≫ g)).hom.toNatTrans.app X ≫
        (W.mapComp f g).hom.toNatTrans.app ((app a).toFunctor.obj X) := rfl

/-- The right side of the law `naturality_comp`, read at `X`. -/
theorem rhs_app {a b d : B} (f : a ⟶ b) (g : b ⟶ d) (X : V.obj a) :
    ((V.mapComp f g).hom ▷ app d ≫ (α_ _ _ _).hom ≫ V.map f ◁ (N g).hom ≫
        (α_ _ _ _).inv ≫ (N f).hom ▷ W.map g ≫ (α_ _ _ _).hom).toNatTrans.app X =
      (app d).toFunctor.map ((V.mapComp f g).hom.toNatTrans.app X) ≫
        (N g).hom.toNatTrans.app ((V.map f).toFunctor.obj X) ≫
          (W.map g).toFunctor.map ((N f).hom.toNatTrans.app X) := by
  simp

/-- The law `naturality_comp` at `f`, `g` from its component at one object `X`, when 2-cells
between the two composites are determined by their component at `X`. -/
theorem comp_law_of_app {a b d : B} (f : a ⟶ b) (g : b ⟶ d) (X : V.obj a)
    (ext : ∀ α β : V.map (f ≫ g) ≫ app d ⟶ app a ≫ (W.map f ≫ W.map g),
      α.toNatTrans.app X = β.toNatTrans.app X → α = β)
    (h : (N (f ≫ g)).hom.toNatTrans.app X ≫
        (W.mapComp f g).hom.toNatTrans.app ((app a).toFunctor.obj X) =
      (app d).toFunctor.map ((V.mapComp f g).hom.toNatTrans.app X) ≫
        (N g).hom.toNatTrans.app ((V.map f).toFunctor.obj X) ≫
          (W.map g).toFunctor.map ((N f).hom.toNatTrans.app X)) :
    (N (f ≫ g)).hom ≫ app a ◁ (W.mapComp f g).hom =
      (V.mapComp f g).hom ▷ app d ≫ (α_ _ _ _).hom ≫ V.map f ◁ (N g).hom ≫
        (α_ _ _ _).inv ≫ (N f).hom ▷ W.map g ≫ (α_ _ _ _).hom :=
  ext _ _ (by rw [lhs_app, rhs_app]; exact h)

/-- The component of `mapComp` of a strict pseudofunctor into `Cat` is an `eqToHom`. -/
theorem mapComp_hom_app {a b d : B} (f : a ⟶ b) (g : b ⟶ d) (Y : W.obj a)
    (h : (W.map (f ≫ g)).toFunctor.obj Y = (W.map g).toFunctor.obj ((W.map f).toFunctor.obj Y)) :
    (W.mapComp f g).hom.toNatTrans.app Y = eqToHom h := by
  rw [W.mapComp_eq_eqToIso, eqToIso.hom, Cat.eqToHom_app]

end TransformationCompCat
