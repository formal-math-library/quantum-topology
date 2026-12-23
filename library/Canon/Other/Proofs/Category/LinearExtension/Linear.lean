import Canon.Other.Proofs.Category.LinearExtension
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Linearity of the linear extension

Formal combinations form an `R`-linear category, spanned by the morphisms of `C`.
-/

open CategoryTheory

namespace Canon

universe v u r

namespace LinearExtension

noncomputable section

variable (R : Type r) [CommRing R] {C : Type u} [Category.{v} C]

instance : Preadditive (LinearExtension R C) where
  homGroup _ _ := Finsupp.instAddCommGroup
  add_comp X Y Z f f' g := Preadditive.add_comp (C := Free R C) X.obj Y.obj Z.obj f f' g
  comp_add X Y Z f g g' := Preadditive.comp_add (C := Free R C) X.obj Y.obj Z.obj f g g'

instance : Linear R (LinearExtension R C) where
  homModule _ _ := Finsupp.module _ R
  smul_comp X Y Z r f g := Linear.smul_comp (C := Free R C) X.obj Y.obj Z.obj r f g
  comp_smul X Y Z f r g := Linear.comp_smul (C := Free R C) X.obj Y.obj Z.obj f r g

variable {R}

/-- A morphism of `C` as a morphism of the linear extension. -/
def ofHom {X Y : LinearExtension R C} (f : X.obj ⟶ Y.obj) : X ⟶ Y :=
  Finsupp.single f 1

lemma ofHom_id (X : LinearExtension R C) : ofHom (𝟙 X.obj) = 𝟙 X := rfl

lemma ofHom_comp {X Y Z : LinearExtension R C} (f : X.obj ⟶ Y.obj) (g : Y.obj ⟶ Z.obj) :
    (ofHom (f ≫ g) : X ⟶ Z) = ofHom f ≫ ofHom g :=
  (Free.embedding R C).map_comp f g

/-- An isomorphism of `C` as one of the linear extension. -/
@[simps]
def isoOfIso {X Y : LinearExtension R C} (e : X.obj ≅ Y.obj) : X ≅ Y where
  hom := ofHom e.hom
  inv := ofHom e.inv
  hom_inv_id := by rw [← ofHom_comp, e.hom_inv_id, ofHom_id]
  inv_hom_id := by rw [← ofHom_comp, e.inv_hom_id, ofHom_id]

/-- Induction on formal combinations of morphisms. -/
lemma hom_induction {X Y : LinearExtension R C} {P : (X ⟶ Y) → Prop} (f : X ⟶ Y)
    (zero : P 0) (add : ∀ f g, P f → P g → P (f + g))
    (smul : ∀ (r : R) (f : X.obj ⟶ Y.obj), P (r • ofHom f)) : P f :=
  Finsupp.induction_linear (motive := P) f zero add fun f r =>
    (show r • ofHom f = (Finsupp.single f r : X ⟶ Y) from
      (Finsupp.smul_single' r f 1).trans (by rw [mul_one])) ▸ smul r f

end

end LinearExtension

end Canon
