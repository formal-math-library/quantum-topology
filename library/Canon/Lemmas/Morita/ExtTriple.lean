/-
Extensionality for 2-cells out of a product of two triple products of bimodules.
-/
import Canon.Lemmas.Morita.Ext

/-!
# Extensionality for 2-cells out of `(X ⊗ (Y ⊗ Z)) ⊗ ((U ⊗ V) ⊗ W)`

Two 2-cells of the Morita bicategory out of such a product, or out of the product in the other
order, that agree on the pure tensors are equal.
-/

universe u

open CategoryTheory Bicategory

namespace Morita

namespace Alg2

open Bimodule

variable {k : Type u} [CommRing k] {A B C D E F G : Alg2.{u} k}

/-- Two 2-cells out of `(X ⊗ (Y ⊗ Z)) ⊗ ((U ⊗ V) ⊗ W)` that agree on the pure tensors are
equal. -/
theorem hom₂_ext₃₃ {X : A ⟶ B} {Y : B ⟶ C} {Z : C ⟶ D} {U : D ⟶ E} {V : E ⟶ F} {W : F ⟶ G}
    {R : A ⟶ G} {f g : (X ≫ Y ≫ Z) ≫ (U ≫ V) ≫ W ⟶ R}
    (h : ∀ x y z u v w,
      f (tmul (X ≫ Y ≫ Z).str ((U ≫ V) ≫ W).str
        (tmul X.str (Y ≫ Z).str x (tmul Y.str Z.str y z))
        (tmul (U ≫ V).str W.str (tmul U.str V.str u v) w)) =
      g (tmul (X ≫ Y ≫ Z).str ((U ≫ V) ≫ W).str
        (tmul X.str (Y ≫ Z).str x (tmul Y.str Z.str y z))
        (tmul (U ≫ V).str W.str (tmul U.str V.str u v) w))) : f = g :=
  hom₂_ext (by ext x y z u v w; exact h x y z u v w)

/-- Two 2-cells out of `((U ⊗ V) ⊗ W) ⊗ (X ⊗ (Y ⊗ Z))` that agree on the pure tensors are
equal. -/
theorem hom₂_ext₃₃' {U : A ⟶ B} {V : B ⟶ C} {W : C ⟶ D} {X : D ⟶ E} {Y : E ⟶ F} {Z : F ⟶ G}
    {R : A ⟶ G} {f g : ((U ≫ V) ≫ W) ≫ X ≫ Y ≫ Z ⟶ R}
    (h : ∀ u v w x y z,
      f (tmul ((U ≫ V) ≫ W).str (X ≫ Y ≫ Z).str
        (tmul (U ≫ V).str W.str (tmul U.str V.str u v) w)
        (tmul X.str (Y ≫ Z).str x (tmul Y.str Z.str y z))) =
      g (tmul ((U ≫ V) ≫ W).str (X ≫ Y ≫ Z).str
        (tmul (U ≫ V).str W.str (tmul U.str V.str u v) w)
        (tmul X.str (Y ≫ Z).str x (tmul Y.str Z.str y z)))) : f = g :=
  hom₂_ext (by ext u v w x y z; exact h u v w x y z)

end Alg2

end Morita
