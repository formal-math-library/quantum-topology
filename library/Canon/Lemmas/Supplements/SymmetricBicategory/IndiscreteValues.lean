import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric
import Canon.Lemmas.Supplements.SymmetricBicategory.Indiscrete

/-!
# Hexagonators and syllepses on `Indiscrete G A`

The bicategory `Indiscrete G A` has exactly one 1-cell between any two objects, and its 2-cells are
the elements of the abelian group `A`. So the naturality of the hexagonators `R`, `S` and of a
syllepsis says that their labels do not depend on the objects. All other choices are free: any two
elements of `A` are the labels of hexagonators, and any element is that of a syllepsis.
-/

open CategoryTheory Bicategory

namespace Supplements.Indiscrete

variable {G A : Type} [Add G] [AddCommGroup A] {a b c a' b' c' : Indiscrete G A}

@[simp]
theorem lbl_bNat (f : a ⟶ a') (g : b ⟶ b') :
    lbl (Braiding.bNat (braiding G A) f g).hom = 0 := rfl

@[simp]
theorem lbl_bInvNat (f : a ⟶ a') (g : b ⟶ b') :
    lbl (Braiding.bInvNat (braiding G A) f g).hom = 0 := rfl

@[simp]
theorem lbl_assocInvNat (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    lbl ((tensorAssociator G A).assocInvNat f g h).hom = 0 := rfl

section Hexagonators

variable (H : Hexagonators (braiding G A))

/-- By naturality the hexagonator `R` has the same label at any three objects. -/
theorem lbl_hexR_eq (a b c a' b' c' : Indiscrete G A) :
    lbl (H.hexR a b c).hom = lbl (H.hexR a' b' c').hom := by
  simpa using (congrArg lbl (H.hexR_naturality (arrow a a') (arrow b b') (arrow c c'))).symm

/-- By naturality the hexagonator `S` has the same label at any three objects. -/
theorem lbl_hexS_eq (a b c a' b' c' : Indiscrete G A) :
    lbl (H.hexS a b c).hom = lbl (H.hexS a' b' c').hom := by
  simpa using (congrArg lbl (H.hexS_naturality (arrow a a') (arrow b b') (arrow c c'))).symm

end Hexagonators

/-- By naturality a syllepsis has the same label at any two objects. -/
theorem lbl_app_eq (v : Syllepsis (braiding G A)) (a b a' b' : Indiscrete G A) :
    lbl (v.app a b).hom = lbl (v.app a' b').hom := by
  simpa using (congrArg lbl (v.naturality (arrow a a') (arrow b b'))).symm

variable (G)

/-- The hexagonators with the labels `r` and `s`. -/
def hexagonators (r s : A) : Hexagonators (braiding G A) where
  hexR _ _ _ := isoOf r
  hexR_naturality _ _ _ := hom_ext (by simp)
  hexS _ _ _ := isoOf s
  hexS_naturality _ _ _ := hom_ext (by simp)

@[simp]
theorem lbl_hexR_hexagonators (r s : A) (a b c : Indiscrete G A) :
    lbl ((hexagonators G r s).hexR a b c).hom = r := rfl

@[simp]
theorem lbl_hexS_hexagonators (r s : A) (a b c : Indiscrete G A) :
    lbl ((hexagonators G r s).hexS a b c).hom = s := rfl

/-- The syllepsis with the label `v`. -/
def syllepsis (v : A) : Syllepsis (braiding G A) where
  app _ _ := isoOf v
  naturality _ _ := hom_ext (by simp)

@[simp]
theorem lbl_app_syllepsis (v : A) (a b : Indiscrete G A) :
    lbl ((syllepsis G v).app a b).hom = v := rfl

end Supplements.Indiscrete
