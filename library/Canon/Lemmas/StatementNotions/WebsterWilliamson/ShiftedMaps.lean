import Mathlib.CategoryTheory.Shift.ShiftSequence
import Mathlib.CategoryTheory.Shift.ShiftedHom

/-!
# Morphisms of nonzero degree as maps between shifts

A morphism of degree `m` gives maps between the shifts of its source and those of its target whose
degrees differ by `m`.
-/

open CategoryTheory

noncomputable section

namespace StatementNotions.WebsterWilliamson

variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ] {X Y Z : C}

/-- A morphism of degree `m` as a map between shifts whose degrees differ by `m`. -/
def between {m : ℤ} (a : ShiftedHom X Y m) {s s' : ℤ} (h : s + m = s') : X⟦s⟧ ⟶ Y⟦s'⟧ :=
  a⟦s⟧' ≫ (shiftFunctorAdd' C m s s' (by rw [add_comm, h])).inv.app Y

theorem between_comp {l m n : ℤ} (a : ShiftedHom X Y l) (b : ShiftedHom Y Z m) (hn : m + l = n)
    {s s' s'' : ℤ} (h : s + l = s') (h' : s' + m = s'') :
    between a h ≫ between b h' = between (a.comp b hn) (show s + n = s'' by lia) := by
  have h₁ := shiftFunctorAdd'_assoc_inv_app m l s n s' s'' hn (by lia) (by lia) Z
  simp only [between, ShiftedHom.comp, Functor.map_comp, Category.assoc, h₁]
  exact congrArg (_ ≫ ·) ((shiftFunctorAdd' C l s s' (by lia)).inv.naturality_assoc b _).symm

theorem between_add [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] {m : ℤ}
    (a b : ShiftedHom X Y m) {s s' : ℤ} (h : s + m = s') :
    between (a + b) h = between a h + between b h := by
  rw [between, Functor.map_add, Preadditive.add_comp, between, between]

theorem map_between (F : C ⥤ D) [F.CommShift ℤ] {m : ℤ} (a : ShiftedHom X Y m) {s s' : ℤ}
    (h : s + m = s') : F.map (between a h) ≫ (F.commShiftIso s').hom.app Y =
      (F.commShiftIso s).hom.app X ≫ between (a.map F) h := by
  simp only [between, ShiftedHom.map, F.commShiftIso_add' (show m + s = s' by lia),
    Functor.CommShift.isoAdd'_hom_app, ← F.map_comp_assoc, Category.assoc, Iso.inv_hom_id_app,
    Functor.comp_obj, Category.comp_id, Functor.commShiftIso_hom_naturality_assoc,
    Functor.map_comp]

theorem shiftMap_between {A : Type*} [Category* A] (F : C ⥤ A) [F.ShiftSequence ℤ] {m : ℤ}
    (a : ShiftedHom X Y m) {s s' i j j' : ℤ} (h : s + m = s') (hj : s + i = j) (hj' : s' + i = j')
    (hm : m + j = j') : F.shiftMap (between a h) i j' hj' =
      (F.shiftIso s i j hj).hom.app X ≫ F.shiftMap a j j' hm := by
  rw [F.shiftIso_hom_app_comp_shiftMap a s s' (by rw [add_comm, h]) i j j' hj hm, between,
    Functor.shiftMap, Functor.map_comp, Category.assoc]

end StatementNotions.WebsterWilliamson
