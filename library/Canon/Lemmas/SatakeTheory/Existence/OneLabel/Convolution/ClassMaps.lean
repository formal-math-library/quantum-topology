import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.CategoryTheory.Shift.ShiftedHom

/-!
# Classes between modules as maps between their shifts

A class of degree `n` between two objects of an abelian category is a map in the derived category
between their shifts, for each shift of the first.

## Main definitions

* `SatakeTheory.shiftedMap`: a map of degree `n` as a map between shifts.
* `SatakeTheory.classMap`: the same for classes.
-/

noncomputable section

universe w t

open CategoryTheory Limits Abelian

namespace SatakeTheory

section

variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ] {X Y Z : C}
  {a b c r s t : ℤ}

/-- A map of degree `a` as a map between shifts. -/
def shiftedMap (f : ShiftedHom X Y a) (h : a + r = s) : X⟦r⟧ ⟶ Y⟦s⟧ :=
  f⟦r⟧' ≫ (shiftFunctorAdd' C a r s h).inv.app Y

/-- Composites of maps of degrees `a` and `b`. -/
theorem shiftedMap_comp (f : ShiftedHom X Y a) (g : ShiftedHom Y Z b) (h : b + a = c)
    (hr : a + r = s) (hs : b + s = t) (ht : c + r = t) :
    shiftedMap (f.comp g h) ht = shiftedMap f hr ≫ shiftedMap g hs := by
  have e := shiftFunctorAdd'_assoc_inv_app b a r c s t h hr (by omega) Z
  have n := (shiftFunctorAdd' C a r s hr).inv.naturality g
  simp only [shiftedMap, ShiftedHom.comp, Functor.map_comp, Category.assoc]
  rw [e]
  exact congrArg (f⟦r⟧' ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) n).trans (Category.assoc _ _ _)))

/-- Maps of degree zero. -/
theorem shiftedMap_mk₀ (f : X ⟶ Y) (h₀ : a = 0) (h : a + r = r) :
    shiftedMap (ShiftedHom.mk₀ a h₀ f) h = f⟦r⟧' := by
  subst h₀
  simp only [shiftedMap, ShiftedHom.mk₀, Functor.map_comp, Category.assoc,
    shiftFunctorAdd'_zero_add_inv_app, shiftFunctorZero', eqToIso_refl, Iso.refl_trans]
  rw [← Functor.map_comp, Iso.inv_hom_id_app]
  exact (congrArg (f⟦r⟧' ≫ ·) ((shiftFunctor C r).map_id Y)).trans (Category.comp_id _)

/-- Maps before a map of one degree. -/
theorem map_shiftedMap_comp (g : X ⟶ Y) (f : ShiftedHom Y Z a) (h : a + r = s) :
    g⟦r⟧' ≫ shiftedMap f h = shiftedMap (Y := Z) (g ≫ f) h :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ((shiftFunctor C r).map_comp g f).symm)

/-- Maps after a map of one degree. -/
theorem shiftedMap_comp_map (f : ShiftedHom X Y a) (g : Y ⟶ Z) (h : a + r = s) :
    shiftedMap f h ≫ g⟦s⟧' = shiftedMap (Y := Z) (f ≫ (shiftFunctor C a).map g) h := by
  have n := (shiftFunctorAdd' C a r s h).inv.naturality g
  refine (Category.assoc _ _ _).trans ((congrArg (f⟦r⟧' ≫ ·) n.symm).trans ?_)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ((shiftFunctor C r).map_comp f _).symm)

/-- Functors that commute with shifts carry maps between shifts. -/
theorem map_shiftedMap (F : C ⥤ D) [F.CommShift ℤ] (f : ShiftedHom X Y a) (h : a + r = s) :
    F.map (shiftedMap f h) ≫ (F.commShiftIso s).hom.app Y =
      (F.commShiftIso r).hom.app X ≫ shiftedMap (f.map F) h := by
  simp only [shiftedMap, ShiftedHom.map, Functor.map_comp, Category.assoc]
  rw [F.commShiftIso_add' h, Functor.CommShift.isoAdd'_hom_app]
  have e : F.map ((shiftFunctorAdd' C a r s h).inv.app Y) ≫
      F.map ((shiftFunctorAdd' C a r s h).hom.app Y) = 𝟙 _ := by
    rw [← F.map_comp, Iso.inv_hom_id_app]
    exact F.map_id _
  rw [reassoc_of% e]
  exact ((F.commShiftIso_hom_naturality_assoc f r _).trans rfl)

/-- Every map between shifts is one of a map of one degree. -/
theorem bijective_shiftedMap (h : a + r = s) :
    Function.Bijective fun f : ShiftedHom X Y a => shiftedMap f h :=
  (Iso.homToEquiv ((shiftFunctorAdd' C a r s h).symm.app Y)).bijective.comp
    (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor C r)).homEquiv.bijective

/-- Shifts carry maps between shifts. -/
theorem shiftedMap_shift {d r' s' : ℤ} (f : ShiftedHom X Y a) (h : a + r = s) (hr : r + d = r')
    (hs : s + d = s') (h' : a + r' = s') :
    (shiftedMap f h)⟦d⟧' ≫ (shiftFunctorAdd' C s d s' hs).inv.app Y =
      (shiftFunctorAdd' C r d r' hr).inv.app X ≫ shiftedMap f h' := by
  have e := shiftFunctorAdd'_assoc_inv_app a r d s r' s' h hr (by omega) Y
  have n := (shiftFunctorAdd' C r d r' hr).inv.naturality f
  simp only [shiftedMap, Functor.map_comp, Category.assoc]
  rw [e]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) n).trans (Category.assoc _ _ _))

end

section

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory.{t} A] [HasExt.{w} A]

/-- A class as a map between shifts. -/
def classMap {X Y : A} {n : ℕ} (x : Ext X Y n) {r s : ℤ} (h : n + r = s) :
    ((DerivedCategory.singleFunctor A 0).obj X)⟦r⟧ ⟶
      ((DerivedCategory.singleFunctor A 0).obj Y)⟦s⟧ :=
  shiftedMap x.hom h

/-- Products of classes are composites. -/
theorem classMap_comp {X Y Z : A} {n m l : ℕ} (x : Ext X Y n) (y : Ext Y Z m) (h : n + m = l)
    {r s t : ℤ} (hr : n + r = s) (hs : m + s = t) (ht : l + r = t) :
    classMap (x.comp y h) ht = classMap x hr ≫ classMap y hs := by
  rw [classMap, Ext.comp_hom]
  exact shiftedMap_comp _ _ _ hr hs ht

/-- Classes of degree zero are maps. -/
theorem classMap_mk₀ {X Y : A} (f : X ⟶ Y) {r : ℤ} (h : ((0 : ℕ) : ℤ) + r = r) :
    classMap (Ext.mk₀ f) h = ((DerivedCategory.singleFunctor A 0).map f)⟦r⟧' := by
  rw [classMap, Ext.mk₀_hom]
  exact shiftedMap_mk₀ _ _ _

/-- All maps between shifts of objects are classes. -/
theorem bijective_classMap (X Y : A) (n : ℕ) {r s : ℤ} (h : n + r = s) :
    Function.Bijective fun x : Ext X Y n => classMap x h :=
  (bijective_shiftedMap h).comp Ext.homEquiv.bijective

end

end SatakeTheory
