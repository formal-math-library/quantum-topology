/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.ClassMaps
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.ScalarEndomorphisms
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

/-!
# Values of modules and of the classes between them

A functor on the derived category of an abelian category gives the objects values in all degrees and
the classes between them maps between these values.  Values are kept as data of their own, for the
classes between the objects with some property, so that derived categories are not unfolded.

## Main definitions

* `SatakeTheory.ClassValues`: values of objects and classes.

## Main results

* `SatakeTheory.ClassValues.map_comp_smul_comp_map`: the value of a composite of two classes with a
  map and a constant between them.
-/

noncomputable section

universe w

open CategoryTheory Limits Abelian

namespace SatakeTheory

/-- Values of the objects with a property, one in each degree, and of the classes between them. -/
structure ClassValues {M : Type*} [Category* M] [Abelian M] [HasExt.{w} M] (Q : ObjectProperty M)
    (H : Type*) [Category* H] [Preadditive H] where
  /-- The values of the objects in one degree. -/
  obj (r : ℤ) : Q.FullSubcategory ⥤ H
  /-- The values of the classes. -/
  map {X Y : Q.FullSubcategory} {n : ℕ} {r s : ℤ} (h : n + r = s) :
    Ext X.obj Y.obj n →+ ((obj r).obj X ⟶ (obj s).obj Y)
  map_comp {X Y Z : Q.FullSubcategory} {n m l : ℕ} (x : Ext X.obj Y.obj n) (y : Ext Y.obj Z.obj m)
    (h : n + m = l) {r s t : ℤ} (hr : n + r = s) (hs : m + s = t) (ht : l + r = t) :
    map ht (x.comp y h) = map hr x ≫ map hs y
  map_mk₀ {X Y : Q.FullSubcategory} (f : X ⟶ Y) {r : ℤ} (h : ((0 : ℕ) : ℤ) + r = r) :
    map h (Ext.mk₀ f.hom) = (obj r).map f
  bijective_map {X Y : Q.FullSubcategory} {n : ℕ} {r s : ℤ} (h : n + r = s) :
    Function.Bijective (map (X := X) (Y := Y) h)

namespace ClassValues

variable {M H : Type*} [Category* M] [Abelian M] [HasExt.{w} M] {Q : ObjectProperty M} [Category* H]
  [Preadditive H] (v : ClassValues Q H)

/-- All maps between values in one degree are values. -/
theorem bijective_obj_map (r : ℤ) (X Y : Q.FullSubcategory) :
    Function.Bijective ((v.obj r).map : (X ⟶ Y) → _) := by
  have h : ((v.obj r).map : (X ⟶ Y) → _) = v.map (by simp) ∘ Ext.mk₀ ∘ fun f => f.hom :=
    funext fun f => (v.map_mk₀ f _).symm
  rw [h]
  exact (v.bijective_map _).comp ((Ext.mk₀_bijective _ _).comp
    Q.fullyFaithfulι.homEquiv.bijective)

instance (r : ℤ) : (v.obj r).Full := ⟨fun {X Y} => (v.bijective_obj_map r X Y).2⟩

instance (r : ℤ) : (v.obj r).Faithful := ⟨fun {X Y} => @(v.bijective_obj_map r X Y).1⟩

/-- Maps before a class. -/
@[reassoc]
theorem obj_map_comp_map {X Y Z : Q.FullSubcategory} (f : X ⟶ Y) {n : ℕ} (x : Ext Y.obj Z.obj n)
    {r s : ℤ} (h : n + r = s) :
    (v.obj r).map f ≫ v.map h x = v.map h ((Ext.mk₀ f.hom).comp x (zero_add n)) := by
  rw [v.map_comp (Ext.mk₀ f.hom) x (zero_add n) (by simp) h h, v.map_mk₀]

/-- Maps after a class. -/
@[reassoc]
theorem map_comp_obj_map {X Y Z : Q.FullSubcategory} {n : ℕ} (x : Ext X.obj Y.obj n) (f : Y ⟶ Z)
    {r s : ℤ} (h : n + r = s) :
    v.map h x ≫ (v.obj s).map f = v.map h (x.comp (Ext.mk₀ f.hom) (add_zero n)) := by
  rw [v.map_comp x (Ext.mk₀ f.hom) (add_zero n) h (by simp) h, v.map_mk₀]

/-- Sums of values of classes. -/
theorem sum_comp_map_comp {ι : Type*} [Fintype ι] {X Y : Q.FullSubcategory} {n : ℕ} {r s : ℤ}
    (h : n + r = s) {A B : H} (i : A ⟶ (v.obj r).obj X) (o : (v.obj s).obj Y ⟶ B)
    (z : ι → Ext X.obj Y.obj n) : ∑ j, i ≫ v.map h (z j) ≫ o = i ≫ v.map h (∑ j, z j) ≫ o := by
  rw [map_sum, Preadditive.sum_comp, Preadditive.comp_sum]

variable {k : Type*} [Field k] [Linear k M]

/-- Multiples of a class. -/
theorem map_smul {X Y : Q.FullSubcategory} {n : ℕ} (c : k) (x : Ext X.obj Y.obj n) {r s : ℤ}
    (h : n + r = s) : v.map h (c • x) = (v.obj r).map (c • 𝟙 X) ≫ v.map h x := by
  rw [v.obj_map_comp_map]
  congr 1
  exact (Ext.mk₀_id_comp (c • x)).symm.trans (by
    rw [Ext.comp_smul, ← Ext.smul_comp, ← Ext.mk₀_smul]
    rfl)

/-- Multiples of a class. -/
theorem map_smul' {X Y : Q.FullSubcategory} {n : ℕ} (c : k) (x : Ext X.obj Y.obj n) {r s : ℤ}
    (h : n + r = s) : v.map h (c • x) = v.map h x ≫ (v.obj s).map (c • 𝟙 Y) := by
  rw [v.map_comp_obj_map]
  congr 1
  exact (Ext.comp_mk₀_id (c • x)).symm.trans (by
    rw [Ext.smul_comp, ← Ext.comp_smul, ← Ext.mk₀_smul]
    rfl)

/-- Multiples of a class before a map. -/
theorem map_smul_comp_mk₀ {X Y Y' : Q.FullSubcategory} {n : ℕ} (c : k) (x : Ext X.obj Y.obj n)
    (g : Y ⟶ Y') {r s : ℤ} (h : n + r = s) :
    v.map h (c • x.comp (Ext.mk₀ g.hom) (add_zero n)) = v.map h (c • x) ≫ (v.obj s).map g := by
  rw [v.map_comp_obj_map, Ext.smul_comp]

/-- Multiples of a class between two maps. -/
theorem map_smul_mk₀_comp {X X' Y Y' : Q.FullSubcategory} {n : ℕ} (c : k) (f : X ⟶ X')
    (x : Ext X'.obj Y.obj n) (g : Y ⟶ Y') {r s : ℤ} (h : n + r = s) :
    v.map h (c • (Ext.mk₀ f.hom).comp (x.comp (Ext.mk₀ g.hom) (add_zero n)) (zero_add n)) =
      (v.obj r).map f ≫ v.map h (c • x) ≫ (v.obj s).map g := by
  rw [v.map_comp_obj_map, v.obj_map_comp_map, Ext.smul_comp, Ext.comp_smul]

/-- The value of a composite of two classes with a map and a scalar between them. -/
@[reassoc]
theorem map_comp_smul_comp_map {X Y Y' Z : Q.FullSubcategory} {n m l : ℕ} (x : Ext X.obj Y.obj n)
    (f : Y ⟶ Y') (c : k) (y : Ext Y'.obj Z.obj m) (h : n + m = l) {r s t : ℤ} (hr : n + r = s)
    (hs : m + s = t) (ht : l + r = t) :
    v.map hr x ≫ (v.obj s).map f ≫ (v.obj s).map (c • 𝟙 Y') ≫ v.map hs y =
      v.map ht (c • x.comp ((Ext.mk₀ f.hom).comp y (zero_add m)) h) := by
  rw [← v.map_smul, v.obj_map_comp_map, ← v.map_comp _ _ h hr hs ht, Ext.comp_smul, Ext.comp_smul]

end ClassValues

end SatakeTheory
