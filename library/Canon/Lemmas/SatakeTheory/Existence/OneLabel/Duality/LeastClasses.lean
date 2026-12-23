import Canon.Lemmas.SatakeTheory.PinningPart2.Fibre.LayerClasses
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Classes of least degree between products with one factor in common

Let `B` be an exact bifunctor for which the external product of classes is onto in degree `n`.  If
`X` has no classes with values in `X'` below degree `n` and the endomorphisms of `Y` are scalars,
then the classes of degree `n` of `B(X, Y)` with values in `B(X', Y)` come from `X`.  Where the
external product is injective, the product of two classes that are not zero is not zero.

## Main results

* `ExtExternal.exists_mapExactFunctor_flip_eq`, `ExtExternal.exists_mapExactFunctor_obj_eq`
* `ExtExternal.eq_zero_of_pairing_eq_zero`
-/

universe w₁ w₂ w₃ t v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Limits Abelian
open scoped DirectSum TensorProduct

noncomputable section

namespace ExtExternal

variable {k : Type t} [Field k] {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁]
  [HasExt.{w₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [Linear k C₂] [HasExt.{w₂} C₂]
  {D : Type u₃} [Category.{v₃} D] [Abelian D] [Linear k D] [HasExt.{w₃} D]
  (B : C₁ ⥤ C₂ ⥤ D) [∀ X, (B.obj X).Additive] [∀ X, (B.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (B.obj X)] [∀ X, PreservesFiniteColimits (B.obj X)]
  [∀ Y, (B.flip.obj Y).Additive] [∀ Y, (B.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B.flip.obj Y)]
  {X X' : C₁} {Y Y' : C₂}

/-- The classes of least degree between products with the same second factor come from the first
factors. -/
theorem exists_mapExactFunctor_flip_eq {n : ℕ}
    (h : Function.Surjective (product (k := k) B X' Y Y X n))
    (h₁ : ∀ q < n, Subsingleton (Ext.{w₁} X X' q)) (hY : ∀ e : Y ⟶ Y, ∃ r : k, r • 𝟙 Y = e)
    (z : Ext.{w₃} ((B.obj X).obj Y) ((B.obj X').obj Y) n) :
    ∃ x : Ext.{w₁} X X' n, x.mapExactFunctor (B.flip.obj Y) = z := by
  refine mem_of_surjective_product B h ((B.flip.obj Y).mapExtLinearMap k X X' n).range.toAddSubgroup
    (fun p q hpq a b => ?_) z
  by_cases hp : p < n
  · have := h₁ p hp
    rw [Subsingleton.elim a 0, map_zero, LinearMap.zero_apply]
    exact zero_mem _
  obtain rfl : q = 0 := by omega
  obtain rfl : p = n := by omega
  obtain ⟨e, rfl⟩ := (Ext.mk₀_bijective Y Y).2 b
  obtain ⟨r, rfl⟩ := hY e
  refine ⟨r • a, ?_⟩
  rw [pairing_apply, Ext.mapExactFunctor_mk₀, CategoryTheory.Functor.map_smul,
    CategoryTheory.Functor.map_id, Ext.mk₀_smul, Ext.comp_smul, map_smul]
  exact congrArg (r • ·) (Ext.comp_mk₀_id _).symm

/-- The classes of least degree between products with the same first factor come from the second
factors. -/
theorem exists_mapExactFunctor_obj_eq {n : ℕ}
    (h : Function.Surjective (product (k := k) B X Y Y' X n))
    (h₂ : ∀ q < n, Subsingleton (Ext.{w₂} Y Y' q)) (hX : ∀ e : X ⟶ X, ∃ r : k, r • 𝟙 X = e)
    (z : Ext.{w₃} ((B.obj X).obj Y) ((B.obj X).obj Y') n) :
    ∃ y : Ext.{w₂} Y Y' n, y.mapExactFunctor (B.obj X) = z := by
  refine mem_of_surjective_product B h ((B.obj X).mapExtLinearMap k Y Y' n).range.toAddSubgroup
    (fun p q hpq a b => ?_) z
  by_cases hq : q < n
  · have := h₂ q hq
    rw [Subsingleton.elim b 0, map_zero]
    exact zero_mem _
  obtain rfl : p = 0 := by omega
  obtain rfl : q = n := by omega
  obtain ⟨e, rfl⟩ := (Ext.mk₀_bijective X X).2 a
  obtain ⟨r, rfl⟩ := hX e
  refine ⟨r • b, ?_⟩
  rw [pairing_apply, Ext.mapExactFunctor_mk₀, CategoryTheory.Functor.map_smul,
    CategoryTheory.Functor.map_id, Ext.mk₀_smul, Ext.smul_comp, map_smul]
  exact congrArg (r • ·) (Ext.mk₀_id_comp _).symm

/-- Where the external product is injective it has no zero divisors. -/
theorem eq_zero_of_pairing_eq_zero {i j m : ℕ} (hm : i + j = m)
    (h : Function.Injective (product (k := k) B X' Y Y' X m)) {a : Ext.{w₁} X X' i}
    {b : Ext.{w₂} Y Y' j} (hab : pairing (k := k) B hm a b = 0) : a = 0 ∨ b = 0 := by
  classical
  have h1 := product_lof (k := k) B (X' := X') (Y := Y) (Y' := Y') X m ⟨(i, j), hm⟩ a b
  rw [hab, ← map_zero (product (k := k) B X' Y Y' X m)] at h1
  have h2 := congrArg (DirectSum.component k _ _ ⟨(i, j), hm⟩) (h h1)
  rw [DirectSum.component.lof_self, map_zero] at h2
  refine or_iff_not_imp_left.2 fun ha => ?_
  obtain ⟨f, hf⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff k a).1 ha)
  have h3 := congrArg (TensorProduct.lid k _) (congrArg (f.rTensor _) h2)
  simpa [hf] using h3

end ExtExternal

end
