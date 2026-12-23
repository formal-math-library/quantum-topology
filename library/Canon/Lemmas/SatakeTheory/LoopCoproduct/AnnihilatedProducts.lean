/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsStatement.NaturalDuality
import Canon.Lemmas.SatakeTheory.LoopCoproduct.ExternalClasses
import Canon.Lemmas.SatakeTheory.LoopCoproduct.FamilyCup

/-!
# Classes that annihilate external products

By the Künneth formula the classes of an external product of two modules are sums of external
products of classes. Hence a class on a closed subset that annihilates the external products of
classes annihilates all classes, also after inverse images.

## Main results

* `ExtExternal.product_induction`
* `SatakeTheory.isClassCup_of_pairing`
-/

universe w₁ w₂ w₃ w₄ w₅ w₆ w w' t t' d v v' u u' v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian LanglandsSatake LanglandsStatement
  DerivedCategory
open scoped DirectSum TensorProduct

noncomputable section

namespace ExtExternal

variable {k : Type t} [Field k] {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁]
  [HasExt.{w₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [Linear k C₂] [HasExt.{w₂} C₂]
  {D : Type u₃} [Category.{v₃} D] [Abelian D] [Linear k D] [HasExt.{w₃} D] (B : C₁ ⥤ C₂ ⥤ D)
  [∀ X, (B.obj X).Additive] [∀ X, (B.obj X).Linear k] [∀ X, PreservesFiniteLimits (B.obj X)]
  [∀ X, PreservesFiniteColimits (B.obj X)] [∀ Y, (B.flip.obj Y).Additive]
  [∀ Y, (B.flip.obj Y).Linear k] [∀ Y, PreservesFiniteLimits (B.flip.obj Y)]
  [∀ Y, PreservesFiniteColimits (B.flip.obj Y)]

/-- **Induction on extensions of external products**: where the external product of extensions is
onto, a property closed under sums holds for all extensions if it holds for external products. -/
theorem product_induction {X X' : C₁} {Y Y' : C₂} {n : ℕ}
    (h : Function.Surjective (product (k := k) B X' Y Y' X n))
    {S : Ext.{w₃} ((B.obj X).obj Y) ((B.obj X').obj Y') n → Prop} (h₀ : S 0)
    (hadd : ∀ u v, S u → S v → S (u + v))
    (hp : ∀ (p q : ℕ) (h : p + q = n) (a : Ext.{w₁} X X' p) (b : Ext.{w₂} Y Y' q),
      S (pairing (k := k) B h a b)) (u) : S u := by
  obtain ⟨T, rfl⟩ := h u
  induction T using DirectSum.induction_on with
  | zero => rwa [map_zero]
  | add x y hx hy => rw [map_add]; exact hadd _ _ hx hy
  | of i z =>
    induction z using TensorProduct.induction_on with
    | zero => rwa [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add]; exact hadd _ _ hx hy
    | tmul a b =>
      rw [← DirectSum.lof_eq_of k, product_lof]
      exact hp _ _ i.2 a b

end ExtExternal

namespace SatakeTheory

section Follow

variable {D : Type*} [Category* D] [HasShift D ℤ] [Preadditive D] {O K N N' : D} {t : O ⟶ K}
  {a i j : ℤ} {w : ShiftedHom O K a} {z : ShiftedHom O N i} {h : i + a = j}

/-- A class that annihilates a class annihilates it after a map. -/
theorem IsClassCup.follow_zero (H : IsClassCup t w z 0 h) (e : N ⟶ N') :
    IsClassCup t w (z ≫ e⟦i⟧' ) 0 h := by
  have := H.comp (ShiftedHom.mk₀ (0 : ℤ) rfl e) (zero_add i) (zero_add j)
  rwa [ShiftedHom.comp_mk₀, ShiftedHom.zero_comp] at this

/-- A class that annihilates an extension annihilates it after a map. -/
theorem IsClassCup.comp_mk₀_zero {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w'} C]
    [HasDerivedCategory.{t'} C] {O M N : C} {K : DerivedCategory C}
    {t : (singleFunctor C 0).obj O ⟶ K} {a : ℤ} {w : ShiftedHom ((singleFunctor C 0).obj O) K a}
    {n : ℕ} {x : Ext.{w'} O M n} (H : IsClassCup t w x.hom 0 rfl) (f : M ⟶ N) :
    IsClassCup t w (x.comp (Ext.mk₀ f) (add_zero n)).hom 0 rfl := by
  have h : x.hom ≫ ((singleFunctor C 0).map f)⟦(n : ℤ)⟧' =
      (x.comp (Ext.mk₀ f) (add_zero n)).hom := by
    rw [Ext.comp_hom, Ext.mk₀_hom]
    exact (ShiftedHom.comp_mk₀ _ _ _ _).symm
  exact h ▸ H.follow_zero _

end Follow

section Images

variable {k : Type t} [Field k] {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁]
  [HasExt.{w₁} C₁] [EnoughInjectives C₁] {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂]
  [Linear k C₂] [HasExt.{w₂} C₂] [EnoughInjectives C₂] {D : Type u₃} [Category.{v₃} D] [Abelian D]
  [Linear k D] [HasExt.{w₃} D]
  {C₁' : Type u₄} [Category.{v₄} C₁'] [Abelian C₁'] [Linear k C₁']
  [HasExt.{w₄} C₁'] [EnoughInjectives C₁'] {C₂' : Type u₅} [Category.{v₅} C₂'] [Abelian C₂']
  [Linear k C₂'] [EnoughInjectives C₂']
  [HasExt.{w₅} C₂'] {D' : Type u₆} [Category.{v₆} D'] [Abelian D'] [Linear k D'] [HasExt.{w₆} D']
  [HasDerivedCategory.{d} D']
  (B : C₁ ⥤ C₂ ⥤ D) [∀ X, (B.obj X).Additive] [∀ X, (B.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (B.obj X)] [∀ X, PreservesFiniteColimits (B.obj X)]
  [∀ Y, (B.flip.obj Y).Additive] [∀ Y, (B.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B.flip.obj Y)]
  (B' : C₁' ⥤ C₂' ⥤ D') [∀ X, (B'.obj X).Additive] [∀ X, (B'.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (B'.obj X)] [∀ X, PreservesFiniteColimits (B'.obj X)]
  [∀ Y, (B'.flip.obj Y).Additive] [∀ Y, (B'.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B'.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B'.flip.obj Y)]
  {F : D ⥤ D'} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {G₁ : C₁ ⥤ C₁'} [G₁.Additive] [PreservesFiniteLimits G₁] [PreservesFiniteColimits G₁]
  {G₂ : C₂ ⥤ C₂'} [G₂.Additive] [PreservesFiniteLimits G₂] [PreservesFiniteColimits G₂]
  (τ : B ⋙ (Functor.whiskeringRight C₂ D D').obj F ⟶
    G₁ ⋙ B' ⋙ (Functor.whiskeringLeft C₂ C₂' D').obj G₂)

/-- **Classes that annihilate external products**: when the external products of classes of `M` and
`N` are onto, a class that annihilates the external products of their images annihilates the images
of all classes. -/
theorem isClassCup_of_pairing {O₁ M : C₁} {O₂ N : C₂} {O : D} {O₁' : C₁'} {O₂' : C₂'} {O' : D'}
    {φ : O ≅ (B.obj O₁).obj O₂} {φ' : O' ⟶ (B'.obj O₁').obj O₂'} {ε : O' ⟶ F.obj O}
    {ε₁ : O₁' ⟶ G₁.obj O₁} {ε₂ : O₂' ⟶ G₂.obj O₂}
    (hφ : ε ≫ F.map φ.hom ≫ (τ.app O₁).app O₂ = φ' ≫ (B'.map ε₁).app O₂' ≫ (B'.obj _).map ε₂)
    [IsIso ((τ.app M).app N)] {n : ℕ}
    (hB : Function.Surjective (ExtExternal.product (k := k) B M O₂ N O₁ n))
    {K : DerivedCategory D'} {t : (singleFunctor D' 0).obj O' ⟶ K} {a : ℤ}
    {w : ShiftedHom ((singleFunctor D' 0).obj O') K a}
    (hw : ∀ (p q : ℕ) (x : Ext.{w₁} O₁ M p) (y : Ext.{w₂} O₂ N q),
      IsClassCup t w ((Ext.mk₀ φ').comp (ExtExternal.pairing (k := k) B' rfl
        ((Ext.mk₀ ε₁).comp (x.mapExactFunctor G₁) (zero_add p))
          ((Ext.mk₀ ε₂).comp (y.mapExactFunctor G₂) (zero_add q))) (zero_add _)).hom 0 rfl)
    (u : Ext.{w₃} O ((B.obj M).obj N) n) :
    IsClassCup t w ((Ext.mk₀ ε).comp (u.mapExactFunctor F) (zero_add n)).hom 0 rfl := by
  have h₁ : ∀ v : Ext.{w₃} ((B.obj O₁).obj O₂) ((B.obj M).obj N) n, IsClassCup t w ((Ext.mk₀ ε).comp
      (((Ext.mk₀ φ.hom).comp v (zero_add n)).mapExactFunctor F) (zero_add n)).hom 0 rfl := by
    refine ExtExternal.product_induction (k := k) B hB ?_ (fun u v hu hv => ?_) fun p q h x y => ?_
    · rw [Ext.comp_zero, Ext.mapExactFunctor_zero, Ext.comp_zero, Ext.zero_hom]
      exact IsClassCup.zero _
    · rw [Ext.comp_add, Ext.mapExactFunctor_add, Ext.comp_add, Ext.add_hom]
      have := hu.add hv
      rwa [add_zero] at this
    · subst h
      have h₁ := ExtExternal.comp_pairing_comparison (k := k) B B' τ hφ rfl x y
      have h₂ := hw p q x y
      rw [← h₁] at h₂
      have h₃ := h₂.comp_mk₀_zero (inv ((τ.app M).app N))
      rwa [Ext.comp_assoc _ _ _ (add_zero _) (add_zero 0) (by omega), Ext.mk₀_comp_mk₀,
        IsIso.hom_inv_id, Ext.comp_mk₀_id] at h₃
  have h₂ := h₁ ((Ext.mk₀ φ.inv).comp u (zero_add n))
  rwa [← Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (by omega), Ext.mk₀_comp_mk₀,
    Iso.hom_inv_id, Ext.mk₀_id_comp] at h₂

end Images

section Pullback

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] [HasDerivedCategory.{t} C]
  {C' : Type u'} [Category.{v'} C'] [Abelian C'] [HasExt.{w'} C'] [HasDerivedCategory.{t'} C']
  (F : C ⥤ C') [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The inverse image of a class in the derived category. -/
theorem pullbackClass_hom {O M : C} {O' : C'} (ε : O' ⟶ F.obj O) {n : ℕ} (u : Ext.{w} O M n) :
    pullbackClass F ε u.hom ≫ (F.mapDerivedCategory.commShiftIso (n : ℤ)).hom.app _ =
      (((Ext.mk₀ ε).comp (u.mapExactFunctor F) (zero_add n) : Ext.{w'} O' (F.obj M) n).hom ≫
        ((F.mapDerivedCategorySingleFunctor 0).inv.app M)⟦(n : ℤ)⟧' :
          (singleFunctor C' 0).obj O' ⟶ _) := by
  rw [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp, Ext.mapExactFunctor_hom]
  simp [pullbackClass, ShiftedHom.map, ← Functor.map_comp]

/-- A class that annihilates the inverse images of all classes of a module, in the derived
category. -/
theorem isClassCup_pullbackClass {O M : C} {O' : C'} {ε : O' ⟶ F.obj O} {K : DerivedCategory C'}
    {t : (singleFunctor C' 0).obj O' ⟶ K} {a : ℤ}
    {w : ShiftedHom ((singleFunctor C' 0).obj O') K a}
    (hw : ∀ (n : ℕ) (u : Ext.{w} O M n), IsClassCup t w
      ((Ext.mk₀ ε).comp (u.mapExactFunctor F) (zero_add n) : Ext.{w'} O' (F.obj M) n).hom 0 rfl)
    (i : ℤ) (u : ShiftedHom ((singleFunctor C 0).obj O) ((singleFunctor C 0).obj M) i) :
    IsClassCup t w (pullbackClass F ε u ≫ (F.mapDerivedCategory.commShiftIso i).hom.app _) 0
      rfl := by
  rcases lt_or_ge i 0 with hi | hi
  · have := subsingleton_hom_shift_of_neg O M hi
    obtain rfl : u = 0 := Subsingleton.elim _ _
    have h₀ : pullbackClass F ε (0 : (singleFunctor C 0).obj O ⟶ ((singleFunctor C 0).obj M)⟦i⟧) ≫
        (F.mapDerivedCategory.commShiftIso i).hom.app _ = 0 := by simp [pullbackClass]
    exact cast (congrArg (fun z => IsClassCup t w z 0 rfl) h₀.symm) (IsClassCup.zero rfl)
  · lift i to ℕ using hi
    obtain ⟨u, rfl⟩ := Ext.homEquiv.surjective u
    have := (hw i u).follow_zero ((F.mapDerivedCategorySingleFunctor 0).inv.app M)
    exact cast (congrArg (fun z => IsClassCup t w z 0 rfl) (pullbackClass_hom F ε u).symm) this

end Pullback

end SatakeTheory

end
