/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.RestrictedBifunctor
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.ClassValues
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.PulledProducts
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# Products of values of classes

An exact functor between abelian categories may be compatible with values of objects and classes,
and so may a product of two variables, with the products of the values.  A class from a product to
the value of an exact functor then gives a map from a product of values, and its pullbacks are
known.

## Main definitions

* `SatakeTheory.ClassLift`: a functor compatible with values.
* `SatakeTheory.ClassProduct`: a product compatible with values.
* `SatakeTheory.ClassProduct.mul`: the map from a product of values that belongs to a class.

## Main results

* `SatakeTheory.pullMul_mul`: its pullbacks.
-/

noncomputable section

universe w v₂ u₂

open CategoryTheory Limits Abelian MonoidalCategory Functor.LaxMonoidal Functor.Monoidal

namespace SatakeTheory

section

variable {M M' : Type*} [Category* M] [Category* M'] {Q : ObjectProperty M}
  {Q' : ObjectProperty M'} {F : M ⥤ M'}

/-- A functor on full subcategories. -/
def restrictFunctor (h : ∀ A, Q A → Q' (F.obj A)) : Q.FullSubcategory ⥤ Q'.FullSubcategory :=
  Q'.lift (Q.ι ⋙ F) fun A => h _ A.property

end

section Lift

variable {M M' H H' : Type*} [Category* M] [Category* M'] [Category* H] [Category* H'] [Abelian M]
  [Abelian M'] [HasExt.{w} M] [HasExt.{w} M'] [Preadditive H] [Preadditive H']
  {Q : ObjectProperty M} {Q' : ObjectProperty M'} (v : ClassValues Q H) (v' : ClassValues Q' H')
  {F : M ⥤ M'} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- An exact functor acts on the values of classes as a functor of the values. -/
structure ClassLift (hF : ∀ A, Q A → Q' (F.obj A)) (G : H ⥤ H') where
  /-- The comparison of the values. -/
  iso (r : ℤ) : restrictFunctor hF ⋙ v'.obj r ≅ v.obj r ⋙ G
  map_map {A B : Q.FullSubcategory} {n : ℕ} (x : Ext A.obj B.obj n) {r s : ℤ} (h : n + r = s) :
    G.map (v.map h x) = (iso r).inv.app A ≫ v'.map (Y := (restrictFunctor hF).obj B) h
      (x.mapExactFunctor F) ≫ (iso s).hom.app B

end Lift

section Product

variable {M₁ M₂ M H₁ H₂ H : Type*} [Category* M₁] [Category* M₂] [Category* M] [Category* H₁]
  [Category* H₂] [Category* H] [Abelian M₁] [Abelian M₂] [Abelian M] [HasExt.{w} M₁]
  [HasExt.{w} M₂] [HasExt.{w} M] [Preadditive H₁] [Preadditive H₂] [Preadditive H]
  [MonoidalCategory H] {Q₁ : ObjectProperty M₁} {Q₂ : ObjectProperty M₂} {Q : ObjectProperty M}
  (v₁ : ClassValues Q₁ H₁) (v₂ : ClassValues Q₂ H₂) (v : ClassValues Q H) {F : M₁ ⥤ M₂ ⥤ M}

/-- The values of a product of two variables are products of values. -/
structure ClassProduct (hF : ∀ A B, Q₁ A → Q₂ B → Q ((F.obj A).obj B)) (G₁ : H₁ ⥤ H)
    (G₂ : H₂ ⥤ H) where
  /-- The comparison of the values. -/
  iso {r s t : ℤ} (h : r + s = t) : Functor.uncurry.obj (restrictBifunctor Q₁ Q₂ hF) ⋙ v.obj t ≅
    (v₁.obj r ⋙ G₁).prod (v₂.obj s ⋙ G₂) ⋙ tensor H

variable {v₁ v₂ v} {hF : ∀ A B, Q₁ A → Q₂ B → Q ((F.obj A).obj B)} {G₁ : H₁ ⥤ H} {G₂ : H₂ ⥤ H}
  (B : ClassProduct v₁ v₂ v hF G₁ G₂)

/-- The product carries classes in the first variable to classes. -/
def ClassProduct.IsLeft [∀ N, (F.flip.obj N).Additive] [∀ N, PreservesFiniteLimits (F.flip.obj N)]
    [∀ N, PreservesFiniteColimits (F.flip.obj N)] : Prop :=
  ∀ (X Y : Q₁.FullSubcategory) {n : ℕ} (x : Ext X.obj Y.obj n) (N : Q₂.FullSubcategory)
    {r r' s t t' : ℤ} (h : r + s = t) (h' : r' + s = t') (hr : n + r = r') (ht : n + t = t'),
    G₁.map (v₁.map hr x) ▷ G₂.obj ((v₂.obj s).obj N) = (B.iso h).inv.app (X, N) ≫
      v.map (Y := ((restrictBifunctor Q₁ Q₂ hF).obj Y).obj N) ht
        (x.mapExactFunctor (F.flip.obj N.obj)) ≫ (B.iso h').hom.app (Y, N)

/-- The product carries classes in the second variable to classes. -/
def ClassProduct.IsRight [∀ M, (F.obj M).Additive] [∀ M, PreservesFiniteLimits (F.obj M)]
    [∀ M, PreservesFiniteColimits (F.obj M)] : Prop :=
  ∀ (X : Q₁.FullSubcategory) (N N' : Q₂.FullSubcategory) {n : ℕ} (x : Ext N.obj N'.obj n)
    {r s s' t t' : ℤ} (h : r + s = t) (h' : r + s' = t') (hs : n + s = s') (ht : n + t = t'),
    G₁.obj ((v₁.obj r).obj X) ◁ G₂.map (v₂.map hs x) = (B.iso h).inv.app (X, N) ≫
      v.map (Y := ((restrictBifunctor Q₁ Q₂ hF).obj X).obj N') ht
        (x.mapExactFunctor (F.obj X.obj)) ≫ (B.iso h').hom.app (X, N')

variable {M₀ H₀ : Type*} [Category* M₀] [Category* H₀] [Abelian M₀] [HasExt.{w} M₀]
  [Preadditive H₀] {Q₀ : ObjectProperty M₀} {v₀ : ClassValues Q₀ H₀} {K : M₀ ⥤ M} [K.Additive]
  [PreservesFiniteLimits K] [PreservesFiniteColimits K] {hK : ∀ A, Q₀ A → Q (K.obj A)}
  {G₀ : H₀ ⥤ H}

/-- The map from a product of values that belongs to a class. -/
def ClassProduct.mul (C : ClassLift v₀ v hK G₀) {X : Q₁.FullSubcategory} {Y : Q₂.FullSubcategory}
    {Z : Q₀.FullSubcategory} {n : ℕ} {r s t t' : ℤ} (h : r + s = t) (ht : n + t = t')
    (x : Ext ((F.obj X.obj).obj Y.obj) (K.obj Z.obj) n) :
    G₁.obj ((v₁.obj r).obj X) ⊗ G₂.obj ((v₂.obj s).obj Y) ⟶ G₀.obj ((v₀.obj t').obj Z) :=
  (B.iso h).inv.app (X, Y) ≫ v.map (Y := (restrictFunctor hK).obj Z) ht x ≫ (C.iso t').hom.app Z

end Product

section Pull

variable {𝒱 : Type*} [Category* 𝒱] {𝒞 : 𝒱 → Type u₂} [∀ X, Category.{v₂} (𝒞 X)]
  [∀ X, MonoidalCategory (𝒞 X)] [∀ X, Preadditive (𝒞 X)] {pull : ∀ {X Y : 𝒱}, (X ⟶ Y) → 𝒞 Y ⥤ 𝒞 X}
  [∀ {X Y : 𝒱} (f : X ⟶ Y), (pull f).Monoidal] (κ : PullbackComp pull) {X Y W Z P : 𝒱} {p : Z ⟶ X}
  {q : Z ⟶ Y} {m : Z ⟶ W} {φ : P ⟶ Z} {p' : P ⟶ X} {q' : P ⟶ Y} {m' : P ⟶ W} (wp : φ ≫ p = p')
  (wq : φ ≫ q = q') (wm : φ ≫ m = m')

omit [∀ X, Preadditive (𝒞 X)] in
/-- Pullbacks along composites, with inverse isomorphisms. -/
@[reassoc]
theorem PullbackComp.naturality_inv {A A' : 𝒞 X} (a : A ⟶ A') :
    (pull p').map a ≫ (κ.iso wp A').inv = (κ.iso wp A).inv ≫ (pull φ).map ((pull p).map a) := by
  rw [Iso.eq_inv_comp, ← κ.naturality_assoc wp a, Iso.hom_inv_id, Category.comp_id]

variable {M₁ M₂ M₀ M : Type*} [Category* M₁] [Category* M₂] [Category* M₀] [Category* M]
  [Abelian M₁] [Abelian M₂] [Abelian M₀] [Abelian M] [HasExt.{w} M₁] [HasExt.{w} M₂] [HasExt.{w} M₀]
  [HasExt.{w} M] {Q₁ : ObjectProperty M₁} {Q₂ : ObjectProperty M₂} {Q₀ : ObjectProperty M₀}
  {Q : ObjectProperty M} {v₁ : ClassValues Q₁ (𝒞 X)} {v₂ : ClassValues Q₂ (𝒞 Y)}
  {v₀ : ClassValues Q₀ (𝒞 W)} {v : ClassValues Q (𝒞 Z)} {F : M₁ ⥤ M₂ ⥤ M}
  {hF : ∀ A B, Q₁ A → Q₂ B → Q ((F.obj A).obj B)} {K : M₀ ⥤ M} [K.Additive]
  [PreservesFiniteLimits K] [PreservesFiniteColimits K] {hK : ∀ A, Q₀ A → Q (K.obj A)}

/-- The pulled back values of a product. -/
def ClassProduct.pullIso (B : ClassProduct v₁ v₂ v hF (pull p) (pull q)) {r s t : ℤ}
    (h : r + s = t) : (v₁.obj r ⋙ pull p').prod (v₂.obj s ⋙ pull q') ⋙ tensor (𝒞 P) ≅
      (Functor.uncurry.obj (restrictBifunctor Q₁ Q₂ hF) ⋙ v.obj t) ⋙ pull φ :=
  NatIso.ofComponents (fun A => ((κ.iso wp _).symm ⊗ᵢ (κ.iso wq _).symm) ≪≫ μIso (pull φ) _ _ ≪≫
    (pull φ).mapIso ((B.iso h).symm.app A)) fun {A A'} f => by
      have e := (pull φ).congr_map ((B.iso h).inv.naturality f)
      simp only [Functor.map_comp, Functor.comp_map, tensor_map, Functor.prod_map] at e
      simp only [Iso.trans_hom, tensorIso_hom, Iso.symm_hom, Functor.mapIso_hom, μIso_hom,
        Iso.app_hom, Functor.comp_map, tensor_map, Functor.prod_map, Category.assoc]
      rw [tensorHom_comp_tensorHom_assoc, κ.naturality_inv, κ.naturality_inv,
        ← tensorHom_comp_tensorHom_assoc, μ_natural_assoc, e]

/-- The pulled back values of an inverse image. -/
def ClassLift.pullIso (C : ClassLift v₀ v hK (pull m)) (r : ℤ) :
    (restrictFunctor hK ⋙ v.obj r) ⋙ pull φ ≅ v₀.obj r ⋙ pull m' :=
  NatIso.ofComponents (fun A => (pull φ).mapIso ((C.iso r).app A) ≪≫ κ.iso wm _) fun {A A'} f => by
    have e := (pull φ).congr_map ((C.iso r).hom.naturality f)
    simp only [Functor.map_comp, Functor.comp_map] at e
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Functor.comp_map, Category.assoc,
      reassoc_of% e, κ.naturality]

/-- The pullback of the map of values of a class. -/
theorem pullMul_mul (B : ClassProduct v₁ v₂ v hF (pull p) (pull q)) (C : ClassLift v₀ v hK (pull m))
    {A₁ : Q₁.FullSubcategory} {A₂ : Q₂.FullSubcategory} {D : Q₀.FullSubcategory} {n : ℕ}
    {r s t t' : ℤ} (h : r + s = t) (ht : n + t = t')
    (x : Ext ((F.obj A₁.obj).obj A₂.obj) (K.obj D.obj) n) :
    κ.pullMul wp wq wm (B.mul C h ht x) = (B.pullIso κ wp wq h).hom.app (A₁, A₂) ≫
      (pull φ).map (v.map (X := ((restrictBifunctor Q₁ Q₂ hF).obj A₁).obj A₂)
        (Y := (restrictFunctor hK).obj D) ht x) ≫ (C.pullIso κ wm t').hom.app D := by
  simp [PullbackComp.pullMul, ClassProduct.mul, ClassProduct.pullIso, ClassLift.pullIso]

end Pull

end SatakeTheory
