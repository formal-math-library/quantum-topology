/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.ExtAction
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.DerivedClasses
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.ValuedProducts

/-!
# Values from derived categories

Let an abelian full subcategory of an abelian category have the same classes between its objects.  A
full and faithful functor on its derived category then gives values of its objects and of the
classes between them.  Exact functors and products that are compatible with the functors on the
derived categories are compatible with the values.

## Main definitions

* `SatakeTheory.HasSameClasses`: the condition on the subcategory.
* `SatakeTheory.ClassValues.ofDerived`: the values.
* `SatakeTheory.ClassLift.ofDerived`: exact functors.
* `SatakeTheory.HasProductValues`: products of complexes with tensor products as values.

## Main results

* `SatakeTheory.exists_classProduct_isLeft`, `SatakeTheory.exists_classProduct_isRight`: products.
-/

noncomputable section

universe w w' t w₁ w₂ w₃ t₁ t₂

open CategoryTheory Limits Abelian HomologicalComplex MonoidalCategory
open ComplexShape (up)
open DerivedCategory (singleFunctor)

attribute [local instance 0] Preadditive.fullSubcategory
  ObjectProperty.instHasZeroMorphismsFullSubcategory

namespace SatakeTheory

/-- A map under two functors that agree, with maps of the values. -/
theorem map_map_eq_of_square {C D H K : Type*} [Category* C] [Category* D] [Category* H]
    [Category* K] {T : C ⥤ D} {E' : D ⥤ K} {E : C ⥤ H} {G : H ⥤ K} (i : T ⋙ E' ≅ E ⋙ G) {a b : C}
    {c : a ⟶ b} {a' b' : D} (σ : T.obj a ≅ a') (τ : T.obj b ≅ b') {c' : a' ⟶ b'}
    (e : T.map c ≫ τ.hom = σ.hom ≫ c') : G.map (E.map c) =
      (i.inv.app a ≫ E'.map σ.hom) ≫ E'.map c' ≫ E'.map τ.inv ≫ i.hom.app b := by
  have e' : E'.map σ.hom ≫ E'.map c' = E'.map (T.map c) ≫ E'.map τ.hom := by
    rw [← E'.map_comp, ← e, E'.map_comp]
  have e'' : E'.map τ.hom ≫ E'.map τ.inv = 𝟙 _ := by
    rw [← E'.map_comp, τ.hom_inv_id, E'.map_id]
  rw [Category.assoc, reassoc_of% e', reassoc_of% e'']
  exact (Iso.eq_inv_comp (i.app a)).2 (i.hom.naturality c).symm

section Exact

variable {M M' : Type*} [Category* M] [Category* M'] [Abelian M] [Abelian M']
  {Q : ObjectProperty M} {Q' : ObjectProperty M'} [Abelian Q.FullSubcategory]
  [Abelian Q'.FullSubcategory] {F : M ⥤ M'} (hF : ∀ A, Q A → Q' (F.obj A))

/-- Functors between full subcategories are additive. -/
instance additive_restrictFunctor [Q.ι.Additive] [Q'.ι.Additive] [F.Additive] :
    (restrictFunctor hF).Additive where
  map_add {X Y f g} := Q'.ι.map_injective <| by
    have h : F.map (Q.ι.map (f + g)) = F.map (Q.ι.map f) + F.map (Q.ι.map g) := by
      rw [Q.ι.map_add, F.map_add]
    exact h.trans (Q'.ι.map_add (f := (restrictFunctor hF).map f)).symm

omit [Abelian M] [Abelian M'] [Abelian Q.FullSubcategory] [Abelian Q'.FullSubcategory] in
/-- Exact functors between full subcategories are left exact. -/
instance preservesFiniteLimits_restrictFunctor [PreservesFiniteLimits Q.ι]
    [PreservesFiniteLimits F] : PreservesFiniteLimits (restrictFunctor hF) :=
  ⟨fun J _ _ =>
    have : PreservesLimitsOfShape J (restrictFunctor hF ⋙ Q'.ι) :=
      inferInstanceAs (PreservesLimitsOfShape J (Q.ι ⋙ F))
    preservesLimitsOfShape_of_reflects_of_preserves _ Q'.ι⟩

omit [Abelian M] [Abelian M'] [Abelian Q.FullSubcategory] [Abelian Q'.FullSubcategory] in
/-- Exact functors between full subcategories are right exact. -/
instance preservesFiniteColimits_restrictFunctor [PreservesFiniteColimits Q.ι]
    [PreservesFiniteColimits F] : PreservesFiniteColimits (restrictFunctor hF) :=
  ⟨fun J _ _ =>
    have : PreservesColimitsOfShape J (restrictFunctor hF ⋙ Q'.ι) :=
      inferInstanceAs (PreservesColimitsOfShape J (Q.ι ⋙ F))
    preservesColimitsOfShape_of_reflects_of_preserves _ Q'.ι⟩

end Exact

section Values

/-- Sums of classes. -/
theorem classMap_add {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory.{t} A]
    [HasExt.{w} A] {X Y : A} {n : ℕ} (x y : Ext X Y n) {r s : ℤ} (h : n + r = s) :
    classMap (x + y) h = classMap x h + classMap y h := by
  simp only [classMap, shiftedMap, Ext.add_hom]
  rw [Functor.map_add, Preadditive.add_comp]

variable {M : Type*} [Category* M] [Abelian M] [HasExt.{w} M] {Q : ObjectProperty M}
  [Abelian Q.FullSubcategory] [Q.ι.Additive] [PreservesFiniteLimits Q.ι]
  [PreservesFiniteColimits Q.ι]

variable (Q) in
/-- The classes between objects with a property are those in the full subcategory of these
objects. -/
structure HasSameClasses : Prop where
  /-- They are the same. -/
  bijective [HasExt.{w'} Q.FullSubcategory] (X Y : Q.FullSubcategory) (n : ℕ) :
    Function.Bijective (Q.ι.mapExtAddHom X Y n)

variable [HasExt.{w'} Q.FullSubcategory]

namespace HasSameClasses

variable (hQ : HasSameClasses.{w, w'} Q) {X Y Z : Q.FullSubcategory} {n m l : ℕ}

/-- A class as one in the full subcategory. -/
def lift : Ext X.obj Y.obj n ≃+ Ext X Y n :=
  (AddEquiv.ofBijective (Q.ι.mapExtAddHom X Y n) (hQ.bijective X Y n)).symm

/-- It is the class in the category. -/
theorem mapExactFunctor_lift (x : Ext X.obj Y.obj n) : (hQ.lift x).mapExactFunctor Q.ι = x :=
  (AddEquiv.ofBijective (Q.ι.mapExtAddHom X Y n) (hQ.bijective X Y n)).apply_symm_apply x

/-- Classes in the full subcategory are known by their images. -/
theorem eq_lift {x : Ext X.obj Y.obj n} {y : Ext X Y n} (h : y.mapExactFunctor Q.ι = x) :
    y = hQ.lift x :=
  (hQ.bijective X Y n).1 (h.trans (hQ.mapExactFunctor_lift x).symm)

/-- Composites of classes. -/
theorem lift_comp (x : Ext X.obj Y.obj n) (y : Ext Y.obj Z.obj m) (h : n + m = l) :
    hQ.lift (x.comp y h) = (hQ.lift x).comp (hQ.lift y) h :=
  (hQ.eq_lift ((Ext.mapExactFunctor_comp Q.ι _ _ h).trans (congrArg₂ (fun x y => Ext.comp x y h)
    (hQ.mapExactFunctor_lift x) (hQ.mapExactFunctor_lift y)))).symm

/-- Classes of degree zero. -/
theorem lift_mk₀ (f : X ⟶ Y) : hQ.lift (Ext.mk₀ f.hom) = Ext.mk₀ f :=
  (hQ.eq_lift (Ext.mapExactFunctor_mk₀ Q.ι f)).symm

end HasSameClasses

variable [HasDerivedCategory.{t} Q.FullSubcategory] {H : Type*} [Category* H] [Preadditive H]

/-- Values of objects and classes from a functor on the derived category. -/
def ClassValues.ofDerived (hQ : HasSameClasses.{w, w'} Q)
    (E : DerivedCategory Q.FullSubcategory ⥤ H) [E.Full] [E.Faithful] [E.Additive] :
    ClassValues Q H where
  obj r := singleFunctor _ 0 ⋙ shiftFunctor _ r ⋙ E
  map h := AddMonoidHom.mk' (fun x => E.map (classMap (hQ.lift x) h)) fun x y => by
    rw [map_add, classMap_add, Functor.map_add]
  map_comp x y h _ _ _ hr hs ht := (congrArg E.map ((congrArg (classMap · ht)
    (hQ.lift_comp x y h)).trans (classMap_comp _ _ h hr hs ht))).trans (E.map_comp _ _)
  map_mk₀ f _ h := congrArg E.map ((congrArg (classMap · h) (hQ.lift_mk₀ f)).trans
    (classMap_mk₀ f h))
  bijective_map h := (Functor.FullyFaithful.ofFullyFaithful E).homEquiv.bijective.comp
    ((bijective_classMap _ _ _ h).comp hQ.lift.bijective)

end Values

section Lift

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory.{t} A] [HasDerivedCategory.{t₁} B] [HasExt.{w} A] [HasExt.{w₁} B] (F : A ⥤ B)
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

omit [HasExt.{w} A] [HasExt.{w₁} B] in
/-- The values of an exact functor on shifts of objects. -/
def exactShiftedIso (r : ℤ) : singleFunctor A 0 ⋙ shiftFunctor _ r ⋙ F.mapDerivedCategory ≅
    F ⋙ singleFunctor B 0 ⋙ shiftFunctor _ r :=
  Functor.isoWhiskerLeft (singleFunctor A 0) (F.mapDerivedCategory.commShiftIso r) ≪≫
    Functor.isoWhiskerRight (F.mapDerivedCategorySingleFunctor 0) (shiftFunctor _ r)

/-- Exact functors carry classes to classes. -/
theorem mapDerivedCategory_classMap_comp {X Y : A} {n : ℕ} (x : Ext X Y n) {r s : ℤ}
    (h : n + r = s) :
    F.mapDerivedCategory.map (classMap x h) ≫ (exactShiftedIso F s).hom.app Y =
      (exactShiftedIso F r).hom.app X ≫ classMap (x.mapExactFunctor F) h := by
  let σ (X : A) := (F.mapDerivedCategorySingleFunctor 0).hom.app X
  have e₁ : σ X ≫ (x.mapExactFunctor F).hom = x.hom.map F.mapDerivedCategory ≫ (σ Y)⟦(n : ℤ)⟧' := by
    rw [Ext.mapExactFunctor_hom]
    exact Iso.hom_inv_id_app_assoc _ _ _
  have e₂ : shiftedMap (x.hom.map F.mapDerivedCategory) h ≫ (σ Y)⟦s⟧' =
      (σ X)⟦r⟧' ≫ classMap (x.mapExactFunctor F) h := by
    rw [shiftedMap_comp_map, classMap, map_shiftedMap_comp, e₁]
  exact (CommSq.vert_comp ⟨map_shiftedMap F.mapDerivedCategory x.hom h⟩ ⟨e₂⟩).w

variable {M M' H H' : Type*} [Category* M] [Category* M'] [Category* H] [Category* H'] [Abelian M]
  [Abelian M'] [HasExt.{w} M] [HasExt.{w} M'] [Preadditive H] [Preadditive H']
  {Q : ObjectProperty M} {Q' : ObjectProperty M'}
  [Abelian Q.FullSubcategory] [HasExt.{w₁} Q.FullSubcategory] [EnoughInjectives Q.FullSubcategory]
  [Q.ι.Additive] [PreservesFiniteLimits Q.ι] [PreservesFiniteColimits Q.ι]
  [Abelian Q'.FullSubcategory] [HasExt.{w₂} Q'.FullSubcategory] [Q'.ι.Additive]
  [PreservesFiniteLimits Q'.ι] [PreservesFiniteColimits Q'.ι] (hQ : HasSameClasses.{w, w₁} Q)
  (hQ' : HasSameClasses.{w, w₂} Q')
  {F : M ⥤ M'} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (hF : ∀ A, Q A → Q' (F.obj A))

/-- Images of classes under an exact functor between full subcategories. -/
theorem HasSameClasses.lift_mapExactFunctor {X Y : Q.FullSubcategory} {n : ℕ}
    (x : Ext X.obj Y.obj n) : hQ'.lift (X := (restrictFunctor hF).obj X)
      (Y := (restrictFunctor hF).obj Y) (x.mapExactFunctor F) =
        (hQ.lift x).mapExactFunctor (restrictFunctor hF) := by
  refine (hQ'.eq_lift ?_).symm
  have h := LanglandsSatake.ExtAction.mapExactFunctor_square (restrictFunctor hF) Q'.ι Q.ι F
    (𝟙 (Q.ι ⋙ F)) (hQ.lift x)
  refine (Ext.comp_mk₀_id _).symm.trans (h.trans ((Ext.mk₀_id_comp _).trans ?_))
  exact congrArg _ (hQ.mapExactFunctor_lift x)

variable [HasDerivedCategory.{t} Q.FullSubcategory] [HasDerivedCategory.{t₁} Q'.FullSubcategory]
  {E : DerivedCategory Q.FullSubcategory ⥤ H} [E.Full] [E.Faithful] [E.Additive]
  {E' : DerivedCategory Q'.FullSubcategory ⥤ H'} [E'.Full] [E'.Faithful] [E'.Additive] {G : H ⥤ H'}

/-- An exact functor that is compatible with functors on derived categories is compatible with
values. -/
def ClassLift.ofDerived (i : (restrictFunctor hF).mapDerivedCategory ⋙ E' ≅ E ⋙ G) :
    ClassLift (.ofDerived hQ E) (.ofDerived hQ' E') hF G where
  iso r := Functor.isoWhiskerRight (exactShiftedIso (restrictFunctor hF) r).symm E' ≪≫
    Functor.isoWhiskerLeft (singleFunctor _ 0 ⋙ shiftFunctor _ r) i
  map_map {A B _} x r s h := map_map_eq_of_square i
    ((exactShiftedIso (restrictFunctor hF) r).app A)
    ((exactShiftedIso (restrictFunctor hF) s).app B) ((mapDerivedCategory_classMap_comp
      (restrictFunctor hF) (hQ.lift x) h).trans
        (congrArg (_ ≫ classMap · h) (hQ.lift_mapExactFunctor hQ' hF x).symm))

end Lift

section Product

variable {C₁ C₂ D H₁ H₂ H : Type*} [Category* C₁] [Category* C₂] [Category* D] [Category* H₁]
  [Category* H₂] [Category* H] [MonoidalCategory H] [Abelian C₁] [Abelian C₂] [Abelian D]
  [HasDerivedCategory.{t₁} C₁] [HasDerivedCategory.{t₂} C₂] [HasDerivedCategory.{t} D]

/-- A functor of two variables passes to derived categories, and functors on them carry it to tensor
products. -/
def HasProductValues (F : C₁ ⥤ C₂ ⥤ D) (E₁ : DerivedCategory C₁ ⥤ H₁)
    (E₂ : DerivedCategory C₂ ⥤ H₂) (E : DerivedCategory D ⥤ H) (G₁ : H₁ ⥤ H) (G₂ : H₂ ⥤ H) : Prop :=
  ∃ (_ : F.Additive) (_ : ∀ X, (F.obj X).Additive)
    (_ : ∀ K : HomologicalComplex₂ D (up ℤ) (up ℤ), K.HasTotal (up ℤ))
    (hF : ((quasiIso C₁ (up ℤ)).prod (quasiIso C₂ (up ℤ))).IsInvertedBy
      (totalPairs F ⋙ DerivedCategory.Q)),
    Nonempty (derivedPairs F hF ⋙ E ≅ (E₁ ⋙ G₁).prod (E₂ ⋙ G₂) ⋙ tensor H)

end Product

section Product

variable {M₁ M₂ M H₁ H₂ H : Type*} [Category* M₁] [Category* M₂] [Category* M] [Category* H₁]
  [Category* H₂] [Category* H] [Abelian M₁] [Abelian M₂] [Abelian M] {Q₁ : ObjectProperty M₁}
  {Q₂ : ObjectProperty M₂} {Q : ObjectProperty M} [Abelian Q₁.FullSubcategory] [Q₁.ι.Additive]
  [Abelian Q₂.FullSubcategory] [Q₂.ι.Additive] [Abelian Q.FullSubcategory] [Q.ι.Additive]
  {F : M₁ ⥤ M₂ ⥤ M} (hF : ∀ A B, Q₁ A → Q₂ B → Q ((F.obj A).obj B))
  [HasExt.{w} M₁] [HasExt.{w} M₂] [HasExt.{w} M] [Preadditive H₁] [Preadditive H₂]
  [Preadditive H] [MonoidalCategory H] [HasExt.{w₁} Q₁.FullSubcategory]
  [PreservesFiniteLimits Q₁.ι] [PreservesFiniteColimits Q₁.ι] [HasExt.{w₂} Q₂.FullSubcategory]
  [PreservesFiniteLimits Q₂.ι] [PreservesFiniteColimits Q₂.ι] [HasExt.{w₃} Q.FullSubcategory]
  [PreservesFiniteLimits Q.ι] [PreservesFiniteColimits Q.ι] (hQ₁ : HasSameClasses.{w, w₁} Q₁)
  (hQ₂ : HasSameClasses.{w, w₂} Q₂) (hQ : HasSameClasses.{w, w₃} Q)
  [HasDerivedCategory.{t₁} Q₁.FullSubcategory] [HasDerivedCategory.{t₂} Q₂.FullSubcategory]
  [HasDerivedCategory.{t} Q.FullSubcategory]
  {E₁ : DerivedCategory Q₁.FullSubcategory ⥤ H₁} [E₁.Full] [E₁.Faithful] [E₁.Additive]
  {E₂ : DerivedCategory Q₂.FullSubcategory ⥤ H₂} [E₂.Full] [E₂.Faithful] [E₂.Additive]
  {E : DerivedCategory Q.FullSubcategory ⥤ H} [E.Full] [E.Faithful] [E.Additive] {G₁ : H₁ ⥤ H}
  {G₂ : H₂ ⥤ H} (h : HasProductValues (restrictBifunctor Q₁ Q₂ hF) E₁ E₂ E G₁ G₂)

include h

/-- **Products of complexes with products of values** give products of values of objects, compatible
with classes on the left. -/
theorem exists_classProduct_isLeft [EnoughInjectives Q₁.FullSubcategory]
    [∀ B, (F.flip.obj B).Additive] [∀ B, PreservesFiniteLimits (F.flip.obj B)]
    [∀ B, PreservesFiniteColimits (F.flip.obj B)] :
    ∃ B : ClassProduct (.ofDerived hQ₁ E₁) (.ofDerived hQ₂ E₂) (.ofDerived hQ E) hF G₁ G₂,
      B.IsLeft := by
  obtain ⟨_, _, _, hq, ⟨j⟩⟩ := h
  have h₀ (N : Q₂.FullSubcategory) (A) (hA : Q₁ A) : Q ((F.flip.obj N.obj).obj A) :=
    hF _ _ hA N.property
  have a₁ (N) : ((restrictBifunctor Q₁ Q₂ hF).flip.obj N).Additive :=
    additive_restrictFunctor (h₀ N)
  have a₂ (N) : PreservesFiniteLimits ((restrictBifunctor Q₁ Q₂ hF).flip.obj N) :=
    preservesFiniteLimits_restrictFunctor (h₀ N)
  have a₃ (N) : PreservesFiniteColimits ((restrictBifunctor Q₁ Q₂ hF).flip.obj N) :=
    preservesFiniteColimits_restrictFunctor (h₀ N)
  obtain ⟨β, hβ⟩ := exists_derivedPairs_iso_left (restrictBifunctor Q₁ Q₂ hF) hq
  refine ⟨⟨fun {r s t} h => Functor.isoWhiskerRight (β h).symm E ≪≫ Functor.isoWhiskerLeft
    ((singleFunctor Q₁.FullSubcategory 0 ⋙ shiftFunctor _ r).prod
      (singleFunctor Q₂.FullSubcategory 0 ⋙ shiftFunctor _ s)) j⟩, ?_⟩
  intro X Y n x N r r' s t t' h h' hr ht
  have h₁ := map_map_eq_of_square j ((β h).app (X, N)) ((β h').app (Y, N))
    (hβ (hQ₁.lift x) N h h' hr ht)
  have h₂ : (E₂ ⋙ G₂).map (𝟙 (((singleFunctor Q₂.FullSubcategory 0).obj N)⟦s⟧)) = 𝟙 _ :=
    (E₂ ⋙ G₂).map_id _
  have h₃ := hQ₁.lift_mapExactFunctor hQ (h₀ N) x
  refine (tensorHom_id _ _).symm.trans ((congrArg (_ ⊗ₘ ·) h₂.symm).trans (h₁.trans ?_))
  exact congrArg (fun z => _ ≫ E.map (classMap z ht) ≫ _) h₃.symm

/-- **Products of complexes with products of values** give products of values of objects, compatible
with classes on the right. -/
theorem exists_classProduct_isRight [EnoughInjectives Q₂.FullSubcategory]
    [∀ A, (F.obj A).Additive] [∀ A, PreservesFiniteLimits (F.obj A)]
    [∀ A, PreservesFiniteColimits (F.obj A)] :
    ∃ B : ClassProduct (.ofDerived hQ₁ E₁) (.ofDerived hQ₂ E₂) (.ofDerived hQ E) hF G₁ G₂,
      B.IsRight := by
  obtain ⟨_, _, _, hq, ⟨j⟩⟩ := h
  have h₀ (X : Q₁.FullSubcategory) (B) (hB : Q₂ B) : Q ((F.obj X.obj).obj B) :=
    hF _ _ X.property hB
  have a₂ (X) : PreservesFiniteLimits ((restrictBifunctor Q₁ Q₂ hF).obj X) :=
    preservesFiniteLimits_restrictFunctor (h₀ X)
  have a₃ (X) : PreservesFiniteColimits ((restrictBifunctor Q₁ Q₂ hF).obj X) :=
    preservesFiniteColimits_restrictFunctor (h₀ X)
  obtain ⟨β, hβ⟩ := exists_derivedPairs_iso_right (restrictBifunctor Q₁ Q₂ hF) hq
  refine ⟨⟨fun {r s t} h => Functor.isoWhiskerRight (β h).symm E ≪≫ Functor.isoWhiskerLeft
    ((singleFunctor Q₁.FullSubcategory 0 ⋙ shiftFunctor _ r).prod
      (singleFunctor Q₂.FullSubcategory 0 ⋙ shiftFunctor _ s)) j⟩, ?_⟩
  intro X N N' n x r s s' t t' h h' hs ht
  have h₁ := map_map_eq_of_square j ((β h).app (X, N)) ((β h').app (X, N'))
    (hβ X (hQ₂.lift x) h h' hs ht)
  have h₂ : (E₁ ⋙ G₁).map (𝟙 (((singleFunctor Q₁.FullSubcategory 0).obj X)⟦r⟧)) = 𝟙 _ :=
    (E₁ ⋙ G₁).map_id _
  have h₃ := hQ₂.lift_mapExactFunctor hQ (h₀ X) x
  refine (id_tensorHom _ _).symm.trans ((congrArg (· ⊗ₘ _) h₂.symm).trans (h₁.trans ?_))
  exact congrArg (fun z => _ ≫ E.map (classMap z ht) ≫ _) h₃.symm

end Product

end SatakeTheory
