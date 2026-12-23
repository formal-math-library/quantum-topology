import Canon.Lemmas.CategoryTheory.FiberedCategory.SegalActionSpan

/-!
# Actions on arrows out of images

A word acts on an arrow `F V ⟶ M` out of the image of an object under a functor that commutes with
actions.  The result is compatible with morphisms of words and with products of words.

See more: Lurie, *Higher algebra*, Section 4.2.1.

## Main definitions and results

* `SatakeTheory.actHom`: the action on an arrow.
* `SatakeTheory.WordProduct`: a word as the product of two others.
* `SatakeTheory.WordProduct.map_iso_comp`: the action of a product.
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Functor Category SegalAction

noncomputable section

namespace SatakeTheory

variable {𝒟 : Type u₁} [Category.{v₁} 𝒟] {𝒜 : Type u₂} [Category.{v₂} 𝒜]
  {𝒳 : Type u₃} [Category.{v₃} 𝒳] {𝒩 : Type u₄} [Category.{v₄} 𝒩]
  {q : 𝒜 ⥤ 𝒟} {r : 𝒳 ⥤ 𝒜} {r' : 𝒩 ⥤ 𝒜} {o : 𝒟} {T : ∀ ⦃d : 𝒟⦄, (d ⟶ o) → Prop}

/-- A word as the product of two others: both are parts of a third word that maps to it. -/
structure WordProduct (W W₁ W₂ : Word q o T) where
  /-- The word with both parts. -/
  pair : Word q o T
  /-- Its parts. -/
  cut : Cut pair W₁ W₂
  /-- The map to the product. -/
  toProduct : pair ⟶ W
  cocartesian : q.IsStronglyCocartesian (q.map toProduct.hom) toProduct.hom

section

variable (hr : IsTensored q r o T) {W W₁ W₂ W' W₂' : Word q o T}

/-- The product of two words acts as the second word followed by the first. -/
def WordProduct.iso (P : WordProduct W W₁ W₂) (m : (r ⋙ q).Fiber o) :
    hr.valueFiber W m ≅ hr.valueFiber W₁ (hr.valueFiber W₂ m) :=
  (@asIso _ _ _ _ (valueMap hr P.toProduct (𝟙 m))
    (isIso_valueMap hr P.toProduct P.cocartesian m)).symm ≪≫
      @asIso _ _ _ _ (split hr P.cut m) (isIso_split hr P.cut m)

@[reassoc]
theorem WordProduct.valueMap_comp_iso (P : WordProduct W W₁ W₂) (m : (r ⋙ q).Fiber o) :
    valueMap hr P.toProduct (𝟙 m) ≫ (P.iso hr m).hom = split hr P.cut m :=
  have := isIso_valueMap hr P.toProduct P.cocartesian m
  IsIso.hom_inv_id_assoc (valueMap hr P.toProduct (𝟙 m)) _

/-- The comparison is natural in the second word. -/
@[reassoc]
theorem WordProduct.iso_naturality (P : WordProduct W W₁ W₂) (P' : WordProduct W' W₁ W₂')
    (f : P.pair ⟶ P'.pair) (g : W ⟶ W') (h : W₂ ⟶ W₂')
    (hg : P.toProduct ≫ g = f ≫ P'.toProduct) (hl : P.cut.left = f.hom ≫ P'.cut.left)
    (hh : P.cut.right ≫ h.hom = f.hom ≫ P'.cut.right) {m n : (r ⋙ q).Fiber o} (x : m ⟶ n) :
    valueMap hr g x ≫ (P'.iso hr n).hom =
      (P.iso hr m).hom ≫ valueMap hr (𝟙 W₁) (valueMap hr h x) := by
  have := isIso_valueMap hr P.toProduct P.cocartesian m
  have key : valueMap hr P.toProduct (𝟙 m) ≫ valueMap hr g x =
      valueMap hr f x ≫ valueMap hr P'.toProduct (𝟙 n) := by
    rw [valueMap_comp, valueMap_comp, hg, id_comp, comp_id]
  rw [← cancel_epi (valueMap hr P.toProduct (𝟙 m)), P.valueMap_comp_iso_assoc, reassoc_of% key,
    P'.valueMap_comp_iso]
  exact valueMap_comp_split hr P.cut P'.cut f (𝟙 W₁) h ((comp_id _).trans hl) hh x

end

variable (F : LinearHom q r r') (hr : IsTensored q r o T) (hr' : IsTensored q r' o T)
  {V V' : (r ⋙ q).Fiber o} {M M' : (r' ⋙ q).Fiber o}

/-- The action of a word on an arrow out of an image. -/
def actHom (W : Word q o T) (e : F.fibreFunctor.obj V ⟶ M) :
    F.fibreFunctor.obj (hr.valueFiber W V) ⟶ hr'.valueFiber W M :=
  F.comp hr hr' W V ≫ valueMap hr' (𝟙 W) e

/-- The action on arrows is natural in their sources. -/
@[reassoc]
theorem map_valueMap_comp_actHom (W : Word q o T) (v : V ⟶ V') (e : F.fibreFunctor.obj V' ⟶ M) :
    F.fibreFunctor.map (valueMap hr (𝟙 W) v) ≫ actHom F hr hr' W e =
      actHom F hr hr' W (F.fibreFunctor.map v ≫ e) := by
  rw [actHom, actHom, reassoc_of% F.map_valueMap_comp hr hr' (𝟙 W) v, valueMap_map_comp]

/-- The action on arrows is natural in their targets. -/
theorem actHom_comp (W : Word q o T) (e : F.fibreFunctor.obj V ⟶ M) (g : M ⟶ M') :
    actHom F hr hr' W (e ≫ g) = actHom F hr hr' W e ≫ valueMap hr' (𝟙 W) g := by
  rw [actHom, actHom, valueMap_map_comp, assoc]

/-- The action on arrows is natural in the word. -/
@[reassoc]
theorem map_word_comp_actHom {W W' : Word q o T} (h : W ⟶ W') (e : F.fibreFunctor.obj V ⟶ M) :
    F.fibreFunctor.map (valueMap hr h (𝟙 V)) ≫ actHom F hr hr' W' e =
      actHom F hr hr' W e ≫ valueMap hr' h (𝟙 M) := by
  rw [actHom, actHom, reassoc_of% F.map_valueMap_comp hr hr' h (𝟙 V), valueMap_comp, assoc,
    valueMap_comp]
  simp

/-- The action on arrows respects cuts. -/
theorem map_split_comp_actHom {W L R : Word q o T} (c : Cut W L R) (e : F.fibreFunctor.obj V ⟶ M) :
    F.fibreFunctor.map (split hr c V) ≫ actHom F hr hr' L (actHom F hr hr' R e) =
      actHom F hr hr' W e ≫ split hr' c M := by
  rw [actHom, actHom, actHom, valueMap_map_comp, reassoc_of% F.map_split_comp hr hr' c V, assoc,
    valueMap_comp_split hr' c c (𝟙 W) (𝟙 L) (𝟙 R) ((comp_id _).trans (id_comp _).symm)
      ((comp_id _).trans (id_comp _).symm)]

/-- **The product of two words** acts on arrows as both in turn. -/
theorem WordProduct.map_iso_comp {W W₁ W₂ : Word q o T} (P : WordProduct W W₁ W₂)
    (e : F.fibreFunctor.obj V ⟶ M) :
    F.fibreFunctor.map (P.iso hr V).hom ≫ actHom F hr hr' W₁ (actHom F hr hr' W₂ e) =
      actHom F hr hr' W e ≫ (P.iso hr' M).hom := by
  have := isIso_valueMap hr P.toProduct P.cocartesian V
  rw [← cancel_epi (F.fibreFunctor.map (valueMap hr P.toProduct (𝟙 V))), ← Functor.map_comp_assoc,
    P.valueMap_comp_iso, map_split_comp_actHom, map_word_comp_actHom_assoc, P.valueMap_comp_iso]

end SatakeTheory
