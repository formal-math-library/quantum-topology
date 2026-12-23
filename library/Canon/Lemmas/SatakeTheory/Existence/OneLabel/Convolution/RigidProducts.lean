/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.SmoothExternalSystem
import Canon.Lemmas.LanglandsSatake.ExternalProduct.Pullback
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.PullbackEndomorphisms
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.ValuedProducts

/-!
# Natural endomorphisms of external products are constants

The inverse image to an irreducible smooth space of an external product of two quasi-coherent
D-modules is a tensor product of two inverse images, so its natural endomorphisms, as a functor of
both modules, are constants.  The same holds for inverse images of one module and for threefold
external products.

## Main results

* `SatakeTheory.hasScalarEndomorphisms_restrictPullback`
* `SatakeTheory.hasScalarEndomorphisms_pullbackProduct`
* `SatakeTheory.hasScalarEndomorphisms_tripleProduct`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits LanglandsSatake DerivedGeometry

namespace SatakeTheory

section

variable {A A₁ A₂ A₃ B B' : Type*} [Category* A] [Category* A₁] [Category* A₂] [Category* A₃]
  [Category* B] [Category* B'] {P₁ : ObjectProperty A₁} {P₂ : ObjectProperty A₂}
  {P₃ : ObjectProperty A₃} {R : ObjectProperty B} {R' : ObjectProperty B'}

/-- A functor of pairs on full subcategories, followed by another functor. -/
def restrictCurryCompIso {E : A₁ × A₂ ⥤ B}
    (hE : ∀ M N, P₁ M → P₂ N → R (((Functor.curry.obj E).obj M).obj N)) {G : B ⥤ B'} {F₁ : A₁ ⥤ B'}
    {F₂ : A₂ ⥤ B'} {T : B' × B' ⥤ B'} (e : E ⋙ G ≅ F₁.prod F₂ ⋙ T) :
    Functor.uncurry.obj (restrictBifunctor P₁ P₂ hE) ⋙ R.ι ⋙ G ≅
      (P₁.ι ⋙ F₁).prod (P₂.ι ⋙ F₂) ⋙ T :=
  NatIso.ofComponents (fun x => e.app (x.1.obj, x.2.obj)) fun {x y} f => by
    let p : (x.1.obj, x.2.obj) ⟶ (y.1.obj, x.2.obj) := (f.1.hom, 𝟙 _)
    let q : (y.1.obj, x.2.obj) ⟶ (y.1.obj, y.2.obj) := (𝟙 _, f.2.hom)
    let r : (x.1.obj, x.2.obj) ⟶ (y.1.obj, y.2.obj) := (f.1.hom, f.2.hom)
    have h : E.map p ≫ E.map q = E.map r := (E.map_comp p q).symm.trans
      (congrArg E.map (Prod.ext (Category.comp_id _) (Category.id_comp _)))
    exact (congrArg (fun g => G.map g ≫ _) h).trans (e.hom.naturality r)

/-- Products with values of functors to full subcategories. -/
def prodRestrictCurryIso (S : A ⥤ R.FullSubcategory) {F₁ : B ⥤ B'} {F₂ : A₃ ⥤ B'}
    {T : B' × B' ⥤ B'}
    (hE : ∀ M N, R M → P₃ N → R' (((Functor.curry.obj (F₁.prod F₂ ⋙ T)).obj M).obj N)) :
    (S.prod (𝟭 P₃.FullSubcategory) ⋙ Functor.uncurry.obj (restrictBifunctor R P₃ hE)) ⋙ R'.ι ≅
      (S ⋙ R.ι ⋙ F₁).prod (P₃.ι ⋙ F₂) ⋙ T :=
  Functor.isoWhiskerLeft (S.prod (𝟭 P₃.FullSubcategory))
    (restrictCurryCompIso hE (G := 𝟭 B') (F₁ := F₁) (F₂ := F₂) (T := T) (Functor.rightUnitor _))

variable {k : Type*} [CommRing k] [Preadditive B'] [Linear k B']

namespace HasScalarEndomorphisms

/-- Functors to a full subcategory. -/
theorem of_ι {T : A ⥤ R'.FullSubcategory} (h : HasScalarEndomorphisms k (T ⋙ R'.ι)) :
    HasScalarEndomorphisms k T := fun r => by
  obtain ⟨c, hc⟩ := h (Functor.whiskerRight r R'.ι)
  exact ⟨c, NatTrans.ext (funext fun a => R'.hom_ext (NatTrans.congr_app hc a))⟩

/-- Functors of pairs on full subcategories, followed by another functor. -/
theorem restrictBifunctor_comp {F : A₁ ⥤ A₂ ⥤ B} (hF : ∀ M N, P₁ M → P₂ N → R ((F.obj M).obj N))
    {G : B ⥤ B'} (hG : ∀ M, R M → R' (G.obj M)) {E : A₁ × A₂ ⥤ B} (hE : F = Functor.curry.obj E)
    {F₁ : A₁ ⥤ B'} {F₂ : A₂ ⥤ B'} {T : B' × B' ⥤ B'} (e : E ⋙ G ≅ F₁.prod F₂ ⋙ T)
    (h : HasScalarEndomorphisms k ((P₁.ι ⋙ F₁).prod (P₂.ι ⋙ F₂) ⋙ T)) :
    HasScalarEndomorphisms k
      (Functor.uncurry.obj (restrictBifunctor P₁ P₂ hF) ⋙ restrictFunctor hG) := by
  subst hE
  exact of_ι (h.of_iso (restrictCurryCompIso hF e).symm)

/-- Threefold products on full subcategories. -/
theorem restrictBifunctor_triple {F : A₁ ⥤ A₂ ⥤ B}
    (hF : ∀ M N, P₁ M → P₂ N → R ((F.obj M).obj N)) {G : B ⥤ A₃ ⥤ B'}
    (hG : ∀ M N, R M → P₃ N → R' ((G.obj M).obj N)) {E : A₁ × A₂ ⥤ B} (hE : F = Functor.curry.obj E)
    {F₀ : B ⥤ B'} {F₃ : A₃ ⥤ B'} {T : B' × B' ⥤ B'} (hT : G = Functor.curry.obj (F₀.prod F₃ ⋙ T))
    {F₁ : A₁ ⥤ B'} {F₂ : A₂ ⥤ B'} (e : E ⋙ F₀ ≅ F₁.prod F₂ ⋙ T)
    (h : HasScalarEndomorphisms k
      (((P₁.ι ⋙ F₁).prod (P₂.ι ⋙ F₂) ⋙ T).prod (P₃.ι ⋙ F₃) ⋙ T)) :
    HasScalarEndomorphisms k ((Functor.uncurry.obj (restrictBifunctor P₁ P₂ hF)).prod
      (𝟭 P₃.FullSubcategory) ⋙ Functor.uncurry.obj (restrictBifunctor R P₃ hG)) := by
  subst hE hT
  exact of_ι (h.of_iso (prodRestrictCurryIso _ hG ≪≫ Functor.isoWhiskerRight
    (NatIso.prod (restrictCurryCompIso hF e) (Iso.refl _)) T).symm)

end HasScalarEndomorphisms

end

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]

/-- Threefold external products of quasi-coherent modules on smooth schemes. The products are
variables here, so that nothing is unfolded in comparing two forms of them. -/
theorem hasScalarEndomorphisms_externalTriple {X Y Z S T : Over (Spec (CommRingCat.of k))}
    [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom] [Smooth S.hom] [Smooth T.hom]
    [X.left.IsSeparated] [Y.left.IsSeparated] [Z.left.IsSeparated] [IrreducibleSpace T.left]
    (hS : S = (X ⨯ Y)) (hT : T = (S ⨯ Z))
    {F : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Y) ⥤
        SheafOfModules.{u} (differentialOperatorSheaf S)} (hF : F ≍ externalProduct X Y)
    {G : SheafOfModules.{u} (differentialOperatorSheaf S) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Z) ⥤
        SheafOfModules.{u} (differentialOperatorSheaf T)} (hG : G ≍ externalProduct S Z)
    (hE : ∀ M N, isQuasicoherentDModule X M → isQuasicoherentDModule Y N →
      isQuasicoherentDModule S ((F.obj M).obj N))
    (hE' : ∀ M N, isQuasicoherentDModule S M → isQuasicoherentDModule Z N →
      isQuasicoherentDModule T ((G.obj M).obj N)) :
    HasScalarEndomorphisms k ((Functor.uncurry.obj (restrictBifunctor _ _ hE)).prod (𝟭 _) ⋙
      Functor.uncurry.obj (restrictBifunctor _ _ hE')) := by
  subst hS hT
  cases hF
  cases hG
  exact .restrictBifunctor_triple hE hE' rfl rfl (externalProductPullbackIso prod.fst)
    (((hasScalarEndomorphisms_modulePullback (prod.fst ≫ prod.fst)).tensorPullback
      (prod.fst ≫ prod.snd)).tensorPullback prod.snd)

variable {P Q R W : SmoothSpace k} [P.toOver.left.IsSeparated] [Q.toOver.left.IsSeparated]
  [R.toOver.left.IsSeparated]

/-- Inverse images of quasi-coherent modules. -/
theorem hasScalarEndomorphisms_restrictPullback [IrreducibleSpace W.toOver.left] (f : W ⟶ P)
    (hf : ∀ A, isQuasicoherentDModule P.toOver A →
      isQuasicoherentDModule W.toOver (((smoothPullbackSystem k).pull f).obj A)) :
    HasScalarEndomorphisms k (restrictFunctor hf) :=
  .of_ι (hasScalarEndomorphisms_modulePullback f.map)

/-- Inverse images of external products of quasi-coherent modules. -/
theorem hasScalarEndomorphisms_pullbackProduct [IrreducibleSpace W.toOver.left]
    (f : W ⟶ ((smoothExternalSystem k).tensor.obj P).obj Q)
    (hE : ∀ A B, isQuasicoherentDModule P.toOver A → isQuasicoherentDModule Q.toOver B →
      isQuasicoherentDModule (((smoothExternalSystem k).tensor.obj P).obj Q).toOver
        ((((smoothExternalSystem k).ext P Q).obj A).obj B))
    (hf : ∀ A, isQuasicoherentDModule (((smoothExternalSystem k).tensor.obj P).obj Q).toOver A →
      isQuasicoherentDModule W.toOver (((smoothPullbackSystem k).pull f).obj A)) :
    HasScalarEndomorphisms k
      (Functor.uncurry.obj (restrictBifunctor _ _ hE) ⋙ restrictFunctor hf) :=
  .restrictBifunctor_comp hE hf rfl
    (externalProductPullbackIso (X := P.toOver) (Y := Q.toOver) f.map)
    ((hasScalarEndomorphisms_modulePullback (f.map ≫ prod.fst)).tensorPullback (f.map ≫ prod.snd))

/-- The same on smooth spaces. -/
theorem hasScalarEndomorphisms_smoothTriple {S T : SmoothSpace k} [IrreducibleSpace T.toOver.left]
    (hS : S.toOver = (P.toOver ⨯ Q.toOver)) (hT : T.toOver = (S.toOver ⨯ R.toOver))
    {F : P.Modules ⥤ Q.Modules ⥤ S.Modules} (hF : F ≍ externalProduct P.toOver Q.toOver)
    {G : S.Modules ⥤ R.Modules ⥤ T.Modules} (hG : G ≍ externalProduct S.toOver R.toOver)
    (hE : ∀ A B, isQuasicoherentDModule P.toOver A → isQuasicoherentDModule Q.toOver B →
      isQuasicoherentDModule S.toOver ((F.obj A).obj B))
    (hE' : ∀ A C, isQuasicoherentDModule S.toOver A → isQuasicoherentDModule R.toOver C →
      isQuasicoherentDModule T.toOver ((G.obj A).obj C)) :
    HasScalarEndomorphisms k ((Functor.uncurry.obj (restrictBifunctor _ _ hE)).prod
      (𝟭 (isQuasicoherentDModule R.toOver).FullSubcategory) ⋙
        Functor.uncurry.obj (restrictBifunctor _ _ hE')) :=
  hasScalarEndomorphisms_externalTriple hS hT hF hG hE hE'

/-- Threefold external products of quasi-coherent modules. -/
theorem hasScalarEndomorphisms_tripleProduct
    [IrreducibleSpace (((smoothExternalSystem k).tensor.obj
      (((smoothExternalSystem k).tensor.obj P).obj Q)).obj R).toOver.left]
    (hE : ∀ A B, isQuasicoherentDModule P.toOver A → isQuasicoherentDModule Q.toOver B →
      isQuasicoherentDModule (((smoothExternalSystem k).tensor.obj P).obj Q).toOver
        ((((smoothExternalSystem k).ext P Q).obj A).obj B))
    (hE' : ∀ A C, isQuasicoherentDModule (((smoothExternalSystem k).tensor.obj P).obj Q).toOver A →
      isQuasicoherentDModule R.toOver C →
      isQuasicoherentDModule (((smoothExternalSystem k).tensor.obj
        (((smoothExternalSystem k).tensor.obj P).obj Q)).obj R).toOver
        ((((smoothExternalSystem k).ext _ R).obj A).obj C)) :
    HasScalarEndomorphisms k
      ((Functor.uncurry.obj (restrictBifunctor _ _ hE)).prod (𝟭 (isQuasicoherentDModule
        R.toOver).FullSubcategory) ⋙ Functor.uncurry.obj (restrictBifunctor _ _ hE')) :=
  hasScalarEndomorphisms_smoothTriple (S := ((smoothExternalSystem k).tensor.obj P).obj Q)
    (T := ((smoothExternalSystem k).tensor.obj
      (((smoothExternalSystem k).tensor.obj P).obj Q)).obj R) rfl rfl
    (F := (smoothExternalSystem k).ext P Q) HEq.rfl (G := (smoothExternalSystem k).ext _ R) HEq.rfl
    hE hE'

end SatakeTheory
