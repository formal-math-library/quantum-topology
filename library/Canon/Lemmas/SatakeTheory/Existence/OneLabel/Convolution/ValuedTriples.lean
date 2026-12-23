/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.ValuedProducts

/-!
# Pullbacks of products of three values

Maps between products of three pulled back values that belong to classes are again of this kind
after a further pullback.

## Main results

* `SatakeTheory.exists_pullTriple`
-/

noncomputable section

universe w v₂ u₂

open CategoryTheory Limits Abelian MonoidalCategory Functor.LaxMonoidal Functor.Monoidal

namespace SatakeTheory

variable {𝒱 : Type*} [Category* 𝒱] {𝒞 : 𝒱 → Type u₂} [∀ X, Category.{v₂} (𝒞 X)]
  [∀ X, MonoidalCategory (𝒞 X)] {pull : ∀ {X Y : 𝒱}, (X ⟶ Y) → 𝒞 Y ⥤ 𝒞 X}
  [∀ {X Y : 𝒱} (f : X ⟶ Y), (pull f).Monoidal] (κ : PullbackComp pull) {X X' Y₁ Y₂ Y₃ W : 𝒱}
  {φ : X' ⟶ X} {f₁ : X ⟶ Y₁} {f₂ : X ⟶ Y₂} {f₃ : X ⟶ Y₃} {g₁ : X' ⟶ Y₁} {g₂ : X' ⟶ Y₂}
  {g₃ : X' ⟶ Y₃} {h : X ⟶ W} {h' : X' ⟶ W} (w₁ : φ ≫ f₁ = g₁) (w₂ : φ ≫ f₂ = g₂) (w₃ : φ ≫ f₃ = g₃)
  (w : φ ≫ h = h') {A₁ A₂ A₃ : Type*} [Category* A₁] [Category* A₂] [Category* A₃]

/-- The pulled back products of three values. -/
def PullbackComp.tripleIso (F₁ : A₁ ⥤ 𝒞 Y₁) (F₂ : A₂ ⥤ 𝒞 Y₂) (F₃ : A₃ ⥤ 𝒞 Y₃) :
    ((F₁ ⋙ pull g₁).prod (F₂ ⋙ pull g₂) ⋙ tensor _).prod (F₃ ⋙ pull g₃) ⋙ tensor _ ≅
      (((F₁ ⋙ pull f₁).prod (F₂ ⋙ pull f₂) ⋙ tensor _).prod (F₃ ⋙ pull f₃) ⋙ tensor _) ⋙ pull φ :=
  NatIso.ofComponents (fun A => (((κ.iso w₁ (F₁.obj A.1.1)).symm ⊗ᵢ
      (κ.iso w₂ (F₂.obj A.1.2)).symm) ⊗ᵢ (κ.iso w₃ (F₃.obj A.2)).symm) ≪≫
        whiskerRightIso (μIso (pull φ) _ _) _ ≪≫ μIso (pull φ) _ _)
    fun {A A'} f => by
      simp only [Functor.comp_map, tensor_map, Functor.prod_map, Iso.trans_hom, tensorIso_hom,
        Iso.symm_hom, whiskerRightIso_hom, μIso_hom, Category.assoc, tensorHom_comp_tensorHom_assoc,
        κ.naturality_inv, ← tensorHom_id, ← μ_natural, Category.comp_id]
      rfl

variable [∀ X, Preadditive (𝒞 X)] {M M' D : Type*} [Category* M] [Category* M'] [Category* D]
  [Abelian M] [Abelian M'] [HasExt.{w} M] [HasExt.{w} M'] {Q : ObjectProperty M}
  {Q' : ObjectProperty M'} {v : ClassValues Q (𝒞 X)} {v' : ClassValues Q' (𝒞 X')} {F : M ⥤ M'}
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {hF : ∀ A, Q A → Q' (F.obj A)} (C : ClassLift v v' hF (pull φ))

include C in
/-- **Pullbacks of values of classes on products of three factors.** -/
theorem exists_pullTriple {F₁ : A₁ ⥤ 𝒞 Y₁} {F₂ : A₂ ⥤ 𝒞 Y₂} {F₃ : A₃ ⥤ 𝒞 Y₃} {G : D ⥤ 𝒞 W}
    {T : (A₁ × A₂) × A₃ ⥤ Q.FullSubcategory} {T₀ : D ⥤ Q.FullSubcategory} {c b : ℤ}
    (i : ((F₁ ⋙ pull f₁).prod (F₂ ⋙ pull f₂) ⋙ tensor _).prod (F₃ ⋙ pull f₃) ⋙ tensor _ ≅
      T ⋙ v.obj c) (o : T₀ ⋙ v.obj b ≅ G ⋙ pull h) :
    ∃ (i' : ((F₁ ⋙ pull g₁).prod (F₂ ⋙ pull g₂) ⋙ tensor _).prod (F₃ ⋙ pull g₃) ⋙ tensor _ ≅
        (T ⋙ restrictFunctor hF) ⋙ v'.obj c)
      (o' : (T₀ ⋙ restrictFunctor hF) ⋙ v'.obj b ≅ G ⋙ pull h'),
      ∀ (A : (A₁ × A₂) × A₃) (B : D) {l : ℕ} (hb : l + c = b)
        (z : Ext (T.obj A).obj (T₀.obj B).obj l),
        κ.pullTriple w₁ w₂ w₃ w (i.hom.app A ≫ v.map hb z ≫ o.hom.app B) =
          i'.hom.app A ≫ v'.map (X := (restrictFunctor hF).obj (T.obj A))
            (Y := (restrictFunctor hF).obj (T₀.obj B)) hb (z.mapExactFunctor F) ≫ o'.hom.app B := by
  refine ⟨κ.tripleIso w₁ w₂ w₃ F₁ F₂ F₃ ≪≫ Functor.isoWhiskerRight i (pull φ) ≪≫
      Functor.isoWhiskerLeft T (C.iso c).symm,
    Functor.isoWhiskerLeft T₀ (C.iso b) ≪≫ Functor.isoWhiskerRight o (pull φ) ≪≫
      NatIso.ofComponents (fun B => κ.iso w _) fun f => κ.naturality w _, fun A B l hb z => ?_⟩
  have e := C.map_map z hb
  simp only [PullbackComp.pullTriple, Functor.map_comp, e]
  simp only [PullbackComp.tripleIso, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app, Iso.symm_hom,
    NatIso.ofComponents_hom_app, Category.assoc, tensorIso_hom, whiskerRightIso_hom, μIso_hom]

end SatakeTheory
