import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.TransportNatural
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Pseudofunctor.Three

/-!
# Composites of three carried by layers

Three cells carry a composite of three 1-morphisms to another one through two 1-morphisms between
the intermediate objects. Compatible layers give compatible cells, layers one behind the other
compose, and a pseudofunctor takes layers to layers.

## Main definitions

* `Canon.threeLayers`: the cell of three layers.
* `Canon.LayersCancel`: an outer layer undoes the opposite one.
-/

namespace Canon

open CategoryTheory Bicategory

universe w v u w' v' u'

variable {B : Type u} [Bicategory.{w, v} B] {n₀ n₁ n₂ n₃ m₁ m₂ : B}
  {f₁ : n₀ ⟶ n₁} {f₂ : n₁ ⟶ n₂} {f₃ : n₂ ⟶ n₃} {g₁ : n₀ ⟶ m₁} {g₂ : m₁ ⟶ m₂} {g₃ : m₂ ⟶ n₃}
  {σ : n₁ ⟶ m₁} {σ' : n₂ ⟶ m₂}

/-- Three layers carry one composite of three 1-morphisms to another. -/
def threeLayers (U : f₁ ≫ σ ≅ g₁) (R : f₂ ≫ σ' ≅ σ ≫ g₂) (W : f₃ ≅ σ' ≫ g₃) :
    f₁ ≫ f₂ ≫ f₃ ≅ g₁ ≫ g₂ ≫ g₃ :=
  whiskerLeftIso f₁ (whiskerLeftIso f₂ W ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso R g₃ ≪≫
    α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso U _

/-- Layers compose one behind the other. -/
theorem threeLayers_trans {k₁' k₂' : B} {τ : m₁ ⟶ k₁'} {τ' : m₂ ⟶ k₂'} {h₁ : n₀ ⟶ k₁'}
    {h₂ : k₁' ⟶ k₂'} {h₃ : k₂' ⟶ n₃} (U : f₁ ≫ σ ≅ g₁) (R : f₂ ≫ σ' ≅ σ ≫ g₂)
    (W : f₃ ≅ σ' ≫ g₃) (U' : g₁ ≫ τ ≅ h₁) (R' : g₂ ≫ τ' ≅ τ ≫ h₂) (W' : g₃ ≅ τ' ≫ h₃) :
    threeLayers U R W ≪≫ threeLayers U' R' W' =
      threeLayers (σ := σ ≫ τ) (σ' := σ' ≫ τ') ((α_ _ _ _).symm ≪≫ whiskerRightIso U τ ≪≫ U')
        ((α_ _ _ _).symm ≪≫ whiskerRightIso R τ' ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso σ R' ≪≫
          (α_ _ _ _).symm)
        (W ≪≫ whiskerLeftIso σ' W' ≪≫ (α_ _ _ _).symm) := by
  ext
  dsimp [threeLayers, whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ f₁ ◁ f₂ ◁ W.hom ⊗≫ f₁ ◁ R.hom ▷ g₃ ⊗≫
          (U.hom ▷ (g₂ ≫ g₃) ≫ g₁ ◁ g₂ ◁ W'.hom) ⊗≫ g₁ ◁ R'.hom ▷ h₃ ⊗≫
          U'.hom ▷ (h₂ ≫ h₃) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ f₁ ◁ f₂ ◁ W.hom ⊗≫ f₁ ◁ (R.hom ▷ g₃ ≫ (σ ≫ g₂) ◁ W'.hom) ⊗≫
          (U.hom ▷ ((g₂ ≫ τ') ≫ h₃) ≫ g₁ ◁ R'.hom ▷ h₃) ⊗≫ U'.hom ▷ (h₂ ≫ h₃) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange U.hom (g₂ ◁ W'.hom)]; bicategory
    _ = _ := by
      rw [← whisker_exchange R.hom W'.hom, ← whisker_exchange U.hom (R'.hom ▷ h₃)]; bicategory

open BicatSquare in
/-- Compatible layers give compatible cells. -/
theorem isCompatible_threeLayers {n₀' n₁' n₂' n₃' m₁' m₂' : B}
    {f₁' : n₀' ⟶ n₁'} {f₂' : n₁' ⟶ n₂'} {f₃' : n₂' ⟶ n₃'} {g₁' : n₀' ⟶ m₁'} {g₂' : m₁' ⟶ m₂'}
    {g₃' : m₂' ⟶ n₃'} {τ : n₁' ⟶ m₁'} {τ' : n₂' ⟶ m₂'} {h₀ : n₀ ⟶ n₀'} {h₁ : n₁ ⟶ n₁'}
    {h₂ : n₂ ⟶ n₂'} {h₃ : n₃ ⟶ n₃'} {k₁ : m₁ ⟶ m₁'} {k₂ : m₂ ⟶ m₂'}
    {A₁ : BicatSquare f₁ f₁' h₀ h₁} {A₂ : BicatSquare f₂ f₂' h₁ h₂}
    {A₃ : BicatSquare f₃ f₃' h₂ h₃} {B₁ : BicatSquare g₁ g₁' h₀ k₁}
    {B₂ : BicatSquare g₂ g₂' k₁ k₂} {B₃ : BicatSquare g₃ g₃' k₂ h₃}
    {P : BicatSquare σ τ h₁ k₁} {P' : BicatSquare σ' τ' h₂ k₂}
    {U : f₁ ≫ σ ≅ g₁} {R : f₂ ≫ σ' ≅ σ ≫ g₂} {W : f₃ ≅ σ' ≫ g₃}
    {U' : f₁' ≫ τ ≅ g₁'} {R' : f₂' ≫ τ' ≅ τ ≫ g₂'} {W' : f₃' ≅ τ' ≫ g₃'}
    (hU : IsCompatible (paste A₁ P) B₁ U U') (hR : IsCompatible (paste A₂ P') (paste P B₂) R R')
    (hW : IsCompatible A₃ (paste P' B₃) W W') :
    IsCompatible (paste A₁ (paste A₂ A₃)) (paste B₁ (paste B₂ B₃))
      (threeLayers U R W) (threeLayers U' R' W') := by
  have h := ((((isCompatible_refl A₂).paste hW).trans
      ((isCompatible_paste_assoc A₂ P' B₃).symm.trans
        ((hR.paste (isCompatible_refl B₃)).trans (isCompatible_paste_assoc P B₂ B₃))))
    |> (isCompatible_refl A₁).paste).trans
    ((isCompatible_paste_assoc A₁ P _).symm.trans (hU.paste (isCompatible_refl _)))
  convert h using 1 <;> (ext; simp [threeLayers])

/-- A pseudofunctor takes layers to layers. -/
theorem map₂Iso_threeLayers {C : Type u'} [Bicategory.{w', v'} C] (F : B ⥤ᵖ C)
    (U : f₁ ≫ σ ≅ g₁) (R : f₂ ≫ σ' ≅ σ ≫ g₂) (W : f₃ ≅ σ' ≫ g₃) :
    map₃Iso F f₁ f₂ f₃ ≪≫ F.map₂Iso (threeLayers U R W) =
      threeLayers ((F.mapComp _ _).symm ≪≫ F.map₂Iso U)
          ((F.mapComp _ _).symm ≪≫ F.map₂Iso R ≪≫ F.mapComp _ _)
          (F.map₂Iso W ≪≫ F.mapComp _ _) ≪≫
        map₃Iso F g₁ g₂ g₃ := by
  ext
  simp only [threeLayers, map₃Iso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp,
    Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right]
  simp [BicatSquare.map₂_associator_inv]
  congr 6
  calc
    _ = 𝟙 _ ⊗≫ (F.map f₁ ≫ F.map σ) ◁ (F.mapComp g₂ g₃).inv ≫
          (F.mapComp f₁ σ).inv ▷ F.map (g₂ ≫ g₃) ≫
            F.map₂ U.hom ▷ F.map (g₂ ≫ g₃) ≫ (F.mapComp g₁ (g₂ ≫ g₃)).inv := by bicategory
    _ = _ := by
      rw [whisker_exchange_assoc, whisker_exchange_assoc]; bicategory


/-- Layers with a changed middle layer. -/
theorem threeLayers_changeSides {n₀ n₁ n₂ n₃ m₁ m₂ : B} {f₁ : n₀ ⟶ n₁} {f₂ f₂' : n₁ ⟶ n₂}
    {f₃ : n₂ ⟶ n₃} {g₁ : n₀ ⟶ m₁} {g₂ g₂' : m₁ ⟶ m₂} {g₃ : m₂ ⟶ n₃} {σ : n₁ ⟶ m₁}
    {σ' : n₂ ⟶ m₂} (U : f₁ ≫ σ ≅ g₁) (R : f₂ ≫ σ' ≅ σ ≫ g₂) (W : f₃ ≅ σ' ≫ g₃) (q : f₂ ≅ f₂')
    (r : g₂ ≅ g₂') :
    threeLayers U (BicatSquare.changeSides q r R) W =
      whiskerLeftIso f₁ (whiskerRightIso q.symm f₃) ≪≫ threeLayers U R W ≪≫
        whiskerLeftIso g₁ (whiskerRightIso r g₃) := by
  ext
  dsimp [threeLayers, whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ f₁ ◁ (f₂' ◁ W.hom ≫ q.inv ▷ (σ' ≫ g₃)) ⊗≫ f₁ ◁ R.hom ▷ g₃ ⊗≫
          ((f₁ ≫ σ) ◁ r.hom ▷ g₃ ≫ U.hom ▷ (g₂' ≫ g₃)) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange, whisker_exchange]; bicategory

/-- Naturality of layers on identities is a cube. -/
theorem isCompatible_of_isNatural_id {n n' m' r r' y : B} {f : n ⟶ n'} {g : n ⟶ r} {f' : y ⟶ m'}
    {g' : y ⟶ r'} {h₀ : n ⟶ y} {h₁ : n' ⟶ m'} {k : r ⟶ r'} {τ : n' ⟶ r} {τ' : m' ⟶ r'}
    {U : f ≫ τ ≅ g} {U' : f' ≫ τ' ≅ g'} {P : BicatSquare τ τ' h₁ k}
    (p : f ≫ h₁ ≅ h₀ ≫ f') (q : BicatSquare g g' h₀ k)
    (H : BicatSquare.IsNatural
      (BicatSquare.comp (u := 𝟙 n) (v := τ) (f := f) (g := g) (U ≪≫ (λ_ g).symm) P)
      (BicatSquare.comp (BicatSquare.id h₀)
        (U' ≪≫ (λ_ g').symm : BicatSquare (𝟙 y) τ' f' g'))
      p.hom q.inv) :
    BicatSquare.IsCompatible (BicatSquare.paste (u := f) (v := f') p.symm P) q U U' := by
  simp only [BicatSquare.IsNatural] at H
  simp only [BicatSquare.IsCompatible]
  dsimp [whiskerLeftIso, whiskerRightIso] at H ⊢
  calc
    _ = 𝟙 _ ⊗≫ (p.inv ≫ p.hom) ▷ τ' ⊗≫ h₀ ◁ U'.hom ⊗≫ q.hom ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ p.inv ▷ τ' ⊗≫
          (p.hom ▷ τ' ≫ (α_ h₀ f' τ').hom ≫ h₀ ◁ (U'.hom ≫ (λ_ g').inv) ≫
            (α_ h₀ (𝟙 y) g').inv ≫ ((ρ_ h₀).hom ≫ (λ_ h₀).inv) ▷ g' ≫
              (α_ (𝟙 n) h₀ g').hom) ⊗≫ q.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ p.inv ▷ τ' ⊗≫ f ◁ P.hom ⊗≫ U.hom ▷ k ⊗≫ (q.inv ≫ q.hom) ⊗≫ 𝟙 _ := by
      rw [H]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- Naturality of composites of layers is a cube. -/
theorem isCompatible_of_isNatural_comp {a a' b b' c c' d d' : B} {f : a ⟶ a'} {g : b ⟶ b'}
    {f₁ : c ⟶ c'} {g₁ : d ⟶ d'} {σ : a ⟶ b} {σ' : a' ⟶ b'} {τ : c ⟶ d} {τ' : c' ⟶ d'}
    {ha : a ⟶ c} {ha' : a' ⟶ c'} {hb : b ⟶ d} {hb' : b' ⟶ d'} {P : BicatSquare σ τ ha hb}
    {P' : BicatSquare σ' τ' ha' hb'} {R : BicatSquare σ σ' f g} {R₁ : BicatSquare τ τ' f₁ g₁}
    (p : f ≫ ha' ≅ ha ≫ f₁) (q : g ≫ hb' ≅ hb ≫ g₁)
    (H : BicatSquare.IsNatural (BicatSquare.comp R P') (BicatSquare.comp P R₁) p.hom q.hom) :
    BicatSquare.IsCompatible (BicatSquare.paste (u := f) (v := f₁) p.symm P')
      (BicatSquare.paste (u' := g) (v' := g₁) P q.symm) R R₁ := by
  simp only [BicatSquare.IsNatural] at H
  simp only [BicatSquare.IsCompatible]
  dsimp [whiskerLeftIso, whiskerRightIso] at H ⊢
  calc
    _ = 𝟙 _ ⊗≫ (p.inv ≫ p.hom) ▷ τ' ⊗≫ ha ◁ R₁.hom ⊗≫ P.hom ▷ g₁ ⊗≫ σ ◁ q.inv ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ p.inv ▷ τ' ⊗≫
          (p.hom ▷ τ' ≫ (α_ ha f₁ τ').hom ≫ ha ◁ R₁.hom ≫ (α_ ha τ g₁).inv ≫ P.hom ▷ g₁ ≫
            (α_ σ hb g₁).hom) ⊗≫ σ ◁ q.inv ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ p.inv ▷ τ' ⊗≫ f ◁ P'.hom ⊗≫ R.hom ▷ hb' ⊗≫ σ ◁ (q.hom ≫ q.inv) ⊗≫ 𝟙 _ := by
      rw [H]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

section Cancel

variable {n z m : B} {f : n ⟶ z} {f' : z ⟶ n} {g : m ⟶ z} {g' : z ⟶ m} {τ : n ⟶ m}

/-- A layer carrying `f` undoes a layer carrying its inverse `f'`: inserting `f ≫ f'`, carrying
both and removing `g ≫ g'` is the identity. -/
def LayersCancel (U : f' ≫ τ ≅ g') (W : f ≅ τ ≫ g) (η : 𝟙 n ≅ f ≫ f') (η' : 𝟙 m ≅ g ≫ g') :
    Prop :=
  (λ_ τ).inv ≫ η.hom ▷ τ ≫ (α_ _ _ _).hom ≫ f ◁ U.hom ≫ W.hom ▷ g' ≫
    (α_ _ _ _).hom ≫ τ ◁ η'.inv ≫ (ρ_ τ).hom = 𝟙 τ

/-- Cancelling layers compose one behind the other. -/
theorem LayersCancel.trans {q : B} {h : q ⟶ z} {h' : z ⟶ q} {ρ : m ⟶ q} {U : f' ≫ τ ≅ g'}
    {W : f ≅ τ ≫ g} {U' : g' ≫ ρ ≅ h'} {W' : g ≅ ρ ≫ h} {η : 𝟙 n ≅ f ≫ f'}
    {η' : 𝟙 m ≅ g ≫ g'} {η'' : 𝟙 q ≅ h ≫ h'} (H : LayersCancel U W η η')
    (H' : LayersCancel U' W' η' η'') :
    LayersCancel ((α_ _ _ _).symm ≪≫ whiskerRightIso U ρ ≪≫ U')
      (W ≪≫ whiskerLeftIso τ W' ≪≫ (α_ _ _ _).symm) η η'' := by
  simp only [LayersCancel] at H H' ⊢
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ η.hom ▷ (τ ≫ ρ) ⊗≫ f ◁ U.hom ▷ ρ ⊗≫ (f ◁ U'.hom ≫ W.hom ▷ h') ⊗≫
          τ ◁ W'.hom ▷ h' ⊗≫ (τ ≫ ρ) ◁ η''.inv ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ η.hom ▷ (τ ≫ ρ) ⊗≫ f ◁ U.hom ▷ ρ ⊗≫ W.hom ▷ g' ▷ ρ ⊗≫
          τ ◁ (η'.inv ≫ η'.hom) ▷ ρ ⊗≫ τ ◁ g ◁ U'.hom ⊗≫ τ ◁ W'.hom ▷ h' ⊗≫
          (τ ≫ ρ) ◁ η''.inv ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ ((λ_ τ).inv ≫ η.hom ▷ τ ≫ (α_ _ _ _).hom ≫ f ◁ U.hom ≫
            W.hom ▷ g' ≫ (α_ _ _ _).hom ≫ τ ◁ η'.inv ≫ (ρ_ τ).hom) ▷ ρ ⊗≫
          τ ◁ ((λ_ ρ).inv ≫ η'.hom ▷ ρ ≫ (α_ _ _ _).hom ≫ g ◁ U'.hom ≫
            W'.hom ▷ h' ≫ (α_ _ _ _).hom ≫ ρ ◁ η''.inv ≫ (ρ_ ρ).hom) ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by rw [H, H']; bicategory

/-- A pseudofunctor takes cancelling layers to cancelling layers. -/
theorem LayersCancel.map {C : Type u'} [Bicategory.{w', v'} C] (F : B ⥤ᵖ C) {U : f' ≫ τ ≅ g'}
    {W : f ≅ τ ≫ g} {η : 𝟙 n ≅ f ≫ f'} {η' : 𝟙 m ≅ g ≫ g'} (H : LayersCancel U W η η') :
    LayersCancel ((F.mapComp _ _).symm ≪≫ F.map₂Iso U) (F.map₂Iso W ≪≫ F.mapComp _ _)
      ((F.mapId n).symm ≪≫ F.map₂Iso η ≪≫ F.mapComp _ _)
      ((F.mapId m).symm ≪≫ F.map₂Iso η' ≪≫ F.mapComp _ _) := by
  simp only [LayersCancel] at H ⊢
  have h := congrArg F.map₂ H
  simp only [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_id, Pseudofunctor.map₂_whisker_left,
    Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_associator,
    BicatSquare.map₂_leftUnitor_inv, Pseudofunctor.map₂_right_unitor] at h
  simp at h ⊢
  exact h

open BicatSquare in
/-- A cube on a layer gives the cube on the layer cancelling it. -/
theorem LayersCancel.isCompatible {n₁ z₁ m₁ : B} {f₁ : n₁ ⟶ z₁} {f₁' : z₁ ⟶ n₁} {g₁ : m₁ ⟶ z₁}
    {g₁' : z₁ ⟶ m₁} {τ₁ : n₁ ⟶ m₁} {hn : n ⟶ n₁} {hz : z ⟶ z₁} {hm : m ⟶ m₁}
    {A : BicatSquare f f₁ hn hz} {A' : BicatSquare f' f₁' hz hn}
    {C : BicatSquare g g₁ hm hz} {C' : BicatSquare g' g₁' hz hm}
    {P : BicatSquare τ τ₁ hn hm} {U : f' ≫ τ ≅ g'} {W : f ≅ τ ≫ g}
    {U₁ : f₁' ≫ τ₁ ≅ g₁'} {W₁ : f₁ ≅ τ₁ ≫ g₁} {η : 𝟙 n ≅ f ≫ f'} {η' : 𝟙 m ≅ g ≫ g'}
    {η₁ : 𝟙 n₁ ≅ f₁ ≫ f₁'} {η₁' : 𝟙 m₁ ≅ g₁ ≫ g₁'}
    (H : LayersCancel U W η η') (H₁ : LayersCancel U₁ W₁ η₁ η₁')
    {k : m₁ ⟶ z₁} (j : g₁' ≫ k ≅ 𝟙 z₁)
    (hU : IsCompatible (paste A' P) C' U U₁) (hA : IsCompatible (id hn) (paste A A') η η₁)
    (hC : IsCompatible (id hm) (paste C C') η' η₁') :
    IsCompatible A (paste P C) W W₁ := by
  have h := ((hA.pasteRight P).trans ((isCompatible_paste_assoc A A' P).trans
    (hU.pasteLeft A))).symm.trans ((isCompatible_id_paste P).trans
      ((isCompatible_paste_id P).symm.trans ((hC.pasteLeft P).trans
        (isCompatible_paste_assoc P C C').symm)))
  have solve : ∀ {n z m : B} {f : n ⟶ z} {f' : z ⟶ n} {g : m ⟶ z} {g' : z ⟶ m} {τ : n ⟶ m}
      {U : f' ≫ τ ≅ g'} {W : f ≅ τ ≫ g} {η : 𝟙 n ≅ f ≫ f'} {η' : 𝟙 m ≅ g ≫ g'},
      LayersCancel U W η η' → W.hom ▷ g' = f ◁ U.inv ≫ (α_ _ _ _).inv ≫ η.inv ▷ τ ≫ (λ_ τ).hom ≫
        (ρ_ τ).inv ≫ τ ◁ η'.hom ≫ (α_ _ _ _).inv := by
    intro n z m f f' g g' τ U W η η' H
    simp only [LayersCancel] at H
    rw [← cancel_epi (f ◁ U.hom), ← cancel_epi (α_ f f' τ).hom, ← cancel_epi (η.hom ▷ τ),
      ← cancel_epi (λ_ τ).inv, ← cancel_mono ((α_ τ g g').hom ≫ τ ◁ η'.inv ≫ (ρ_ τ).hom)]
    simp only [Category.assoc, H]
    simp
  have h' : IsCompatible (paste A C') (paste (paste P C) C') (whiskerRightIso W g')
      (whiskerRightIso W₁ g₁') := by
    convert h using 1
    · ext; simp [solve H]
    · ext; simp [solve H₁]
  simp only [IsCompatible] at h' ⊢
  refine whiskerRight_injective_of_iso j ?_
  dsimp [whiskerLeftIso, whiskerRightIso] at h' ⊢
  rw [← cancel_epi (α_ hn f₁ g₁').inv, ← cancel_mono ((α_ (τ ≫ g) hz g₁').hom ≫
    (τ ≫ g) ◁ C'.hom ≫ (α_ (τ ≫ g) g' hm).inv)]
  calc
    _ = hn ◁ W₁.hom ▷ g₁' ≫ (α_ hn (τ₁ ≫ g₁) g₁').inv ≫
          ((α_ hn τ₁ g₁).inv ≫ P.hom ▷ g₁ ≫ (α_ τ hm g₁).hom ≫ τ ◁ C.hom ≫
              (α_ τ g hz).inv) ▷ g₁' ≫
            (α_ (τ ≫ g) hz g₁').hom ≫ (τ ≫ g) ◁ C'.hom ≫ (α_ (τ ≫ g) g' hm).inv := by bicategory
    _ = 𝟙 _ ⊗≫ A.hom ▷ g₁' ⊗≫ (W.hom ▷ (hz ≫ g₁') ≫ (τ ≫ g) ◁ C'.hom) ⊗≫ 𝟙 _ := by
      rw [h', ← whisker_exchange]; bicategory
    _ = _ := by bicategory

end Cancel

end Canon
