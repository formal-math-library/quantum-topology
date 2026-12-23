/-
The cells of the ends of joining three below, over a plain pseudofunctor.
-/
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalHomomorphism
import Canon.Lemmas.Bicategory.MateSquare
import Canon.Lemmas.TopologicalTheories.Fusion.JoinLaw.Key

/-!
# The cells of the ends below

* `FarTopology.Fusion.core_joinClosed`: joining after a pentagon, both sides cancelled.
* `FarTopology.Fusion.core_mapCounit`: a cancelled pair under a pseudofunctor.
* `FarTopology.Fusion.core_mapPassSquare`: a square at an identity under a pseudofunctor.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace FarTopology.Fusion

variable {B : Type u} [Bicategory.{w, v} B] {D : Type*} [Bicategory D] (T : B ⥤ᵖ D)

/-- Joining after a pentagon, with both cancellations. -/
theorem core_joinClosed {p₀ p₁ p₂ p₃ p₄ : B} {jz : p₄ ⟶ p₂} {A₂ : p₂ ⟶ p₄} {i₃ : p₂ ⟶ p₀}
    {A₁ : p₀ ⟶ p₂} {ac : p₀ ⟶ p₁} {ax' : p₁ ⟶ p₃} {ix : p₃ ⟶ p₁} {q₆ : p₃ ⟶ p₄} {Ri : p₄ ⟶ p₃}
    (π : ac ≫ ax' ≫ q₆ ≅ A₁ ≫ A₂) (J : jz ≫ i₃ ≫ ac ≅ Ri ≫ ix) (e₄ : jz ≫ A₂ ≅ 𝟙 p₄)
    (e₁ : i₃ ≫ A₁ ≅ 𝟙 p₂) (εx : ix ≫ ax' ≅ 𝟙 p₃) (εy : Ri ≫ q₆ ≅ 𝟙 p₄)
    (uy : 𝟙 p₃ ≅ q₆ ≫ Ri) (hty : q₆ ◁ εy.inv ⊗≫ uy.inv ▷ q₆ = (ρ_ q₆).hom ≫ (λ_ q₆).inv)
    (ux : 𝟙 p₁ ≅ ax' ≫ ix)
    (htx : ax' ◁ εx.inv ⊗≫ ux.inv ▷ ax' = (ρ_ ax').hom ≫ (λ_ ax').inv)
    (hJ : J.inv = 𝟙 (Ri ≫ ix) ⊗≫ e₄.inv ▷ (Ri ≫ ix) ⊗≫
      jz ◁ (𝟙 A₂ ⊗≫ e₁.inv ▷ A₂ ⊗≫ i₃ ◁ π.inv ⊗≫ 𝟙 ((i₃ ≫ ac ≫ ax') ≫ q₆)) ▷ (Ri ≫ ix) ⊗≫
      (jz ≫ i₃ ≫ ac ≫ ax') ◁ uy.inv ▷ ix ⊗≫ (jz ≫ i₃ ≫ ac) ◁ ux.inv ⊗≫
      𝟙 (jz ≫ i₃ ≫ ac)) :
    𝟙 (jz ≫ i₃ ≫ A₁ ≫ A₂) ⊗≫ (jz ≫ i₃) ◁ π.inv ⊗≫ J.hom ▷ (ax' ≫ q₆) ⊗≫
        Ri ◁ εx.hom ▷ q₆ ⊗≫ εy.hom =
      𝟙 (jz ≫ i₃ ≫ A₁ ≫ A₂) ⊗≫ jz ◁ e₁.hom ▷ A₂ ⊗≫ e₄.hom := by
  have h := core_joinTransport e₄ εy uy hty εx ux htx J _ hJ
  calc
    _ = 𝟙 _ ⊗≫ jz ◁ ((e₁.hom ≫ e₁.inv) ▷ A₂) ⊗≫ (jz ≫ i₃) ◁ π.inv ⊗≫
          J.hom ▷ (ax' ≫ q₆) ⊗≫ Ri ◁ εx.hom ▷ q₆ ⊗≫ εy.hom := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ jz ◁ e₁.hom ▷ A₂ ⊗≫
          (jz ◁ (𝟙 A₂ ⊗≫ e₁.inv ▷ A₂ ⊗≫ i₃ ◁ π.inv ⊗≫ 𝟙 ((i₃ ≫ ac ≫ ax') ≫ q₆)) ⊗≫
            J.hom ▷ (ax' ≫ q₆)) ⊗≫
          Ri ◁ εx.hom ▷ q₆ ⊗≫ εy.hom := by bicategory
    _ = 𝟙 _ ⊗≫ jz ◁ e₁.hom ▷ A₂ ⊗≫ e₄.hom ⊗≫
          εy.inv ⊗≫ Ri ◁ (εx.inv ≫ εx.hom) ▷ q₆ ⊗≫ εy.hom := by
      rw [h]; bicategory
    _ = 𝟙 _ ⊗≫ jz ◁ e₁.hom ▷ A₂ ⊗≫ e₄.hom ⊗≫ (εy.inv ≫ εy.hom) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- An inverse square after its counit is the square after the counit. -/
theorem core_squareTransport {p q p' q' : B} {a : p ⟶ q} {j : q ⟶ p} {A : p' ⟶ q'}
    {J : q' ⟶ p'} {g : p ⟶ p'} {g' : q ⟶ q'} (η : 𝟙 p ≅ a ≫ j) (η' : 𝟙 p' ≅ A ≫ J)
    (ε : j ≫ a ≅ 𝟙 q) (ε' : J ≫ A ≅ 𝟙 q')
    (hr : j ◁ η.hom ⊗≫ ε.hom ▷ j = (ρ_ j).hom ≫ (λ_ j).inv)
    (ht' : η'.hom ▷ A ⊗≫ A ◁ ε'.hom = (λ_ A).hom ≫ (ρ_ A).inv)
    (n : g ≫ A ≅ a ≫ g') (Z : g' ≫ J ≅ j ≫ g) (h : IsInverseSquare η η' n Z) :
    𝟙 (j ≫ g ≫ A) ⊗≫ Z.inv ▷ A ⊗≫ g' ◁ ε'.hom ⊗≫ 𝟙 g' =
      𝟙 (j ≫ g ≫ A) ⊗≫ j ◁ n.hom ⊗≫ ε.hom ▷ g' ⊗≫ 𝟙 g' := by
  have hn : 𝟙 (a ≫ g') ⊗≫ (a ≫ g') ◁ ε'.inv ⊗≫ a ◁ Z.hom ▷ A ⊗≫ η.inv ▷ (g ≫ A) ⊗≫
      𝟙 (g ≫ A) = n.inv := by
    have hn := core_squareInverted η η' ε' ht' n (Iso.refl g') Z h
    simp only [Iso.trans_inv, whiskerLeftIso_inv, Iso.refl_inv, whiskerLeft_id,
      id_whiskerRight, Category.id_comp] at hn
    rw [← hn]
  have hr' : 𝟙 ((j ≫ a) ≫ j) ⊗≫ ε.hom ▷ j ⊗≫ 𝟙 j = 𝟙 _ ⊗≫ j ◁ η.inv ⊗≫ 𝟙 j := by
    calc
      _ = 𝟙 _ ⊗≫ j ◁ (η.inv ≫ η.hom) ⊗≫ ε.hom ▷ j ⊗≫ 𝟙 j := by
        rw [Iso.inv_hom_id]; bicategory
      _ = 𝟙 _ ⊗≫ j ◁ η.inv ⊗≫ (j ◁ η.hom ⊗≫ ε.hom ▷ j) ⊗≫ 𝟙 j := by bicategory
      _ = _ := by rw [hr]; bicategory
  let Φ : g' ⟶ j ≫ g ≫ A := 𝟙 _ ⊗≫ g' ◁ ε'.inv ⊗≫ Z.hom ▷ A ⊗≫ 𝟙 _
  symm
  calc
    _ = 𝟙 _ ⊗≫ j ◁ n.hom ⊗≫ ε.hom ▷ g' ⊗≫ g' ◁ (ε'.inv ≫ ε'.hom) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ j ◁ n.hom ⊗≫ ε.hom ▷ g' ⊗≫ g' ◁ ε'.inv ⊗≫ (Z.hom ≫ Z.inv) ▷ A ⊗≫
          g' ◁ ε'.hom ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ j ◁ n.hom ⊗≫ (ε.hom ▷ g' ≫ 𝟙 q ◁ Φ) ⊗≫ Z.inv ▷ A ⊗≫ g' ◁ ε'.hom ⊗≫ 𝟙 _ := by
      dsimp only [Φ]; bicategory
    _ = 𝟙 _ ⊗≫ j ◁ n.hom ⊗≫ (j ≫ a) ◁ Φ ⊗≫
          (𝟙 ((j ≫ a) ≫ j) ⊗≫ ε.hom ▷ j ⊗≫ 𝟙 j) ▷ (g ≫ A) ⊗≫
          Z.inv ▷ A ⊗≫ g' ◁ ε'.hom ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ j ◁ (n.hom ≫ (𝟙 (a ≫ g') ⊗≫ (a ≫ g') ◁ ε'.inv ⊗≫ a ◁ Z.hom ▷ A ⊗≫
            η.inv ▷ (g ≫ A) ⊗≫ 𝟙 (g ≫ A))) ⊗≫ Z.inv ▷ A ⊗≫ g' ◁ ε'.hom ⊗≫ 𝟙 _ := by
      rw [hr']; dsimp only [Φ]; bicategory
    _ = _ := by rw [hn, Iso.hom_inv_id]; bicategory

/-- The image of the inverse left unitor. -/
theorem core_mapLeftUnitorInv {o r : B} (b : o ⟶ r) :
    T.map₂ (λ_ b).inv = (λ_ (T.map b)).inv ≫ (T.mapId o).inv ▷ T.map b ≫
      (T.mapComp (𝟙 o) b).inv := by
  rw [← cancel_mono (T.map₂ (λ_ b).hom), ← T.map₂_comp, Iso.inv_hom_id, T.map₂_id,
    T.map₂_left_unitor]
  simp

/-- A cancelled pair under a pseudofunctor, between images of identities. -/
theorem core_mapCounit {o p : B} {i : o ⟶ p} {a : p ⟶ o} (e : i ≫ a ≅ 𝟙 o)
    (κp : T.map (𝟙 p) ≅ 𝟙 (T.obj p)) (κo : T.map (𝟙 o) ≅ 𝟙 (T.obj o))
    (hp : κp.hom = (T.mapId p).hom) (ho : κo.hom = (T.mapId o).hom) :
    T.map i ◁ κp.inv ▷ T.map a ≫ (T.mapComp₃ i (𝟙 p) a).inv ≫
        T.map₂ (i ◁ (λ_ a).hom ≫ e.hom ≫ (λ_ (𝟙 o)).inv) ≫ (T.mapComp (𝟙 o) (𝟙 o)).hom ≫
        κo.hom ▷ T.map (𝟙 o) ≫ 𝟙 _ ◁ κo.hom =
      T.map i ◁ (λ_ (T.map a)).hom ≫ (T.mapUnitIso e.symm).inv ≫ (λ_ (𝟙 (T.obj o))).inv := by
  obtain rfl : κp = T.mapId p := Iso.ext hp
  obtain rfl : κo = T.mapId o := Iso.ext ho
  simp only [Pseudofunctor.mapComp₃, Iso.trans_inv, whiskerLeftIso_inv, T.map₂_comp,
    T.map₂_whisker_left, T.map₂_left_unitor, core_mapLeftUnitorInv, whiskerLeft_comp,
    Category.assoc]
  simp only [Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom_assoc]
  calc
    _ = T.map i ◁ (λ_ (T.map a)).hom ≫ (T.mapComp i a).inv ≫ T.map₂ e.hom ≫
          (λ_ (T.map (𝟙 o))).inv ≫ 𝟙 (T.obj o) ◁ (T.mapId o).hom := by
      simp
    _ = _ := by
      simp only [Pseudofunctor.mapUnitIso, Iso.trans_inv, Iso.symm_inv,
        PrelaxFunctor.map₂Iso_inv, Category.assoc]
      simp

/-- A square at an identity after an end, under a pseudofunctor. -/
theorem core_mapPassSquare {o r q : B} {K : D} {b : o ⟶ r} {w : o ⟶ q} {i : q ⟶ r}
    {mA : K ⟶ T.obj o} (σ : 𝟙 o ≫ b ≅ w ≫ i) (κ : T.map (𝟙 o) ≅ 𝟙 (T.obj o))
    (hκ : κ.hom = (T.mapId o).hom) :
    (pasteNat ((ρ_ mA ≪≫ (λ_ mA).symm).symm ≪≫ whiskerLeftIso mA κ.symm) (T.mapSquare σ)).hom =
      (λ_ (mA ≫ T.map b)).hom ≫ mA ◁ (T.map₂ ((λ_ b).inv ≫ σ.hom) ≫ (T.mapComp w i).hom) ≫
        (α_ mA (T.map w) (T.map i)).inv := by
  obtain rfl : κ = T.mapId o := Iso.ext hκ
  simp only [pasteNat, Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, T.map₂_comp, core_mapLeftUnitorInv]
  simp only [Iso.trans_inv, Iso.symm_inv]
  bicategory

end FarTopology.Fusion
