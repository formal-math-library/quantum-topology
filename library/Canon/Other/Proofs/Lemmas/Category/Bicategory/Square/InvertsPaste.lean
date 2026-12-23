import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Inverts
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.IsoInv

/-!
# Pastings of inverted squares

A square inverting another is inverted by it, pastings of inverted squares are inverted, and
changes of the edges change the cancellations.

## Main results

* `BicatSquare.Inverts.reverse`: inversion is symmetric along the opposite cancellations.
* `BicatSquare.Inverts.paste`: pastings of inverted squares are inverted.
-/

namespace Canon.BicatSquare

open CategoryTheory Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a a' b b' c c' : B} {u : a ⟶ b} {v : a' ⟶ b'}
  {u' : b ⟶ a} {v' : b' ⟶ a'} {f : a ⟶ a'} {g : b ⟶ b'}

/-- A square inverting another is inverted by it along the opposite cancellations. -/
theorem Inverts.reverse {s : BicatSquare u v f g} {s' : BicatSquare u' v' g f}
    {ι : u ≫ u' ≅ 𝟙 a} {κ : v ≫ v' ≅ 𝟙 a'} (h : Inverts s s' ι κ) (ι' : u' ≫ u ≅ 𝟙 b)
    {κ' : v' ≫ v ≅ 𝟙 b'} (hι : IsZigzag ι ι') (hκ : IsZigzag κ κ') : Inverts s' s ι' κ' := by
  simp only [Inverts, IsCompatible] at h ⊢
  simp only [IsZigzag] at hι hκ
  dsimp [whiskerLeftIso, whiskerRightIso] at h ⊢
  refine whiskerLeft_injective_of_iso (f := u) ι' ?_
  let σ : f ≫ v ≫ v' ≫ v ≅ u ≫ g ≫ v' ≫ v :=
    (α_ f v (v' ≫ v)).symm ≪≫ whiskerRightIso s (v' ≫ v) ≪≫ α_ _ _ _
  rw [← cancel_epi σ.hom]
  dsimp [σ, whiskerRightIso]
  symm
  calc
    _ = 𝟙 _ ⊗≫ s.hom ▷ (v' ≫ v) ⊗≫ u ◁ s'.hom ▷ v ⊗≫ u ◁ u' ◁ s.hom ⊗≫
          ((α_ u u' u).hom ≫ u ◁ ι'.hom ≫ (ρ_ u).hom) ▷ g ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ s.hom ▷ (v' ≫ v) ⊗≫ u ◁ s'.hom ▷ v ⊗≫
          ((u ≫ u') ◁ s.hom ≫ ι.hom ▷ (u ≫ g)) ⊗≫ 𝟙 _ := by
      rw [← hι]; bicategory
    _ = 𝟙 _ ⊗≫ ((α_ f v v').inv ≫ s.hom ▷ v' ≫ (α_ u g v').hom ≫ u ◁ s'.hom ≫
            (α_ u u' f).inv ≫ ι.hom ▷ f) ▷ v ⊗≫ s.hom ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ f ◁ (κ.hom ▷ v ≫ (λ_ v).hom) ⊗≫ s.hom ⊗≫ 𝟙 _ := by
      simp only [Category.assoc] at h
      rw [← h]; bicategory
    _ = 𝟙 _ ⊗≫ ((f ≫ v) ◁ κ'.hom ≫ s.hom ▷ 𝟙 b') ⊗≫ 𝟙 _ := by
      rw [hκ]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- An identity square inverts itself. -/
theorem inverts_id (h : a ⟶ a') :
    Inverts (BicatSquare.id h) (BicatSquare.id h) (λ_ (𝟙 a)) (λ_ (𝟙 a')) := by
  simp only [Inverts, IsCompatible]
  dsimp [whiskerLeftIso, whiskerRightIso]
  bicategory

/-- Pastings of inverted squares are inverted. -/
theorem Inverts.paste {w : b ⟶ c} {x : b' ⟶ c'} {w' : c ⟶ b} {x' : c' ⟶ b'}
    {k : c ⟶ c'} {s : BicatSquare u v f g} {s' : BicatSquare u' v' g f}
    {t : BicatSquare w x g k} {t' : BicatSquare w' x' k g} {ι : u ≫ u' ≅ 𝟙 a}
    {κ : v ≫ v' ≅ 𝟙 a'} {μ : w ≫ w' ≅ 𝟙 b} {ν : x ≫ x' ≅ 𝟙 b'} (hs : Inverts s s' ι κ)
    (ht : Inverts t t' μ ν) :
    Inverts (BicatSquare.paste s t) (BicatSquare.paste t' s') (cancelIso₂ ι μ)
      (cancelIso₂ κ ν) := by
  have k := (isCompatible_paste_assoc s t (BicatSquare.paste t' s')).trans
    (((isCompatible_refl s).paste ((isCompatible_paste_assoc t t' s').symm.trans
      ((IsCompatible.paste ht (isCompatible_refl s')).trans (isCompatible_id_paste s')))).trans hs)
  rw [Inverts]
  convert k using 1 <;> ext <;> simp

/-- Changed edges of squares pasting to an identity square change the cancellation. -/
theorem isCompatible_paste_whiskerLeft {F : a ⟶ a'} {w : a ⟶ a} {w' : a ⟶ a}
    {x y : a' ⟶ a'} {x₁ y₁ : a' ⟶ a'} {s : BicatSquare w x F F} {t : BicatSquare w' y F F}
    {ι : w ≫ w' ≅ 𝟙 a} {κ : x ≫ y ≅ 𝟙 a'}
    (h : IsCompatible (BicatSquare.paste s t) (BicatSquare.id F) ι κ) (p : x₁ ≅ x) (q : y₁ ≅ y) :
    IsCompatible
      (BicatSquare.paste (whiskerLeftIso F p ≪≫ s : BicatSquare w x₁ F F)
        (whiskerLeftIso F q ≪≫ t : BicatSquare w' y₁ F F))
      (BicatSquare.id F) ι (whiskerRightIso p _ ≪≫ whiskerLeftIso x q ≪≫ κ) := by
  simp only [IsCompatible] at h ⊢
  dsimp [whiskerLeftIso, whiskerRightIso] at h ⊢
  simp only [Category.assoc] at h
  symm
  calc
    _ = 𝟙 _ ⊗≫ F ◁ p.hom ▷ y₁ ⊗≫ (s.hom ▷ y₁ ≫ (w ≫ F) ◁ q.hom) ⊗≫ w ◁ t.hom ⊗≫
          ι.hom ▷ F ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ F ◁ p.hom ▷ y₁ ⊗≫ F ◁ x ◁ q.hom ⊗≫
          ((α_ F x y).inv ≫ s.hom ▷ y ≫ (α_ w F y).hom ≫ w ◁ t.hom ≫ (α_ w w' F).inv ≫
            ι.hom ▷ F) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; bicategory
    _ = _ := by rw [← h]; bicategory

/-- A change of edge slides out of a change of sides. -/
theorem changeSides_whiskerLeft {f₁ : a ⟶ a'} {g₁ : b ⟶ b'} {w x : a' ⟶ b'}
    (r : w ≅ x) (s : x ≅ v) (p : f ≅ f₁) (q : g ≅ g₁) (S : BicatSquare u v f g) :
    whiskerLeftIso f r ≪≫ BicatSquare.changeSides p.symm (Iso.refl g₁)
        (whiskerLeftIso f₁ s ≪≫ BicatSquare.changeSides p q S) =
      whiskerLeftIso f (r ≪≫ s) ≪≫ BicatSquare.changeSides (Iso.refl f) q S := by
  ext
  simp [← whisker_exchange_assoc]

end Canon.BicatSquare
