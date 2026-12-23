import Canon.Other.Proofs.Lemmas.Category.Bicategory.TwistedAdjunction

/-!
# Bands on the loop of an adjunction and its twist

An endomorphism of the left leg of a loop, whiskered by the right leg, commutes with the
multiplication. If the counit and the unit of the two adjunctions, with the band before them, are
unchanged by twisting on the left, the product of the band and the copy commutes with the twist of
the first loop. A counit and a unit with a twist between give the copy, twist and product.

## Main results

* `BicatTwist.band_mul`, `BicatTwist.band_twist`, `BicatTwist.band_square`.
-/

namespace Canon.BicatTwist

open CategoryTheory Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {x y : B} {l : x ⟶ y} {r : y ⟶ x} {b : y ⟶ y}
  {T : r ≅ b ≫ r} {U : l ≫ b ≅ l} {d : 𝟙 y ≅ b ≫ b}

/-- A band on the left leg commutes with the multiplication. -/
theorem band_mul (σ : r ≫ l ⟶ 𝟙 y) (ξ : l ⟶ l) :
    (𝟙 ((l ≫ r) ≫ l ≫ r) ⊗≫ l ◁ σ ▷ r ⊗≫ 𝟙 (l ≫ r)) ≫ ξ ▷ r =
      ξ ▷ r ▷ (l ≫ r) ≫ (𝟙 ((l ≫ r) ≫ l ≫ r) ⊗≫ l ◁ σ ▷ r ⊗≫ 𝟙 (l ≫ r)) := by
  calc _ = 𝟙 _ ⊗≫ (l ◁ (σ ▷ r) ≫ ξ ▷ (𝟙 y ≫ r)) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- If a band, the counit and the unit are unchanged by twisting on the left, the twist of the
first loop commutes with their closure. -/
theorem band_twist (σ : r ≫ l ⟶ 𝟙 y) (κ : 𝟙 y ⟶ r ≫ l) (ξ : l ⟶ l)
    (hO : r ◁ ξ ≫ σ ≫ κ = T.hom ▷ l ≫ (α_ b r l).hom ≫ b ◁ (r ◁ ξ ≫ σ ≫ κ) ≫ (α_ b r l).inv ≫
      T.inv ▷ l) :
    ((l ≫ r) ◁ (ξ ▷ r) ≫ (𝟙 ((l ≫ r) ≫ l ≫ r) ⊗≫ l ◁ σ ▷ r ⊗≫ 𝟙 (l ≫ r)) ≫
        (𝟙 (l ≫ r) ⊗≫ l ◁ κ ▷ r ⊗≫ 𝟙 ((l ≫ r) ≫ l ≫ r))) ≫ (loopTwist T U).hom ▷ (l ≫ r) =
      (loopTwist T U).hom ▷ (l ≫ r) ≫
        ((l ≫ r) ◁ (ξ ▷ r) ≫ (𝟙 ((l ≫ r) ≫ l ≫ r) ⊗≫ l ◁ σ ▷ r ⊗≫ 𝟙 (l ≫ r)) ≫
          (𝟙 (l ≫ r) ⊗≫ l ◁ κ ▷ r ⊗≫ 𝟙 ((l ≫ r) ≫ l ≫ r))) := by
  let O := r ◁ ξ ≫ σ ≫ κ
  let M := 𝟙 ((l ≫ r) ≫ l ≫ r) ⊗≫ l ◁ (O ▷ r) ⊗≫ 𝟙 ((l ≫ r) ≫ l ≫ r)
  have hM : (l ≫ r) ◁ (ξ ▷ r) ≫ (𝟙 ((l ≫ r) ≫ l ≫ r) ⊗≫ l ◁ σ ▷ r ⊗≫ 𝟙 (l ≫ r)) ≫
      (𝟙 (l ≫ r) ⊗≫ l ◁ κ ▷ r ⊗≫ 𝟙 ((l ≫ r) ≫ l ≫ r)) = M := by
    dsimp only [M, O]; bicategory
  have hO' : O ≫ T.hom ▷ l = T.hom ▷ l ≫ (α_ b r l).hom ≫ b ◁ O ≫ (α_ b r l).inv := by
    conv_lhs => rw [show O = _ from hO]
    simp only [Category.assoc, O]
    rw [← comp_whiskerRight, T.inv_hom_id]
    simp
  rw [hM]
  simp only [loopTwist, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ l ◁ ((O ≫ T.hom ▷ l) ▷ r) ⊗≫ U.hom ▷ (r ≫ l ≫ r) ⊗≫ 𝟙 _ := by
        dsimp only [M]; bicategory
    _ = 𝟙 _ ⊗≫ l ◁ (T.hom ▷ (l ≫ r)) ⊗≫
        ((l ≫ b) ◁ (O ▷ r) ≫ U.hom ▷ ((r ≫ l) ≫ r)) ⊗≫ 𝟙 _ := by
        rw [hO']; bicategory
    _ = _ := by rw [whisker_exchange]; dsimp only [M]; bicategory

/-- The unit and the counit with a twist between, closed, are the copy, twist and product. -/
theorem band_square (hT : T.hom ≫ b ◁ T.hom = (λ_ r).inv ≫ d.hom ▷ r ≫ (α_ b b r).hom)
    {σ : r ≫ l ⟶ 𝟙 y}
    (hσ : r ◁ U.hom ≫ σ = 𝟙 _ ⊗≫ T.hom ▷ (l ≫ b) ⊗≫ b ◁ (σ ▷ b) ⊗≫ d.inv)
    (κ : 𝟙 y ⟶ r ≫ l) :
    ((ρ_ l).inv ≫ l ◁ ((κ ≫ T.hom ▷ l ≫ (α_ b r l).hom ≫ b ◁ σ) ≫ (ρ_ b).hom) ≫ U.hom) ▷ r =
      (𝟙 (l ≫ r) ⊗≫ l ◁ κ ▷ r ⊗≫ 𝟙 ((l ≫ r) ≫ l ≫ r)) ≫ (l ≫ r) ◁ (loopTwist T U).hom ≫
        (𝟙 ((l ≫ r) ≫ l ≫ r) ⊗≫ l ◁ σ ▷ r ⊗≫ 𝟙 (l ≫ r)) ≫ (loopTwist T U).hom := by
  set φ := (loopTwist T U).hom with hφ
  have hφ' : φ = l ◁ T.hom ≫ (α_ l b r).inv ≫ U.hom ▷ r := rfl
  symm
  calc _ = 𝟙 _ ⊗≫ l ◁ κ ▷ r ⊗≫ l ◁ (r ◁ φ ⊗≫ σ ▷ r ⊗≫ 𝟙 r) ⊗≫ φ := by bicategory
    _ = 𝟙 _ ⊗≫ l ◁ κ ▷ r ⊗≫ l ◁ (T.hom ▷ (l ≫ r)) ⊗≫ (l ≫ b) ◁ (σ ▷ r) ⊗≫
        l ◁ (T.inv ≫ T.hom) ⊗≫ U.hom ▷ r := by
        rw [hφ, twist_whisker_counit hT hσ, ← hφ, hφ']; bicategory
    _ = _ := by rw [T.inv_hom_id]; bicategory

end Canon.BicatTwist
