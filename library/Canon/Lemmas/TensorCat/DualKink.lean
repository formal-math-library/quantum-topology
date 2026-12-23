import Canon.Lemmas.Pivotal.Cabling
import Canon.Lemmas.Pivotal.CupSlide
import Canon.Lemmas.TensorCat.RibbonSpherical

/-!
# Kinks on the dual object

Let `(X, X')` be an exact pairing in a braided monoidal category, `t` an automorphism of `X`
and `t'` the automorphism of `X'` that is the mate of `t`.  With the pairing `(X', X)` twisted
by `t` (`Pivotal.twistedSwap X X' t`), the object `X'` has the two-sided dual `X`, and the
four kinks of `X'` (the left and right partial traces of the braiding of `X'` with itself and
of its inverse) are computed here; those of `X` are
`Pivotal.rightPartialTrace_braiding_self`, `Pivotal.leftPartialTrace_braiding_self`,
`Pivotal.leftPartialTrace_braiding_inv` and `TensorCat.braiding_inv_self_closed`.

* `Pivotal.leftPartialTrace_braiding_self_dual`, `Pivotal.rightPartialTrace_braiding_inv_self_dual`:
  the positive kink of `X'` closed on the left is `t'`, the negative kink closed on the right
  is its inverse.
* `Pivotal.rightPartialTrace_braiding_self_dual`, `Pivotal.leftPartialTrace_braiding_inv_self_dual`:
  the same for the other two kinks, when the twisted coevaluation, respectively evaluation,
  absorbs the double braiding as it does for a ribbon structure.

For a ribbon structure `θ` on a braided monoidal category with duals, with the pairings
`(X, Xᘁ)` and `TensorCat.twistedPairing θ X`:

* `TensorCat.IsRibbon.rightPartialTrace_braiding_inv_self`: the negative kink of `X` closed on
  the right is the inverse of `θ_X`;
* `TensorCat.IsRibbon.rightPartialTrace_braiding_self_dual`,
  `TensorCat.IsRibbon.leftPartialTrace_braiding_self_dual`: both positive kinks of `Xᘁ` are
  `θ_{Xᘁ}`;
* `TensorCat.IsRibbon.rightPartialTrace_braiding_inv_self_dual`,
  `TensorCat.IsRibbon.leftPartialTrace_braiding_inv_self_dual`: both negative kinks of `Xᘁ`
  are its inverse.
-/

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Mate

variable (X X' : C) [ExactPairing X X'] {t : X ≅ X} {t' : X' ≅ X'}

/-- If `t'` is the mate of `t`, then `t'⁻¹` slides through the coevaluation as `t⁻¹`. -/
theorem coevaluation_comp_whiskerLeft_inv_of_rightMate
    (hm : rightMate X X' X X' t.hom = t'.hom) :
    η_ X X' ≫ X ◁ t'.inv = η_ X X' ≫ t.inv ▷ X' := by
  have h := coevaluation_rightMate X X' X X' t.hom
  rw [hm] at h
  calc
    _ = (η_ X X' ≫ t.hom ▷ X') ≫ t.inv ▷ X' ≫ X ◁ t'.inv := by
      simp [← comp_whiskerRight_assoc]
    _ = η_ X X' ≫ (X ◁ t'.hom ≫ t.inv ▷ X') ≫ X ◁ t'.inv := by
      rw [← h]; simp only [Category.assoc]
    _ = _ := by
      rw [whisker_exchange]; simp [← MonoidalCategory.whiskerLeft_comp]

/-- If `t'` is the mate of `t`, then `t'⁻¹` slides through the evaluation as `t⁻¹`. -/
theorem whiskerRight_inv_comp_evaluation_of_rightMate
    (hm : rightMate X X' X X' t.hom = t'.hom) :
    t'.inv ▷ X ≫ ε_ X X' = X' ◁ t.inv ≫ ε_ X X' := by
  have h := rightMate_evaluation X X' X X' t.hom
  rw [hm] at h
  calc
    _ = t'.inv ▷ X ≫ X' ◁ t.inv ≫ X' ◁ t.hom ≫ ε_ X X' := by
      simp [← MonoidalCategory.whiskerLeft_comp_assoc]
    _ = (t'.inv ▷ X ≫ X' ◁ t.inv) ≫ t'.hom ▷ X ≫ ε_ X X' := by
      rw [h]; simp only [Category.assoc]
    _ = _ := by
      rw [← whisker_exchange]; simp [← comp_whiskerRight_assoc]

end Mate

variable [BraidedCategory C] (X X' : C) [ExactPairing X X'] (t : X ≅ X) (t' : X' ≅ X')

/-- The coevaluation of the pairing twisted by `t`, written with the braiding instead of its
inverse, when the coevaluation absorbs the double braiding and `t ⊗ t'`. -/
theorem twistedSwap_coevaluation_eq_of_monodromy (hm : rightMate X X' X X' t.hom = t'.hom)
    (hn : η_ X X' ≫ (β_ X X').hom ≫ (β_ X' X).hom ≫ t.hom ▷ X' ≫ X ◁ t'.hom = η_ X X') :
    η_ X X' ≫ (β_ X' X).inv ≫ X' ◁ t.inv = η_ X X' ≫ (β_ X X').hom ≫ X' ◁ t.hom := by
  have hm' := coevaluation_rightMate X X' X X' t.hom
  rw [hm] at hm'
  have h1 : η_ X X' ≫ t.hom ▷ X' ≫ t.hom ▷ X' ≫ (β_ X X').hom ≫ (β_ X' X).hom = η_ X X' := by
    calc
      _ = (η_ X X' ≫ t.hom ▷ X') ≫ t.hom ▷ X' ≫ (β_ X X').hom ≫ (β_ X' X).hom := by
        simp only [Category.assoc]
      _ = η_ X X' ≫ (β_ X X').hom ≫ (β_ X' X).hom ≫ t.hom ▷ X' ≫ X ◁ t'.hom := by
        rw [← hm']
        simp only [Category.assoc, braiding_naturality_left_assoc,
          braiding_naturality_right_assoc, braiding_naturality_right]
        rw [whisker_exchange]
      _ = _ := hn
  calc
    _ = (η_ X X' ≫ t.hom ▷ X' ≫ t.hom ▷ X' ≫ (β_ X X').hom ≫ (β_ X' X).hom) ≫
          (β_ X' X).inv ≫ X' ◁ t.inv := by
      rw [h1]
    _ = _ := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [braiding_naturality_left_assoc, braiding_naturality_left_assoc,
        ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp]
      simp

/-- The right partial trace of the braiding of the dual `X'` with itself, for the pairing
twisted by `t`, is the mate `t'` of `t`, when the twisted coevaluation can be written with the
braiding. -/
theorem rightPartialTrace_braiding_self_dual (hm : rightMate X X' X X' t.hom = t'.hom)
    (hη : η_ X X' ≫ (β_ X' X).inv ≫ X' ◁ t.inv = η_ X X' ≫ (β_ X X').hom ≫ X' ◁ t.hom) :
    @rightPartialTrace C _ _ X' X (twistedSwap X X' t) _ X' X' (β_ X' X').hom = t'.hom := by
  have hm' := rightMate_evaluation X X' X X' t.hom
  rw [hm] at hm'
  have hs := braiding_tensor_comp_whiskerLeft X' (ε_ X X')
  have hz := ExactPairing.coevaluation_evaluation X X'
  dsimp only [rightPartialTrace]
  rw [twistedSwap_coevaluation, Category.assoc, hη]
  calc
    _ = 𝟙 _ ⊗≫ X' ◁ (η_ X X' ≫ (β_ X X').hom) ⊗≫
          ((X' ⊗ X') ◁ t.hom ≫ (β_ X' X').hom ▷ X) ⊗≫ X' ◁ ε_ X X' ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ X' ◁ (η_ X X' ≫ (β_ X X').hom) ⊗≫ (β_ X' X').hom ▷ X ⊗≫
          X' ◁ (X' ◁ t.hom ≫ ε_ X X') ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ X' ◁ (η_ X X' ≫ (β_ X X').hom) ⊗≫ ((β_ X' X').hom ≫ X' ◁ t'.hom) ▷ X ⊗≫
          X' ◁ ε_ X X' ⊗≫ 𝟙 _ := by
      rw [← hm']; monoidal
    _ = 𝟙 _ ⊗≫ (X' ◁ (η_ X X' ≫ (β_ X X').hom) ≫ t'.hom ▷ (X' ⊗ X)) ⊗≫
          (β_ X' X').hom ▷ X ⊗≫ X' ◁ ε_ X X' ⊗≫ 𝟙 _ := by
      rw [← braiding_naturality_left]; monoidal
    _ = t'.hom ⊗≫ X' ◁ η_ X X' ⊗≫ (X' ◁ (β_ X X').hom ≫ (α_ X' X' X).inv ≫
          (β_ X' X').hom ▷ X ≫ (α_ X' X' X).hom ≫ X' ◁ ε_ X X') ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = t'.hom ⊗≫ (X' ◁ η_ X X' ≫ (α_ X' X X').inv ≫ ε_ X X' ▷ X') ⊗≫ 𝟙 _ := by
      rw [hs]; monoidal
    _ = t'.hom := by
      rw [hz]; monoidal

/-- The left partial trace of the braiding of the dual `X'` with itself, for the pairing
twisted by `t`, is the mate `t'` of `t`. -/
theorem leftPartialTrace_braiding_self_dual (hm : rightMate X X' X X' t.hom = t'.hom) :
    @leftPartialTrace C _ _ X' X (twistedSwap X X' t) _ X' X' (β_ X' X').hom = t'.hom := by
  have hm' := coevaluation_rightMate X X' X X' t.hom
  rw [hm] at hm'
  have hs := whiskerRight_comp_braiding_tensor X' (η_ X X')
  have hz := ExactPairing.coevaluation_evaluation X X'
  dsimp only [leftPartialTrace]
  rw [twistedSwap_evaluation]
  dsimp only [swapEvaluation]
  calc
    _ = 𝟙 _ ⊗≫ η_ X X' ▷ X' ⊗≫ (X ◁ (β_ X' X').hom ≫ t.hom ▷ (X' ⊗ X')) ⊗≫
          ((β_ X X').hom ≫ ε_ X X') ▷ X' ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (η_ X X' ≫ t.hom ▷ X') ▷ X' ⊗≫ X ◁ (β_ X' X').hom ⊗≫
          ((β_ X X').hom ≫ ε_ X X') ▷ X' ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ η_ X X' ▷ X' ⊗≫ X ◁ (t'.hom ▷ X' ≫ (β_ X' X').hom) ⊗≫
          ((β_ X X').hom ≫ ε_ X X') ▷ X' ⊗≫ 𝟙 _ := by
      rw [← hm']; monoidal
    _ = 𝟙 _ ⊗≫ η_ X X' ▷ X' ⊗≫ X ◁ (β_ X' X').hom ⊗≫
          ((X ⊗ X') ◁ t'.hom ≫ ((β_ X X').hom ≫ ε_ X X') ▷ X') ⊗≫ 𝟙 _ := by
      rw [braiding_naturality_left]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ X X' ▷ X' ≫ (α_ X X' X').hom ≫ X ◁ (β_ X' X').hom ≫ (α_ X X' X').inv ≫
          (β_ X X').hom ▷ X') ⊗≫ ε_ X X' ▷ X' ⊗≫ t'.hom := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (X' ◁ η_ X X' ≫ (α_ X' X X').inv ≫ ε_ X X' ▷ X') ⊗≫ t'.hom := by
      rw [hs]; monoidal
    _ = t'.hom := by
      rw [hz]; monoidal

/-- The right partial trace of the inverse braiding of the dual `X'` with itself, for the
pairing twisted by `t`, is the inverse of the mate `t'` of `t`. -/
theorem rightPartialTrace_braiding_inv_self_dual (hm : rightMate X X' X X' t.hom = t'.hom) :
    @rightPartialTrace C _ _ X' X (twistedSwap X X' t) _ X' X' (β_ X' X').inv = t'.inv := by
  have hm' := whiskerRight_inv_comp_evaluation_of_rightMate X X' hm
  have hs := braiding_inv_tensor_comp_whiskerLeft X' (ε_ X X')
  have hz := ExactPairing.coevaluation_evaluation X X'
  dsimp only [rightPartialTrace]
  rw [twistedSwap_coevaluation]
  calc
    _ = 𝟙 _ ⊗≫ X' ◁ (η_ X X' ≫ (β_ X' X).inv) ⊗≫
          ((X' ⊗ X') ◁ t.inv ≫ (β_ X' X').inv ▷ X) ⊗≫ X' ◁ ε_ X X' ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ X' ◁ (η_ X X' ≫ (β_ X' X).inv) ⊗≫ (β_ X' X').inv ▷ X ⊗≫
          X' ◁ (X' ◁ t.inv ≫ ε_ X X') ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ X' ◁ (η_ X X' ≫ (β_ X' X).inv) ⊗≫ ((β_ X' X').inv ≫ X' ◁ t'.inv) ▷ X ⊗≫
          X' ◁ ε_ X X' ⊗≫ 𝟙 _ := by
      rw [← hm']; monoidal
    _ = 𝟙 _ ⊗≫ (X' ◁ (η_ X X' ≫ (β_ X' X).inv) ≫ t'.inv ▷ (X' ⊗ X)) ⊗≫
          (β_ X' X').inv ▷ X ⊗≫ X' ◁ ε_ X X' ⊗≫ 𝟙 _ := by
      rw [← braiding_inv_naturality_left]; monoidal
    _ = t'.inv ⊗≫ X' ◁ η_ X X' ⊗≫ (X' ◁ (β_ X' X).inv ≫ (α_ X' X' X).inv ≫
          (β_ X' X').inv ▷ X ≫ (α_ X' X' X).hom ≫ X' ◁ ε_ X X') ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = t'.inv ⊗≫ (X' ◁ η_ X X' ≫ (α_ X' X X').inv ≫ ε_ X X' ▷ X') ⊗≫ 𝟙 _ := by
      rw [hs]; monoidal
    _ = t'.inv := by
      rw [hz]; monoidal

/-- The left partial trace of the inverse braiding of the dual `X'` with itself, for the
pairing twisted by `t`, is the inverse of the mate `t'` of `t`, when the twisted evaluation
can be written with the inverse braiding. -/
theorem leftPartialTrace_braiding_inv_self_dual (hm : rightMate X X' X X' t.hom = t'.hom)
    (hε : t.hom ▷ X' ≫ (β_ X X').hom ≫ ε_ X X' = t.inv ▷ X' ≫ (β_ X' X).inv ≫ ε_ X X') :
    @leftPartialTrace C _ _ X' X (twistedSwap X X' t) _ X' X' (β_ X' X').inv = t'.inv := by
  have hm' := coevaluation_comp_whiskerLeft_inv_of_rightMate X X' hm
  have hs := whiskerRight_comp_braiding_inv_tensor X' (η_ X X')
  have hz := ExactPairing.coevaluation_evaluation X X'
  dsimp only [leftPartialTrace]
  rw [twistedSwap_evaluation]
  dsimp only [swapEvaluation]
  rw [hε]
  calc
    _ = 𝟙 _ ⊗≫ η_ X X' ▷ X' ⊗≫ (X ◁ (β_ X' X').inv ≫ t.inv ▷ (X' ⊗ X')) ⊗≫
          ((β_ X' X).inv ≫ ε_ X X') ▷ X' ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (η_ X X' ≫ t.inv ▷ X') ▷ X' ⊗≫ X ◁ (β_ X' X').inv ⊗≫
          ((β_ X' X).inv ≫ ε_ X X') ▷ X' ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ η_ X X' ▷ X' ⊗≫ X ◁ (t'.inv ▷ X' ≫ (β_ X' X').inv) ⊗≫
          ((β_ X' X).inv ≫ ε_ X X') ▷ X' ⊗≫ 𝟙 _ := by
      rw [← hm']; monoidal
    _ = 𝟙 _ ⊗≫ η_ X X' ▷ X' ⊗≫ X ◁ (β_ X' X').inv ⊗≫
          ((X ⊗ X') ◁ t'.inv ≫ ((β_ X' X).inv ≫ ε_ X X') ▷ X') ⊗≫ 𝟙 _ := by
      rw [braiding_inv_naturality_left]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ X X' ▷ X' ≫ (α_ X X' X').hom ≫ X ◁ (β_ X' X').inv ≫ (α_ X X' X').inv ≫
          (β_ X' X).inv ▷ X') ⊗≫ ε_ X X' ▷ X' ⊗≫ t'.inv := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (X' ◁ η_ X X' ≫ (α_ X' X X').inv ≫ ε_ X X' ▷ X') ⊗≫ t'.inv := by
      rw [hs]; monoidal
    _ = t'.inv := by
      rw [hz]; monoidal

end Pivotal

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- For a ribbon structure `θ`, the evaluation `X ⊗ Xᘁ ⟶ 𝟙` of the pairing twisted by `θ` is
also the inverse of `θ_X`, the inverse braiding and the evaluation of `X`. -/
theorem IsRibbon.twistedPairing_evaluation_eq (h : IsRibbon θ) (X : C) :
    (θ.app X).hom ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C) =
      (θ.app X).inv ▷ (Xᘁ : C) ≫ (β_ (Xᘁ : C) X).inv ≫ ε_ X (Xᘁ : C) := by
  rw [Pivotal.braiding_inv_comp_evaluation_of_twist X (Xᘁ : C) (θ.app X) (θ.hom.app (Xᘁ : C))
    (h.1.whiskerRight_app_comp_monodromy_comp_evaluation X (Xᘁ : C))
    (h.whiskerRight_app_comp_evaluation X (Xᘁ : C)), inv_hom_whiskerRight_assoc]

/-- For a ribbon structure `θ`, the coevaluation `𝟙 ⟶ Xᘁ ⊗ X` of the pairing twisted by `θ` is
also the coevaluation of `X`, the braiding and `θ_X`. -/
theorem IsRibbon.twistedPairing_coevaluation_eq (h : IsRibbon θ) (X : C) :
    η_ X (Xᘁ : C) ≫ (β_ (Xᘁ : C) X).inv ≫ (Xᘁ : C) ◁ (θ.app X).inv =
      η_ X (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫ (Xᘁ : C) ◁ (θ.app X).hom := by
  refine Pivotal.twistedSwap_coevaluation_eq_of_monodromy X (Xᘁ : C) (θ.app X)
    (θ.app (Xᘁ : C)) (h.rightMate_app X (Xᘁ : C)) ?_
  have hn := θ.hom.naturality (η_ X (Xᘁ : C))
  rw [h.1.app_unit, h.1 X (Xᘁ : C), tensorHom_def] at hn
  exact hn.trans (Category.id_comp _)

/-- For a ribbon structure `θ`, the right partial trace of the inverse braiding of `X` with
itself, for the chosen dual and the twisted pairing, is the inverse of `θ_X`. -/
theorem IsRibbon.rightPartialTrace_braiding_inv_self (h : IsRibbon θ) (X : C) :
    @Pivotal.rightPartialTrace C _ _ X Xᘁ _ (twistedPairing θ X) X X (β_ X X).inv =
      θ.inv.app X :=
  braiding_inv_self_closed X (θ.app X)
    (monodromy_comp_evaluation_of_iso X (θ.app X) (θ.app (Xᘁ : C))
      (h.1.whiskerRight_app_comp_monodromy_comp_evaluation X (Xᘁ : C))
      (h.whiskerRight_app_comp_evaluation X (Xᘁ : C)))

/-- For a ribbon structure `θ`, the right partial trace of the braiding of `Xᘁ` with itself,
for the two-sided dual `X` of `Xᘁ` given by the twisted pairing, is `θ_{Xᘁ}`. -/
theorem IsRibbon.rightPartialTrace_braiding_self_dual (h : IsRibbon θ) (X : C) :
    @Pivotal.rightPartialTrace C _ _ Xᘁ X (twistedPairing θ X) _ Xᘁ Xᘁ (β_ (Xᘁ : C) Xᘁ).hom =
      θ.hom.app Xᘁ :=
  Pivotal.rightPartialTrace_braiding_self_dual X (Xᘁ : C) (θ.app X) (θ.app (Xᘁ : C))
    (h.rightMate_app X (Xᘁ : C)) (h.twistedPairing_coevaluation_eq X)

/-- For a ribbon structure `θ`, the left partial trace of the braiding of `Xᘁ` with itself,
for the two-sided dual `X` of `Xᘁ` given by the twisted pairing, is `θ_{Xᘁ}`. -/
theorem IsRibbon.leftPartialTrace_braiding_self_dual (h : IsRibbon θ) (X : C) :
    @Pivotal.leftPartialTrace C _ _ Xᘁ X (twistedPairing θ X) _ Xᘁ Xᘁ (β_ (Xᘁ : C) Xᘁ).hom =
      θ.hom.app Xᘁ :=
  Pivotal.leftPartialTrace_braiding_self_dual X (Xᘁ : C) (θ.app X) (θ.app (Xᘁ : C))
    (h.rightMate_app X (Xᘁ : C))

/-- For a ribbon structure `θ`, the right partial trace of the inverse braiding of `Xᘁ` with
itself, for the two-sided dual `X` of `Xᘁ` given by the twisted pairing, is the inverse of
`θ_{Xᘁ}`. -/
theorem IsRibbon.rightPartialTrace_braiding_inv_self_dual (h : IsRibbon θ) (X : C) :
    @Pivotal.rightPartialTrace C _ _ Xᘁ X (twistedPairing θ X) _ Xᘁ Xᘁ (β_ (Xᘁ : C) Xᘁ).inv =
      θ.inv.app Xᘁ :=
  Pivotal.rightPartialTrace_braiding_inv_self_dual X (Xᘁ : C) (θ.app X) (θ.app (Xᘁ : C))
    (h.rightMate_app X (Xᘁ : C))

/-- For a ribbon structure `θ`, the left partial trace of the inverse braiding of `Xᘁ` with
itself, for the two-sided dual `X` of `Xᘁ` given by the twisted pairing, is the inverse of
`θ_{Xᘁ}`. -/
theorem IsRibbon.leftPartialTrace_braiding_inv_self_dual (h : IsRibbon θ) (X : C) :
    @Pivotal.leftPartialTrace C _ _ Xᘁ X (twistedPairing θ X) _ Xᘁ Xᘁ (β_ (Xᘁ : C) Xᘁ).inv =
      θ.inv.app Xᘁ :=
  Pivotal.leftPartialTrace_braiding_inv_self_dual X (Xᘁ : C) (θ.app X) (θ.app (Xᘁ : C))
    (h.rightMate_app X (Xᘁ : C)) (h.twistedPairing_evaluation_eq X)

end TensorCat
