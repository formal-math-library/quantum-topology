/-
The coevaluation of the twisted swapped pairing in the form of a ribbon category, the removal
of a kink, and a left closure as a right partial trace.
-/
import Canon.Lemmas.Pivotal.Ribbon

/-!
# The twisted swapped pairing: coevaluation and kinks

For an exact pairing `(X, X')` in a braided monoidal category and an automorphism `t` of `X`,
`Pivotal.twistedSwap X X' t` is a pairing `(X', X)` whose coevaluation is built from the inverse
braiding and the inverse of `t`.

* `Pivotal.twistedSwap_coevaluation_eq`: when the coevaluation of `(X, X')` is fixed by the
  double braiding followed by the square of `t` (as it is for the twist of a ribbon category,
  by `Pivotal.coevaluation_comp_monodromy_comp_sq`), this coevaluation is also the coevaluation
  of `(X, X')` followed by the braiding and `t`.
* `Pivotal.rightPartialTrace_braiding`: the right partial trace of the braiding of `X` with
  itself is `t`.
* `Pivotal.leftClosure_eq_rightPartialTrace_braiding`: closing the first tensor factor `X` of a
  morphism on the left, by the coevaluation of `(X, X')` followed by the braiding and `t`, is
  the right partial trace of the morphism conjugated by the braiding.
* `ModifiedTrace.coevaluation_comp_braiding_comp_twist`: for a ribbon structure `θ`, the
  coevaluation of `TensorCat.twistedPairing θ X` is the coevaluation of `X` followed by the
  braiding and the twist.
-/

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- If the coevaluation of a pairing `(X, X')` is fixed by the double braiding followed by
`t ⊗ t'`, and `t'` is the mate of `t`, then it is fixed by the double braiding followed by the
square of `t` on the first factor. -/
theorem coevaluation_comp_monodromy_comp_sq (X X' : C) [ExactPairing X X'] (t : X ⟶ X)
    (t' : X' ⟶ X') (h : η_ X X' ≫ monodromy X X' ≫ (t ⊗ₘ t') = η_ X X')
    (hmate : η_ X X' ≫ X ◁ t' = η_ X X' ≫ t ▷ X') :
    η_ X X' ≫ monodromy X X' ≫ (t ≫ t) ▷ X' = η_ X X' := by
  have hm : monodromy X X' ≫ t ▷ X' = t ▷ X' ≫ monodromy X X' :=
    (monodromy_naturality_left t X').symm
  have hm' : monodromy X X' ≫ X ◁ t' = X ◁ t' ≫ monodromy X X' :=
    (monodromy_naturality_right X t').symm
  calc
    _ = (η_ X X' ≫ t ▷ X') ≫ t ▷ X' ≫ monodromy X X' := by
      rw [comp_whiskerRight, reassoc_of% hm, hm]
      simp only [Category.assoc]
    _ = η_ X X' ≫ (X ◁ t' ≫ t ▷ X') ≫ monodromy X X' := by
      rw [← hmate]; simp only [Category.assoc]
    _ = η_ X X' ≫ monodromy X X' ≫ (t ⊗ₘ t') := by
      rw [tensorHom_def', reassoc_of% hm', hm]
      simp only [Category.assoc]
    _ = _ := h

/-- The coevaluation `𝟙 ⟶ X' ⊗ X` of the twisted swapped pairing, which is built from the
inverse braiding and the inverse of the automorphism `t`, is also the coevaluation of `(X, X')`
followed by the braiding and `t`, provided that the coevaluation of `(X, X')` is fixed by the
double braiding followed by the square of `t`. -/
theorem twistedSwap_coevaluation_eq (X X' : C) [ExactPairing X X'] (t : X ≅ X)
    (h : η_ X X' ≫ monodromy X X' ≫ (t.hom ≫ t.hom) ▷ X' = η_ X X') :
    @ExactPairing.coevaluation C _ _ X' X (twistedSwap X X' t) =
      η_ X X' ≫ (β_ X X').hom ≫ X' ◁ t.hom := by
  rw [twistedSwap_coevaluation, ← cancel_mono (X' ◁ t.hom ≫ (β_ X' X).hom)]
  calc
    _ = η_ X X' := by
      simp
    _ = η_ X X' ≫ monodromy X X' ≫ (t.hom ≫ t.hom) ▷ X' := h.symm
    _ = _ := by
      simp [monodromy]

/-- A kink is removed: closing the second strand of the braiding of `X` with itself by the
coevaluation and the swapped evaluation gives the identity of `X`. -/
theorem kink_eq_id (X X' : C) [ExactPairing X X'] :
    (ρ_ X).inv ≫ X ◁ η_ X X' ≫ (α_ X X X').inv ≫ (β_ X X).hom ▷ X' ≫ (α_ X X X').hom ≫
      X ◁ swapEvaluation X X' ≫ (ρ_ X).hom = 𝟙 X := by
  have hex : (α_ X X X').inv ≫ (β_ X X).hom ▷ X' ≫ (α_ X X X').hom ≫ X ◁ (β_ X X').hom =
      (β_ X (X ⊗ X')).hom ≫ (α_ X X' X).hom := by
    rw [braiding_tensor_right_hom]; simp
  calc
    _ = (ρ_ X).inv ≫ X ◁ η_ X X' ≫ ((α_ X X X').inv ≫ (β_ X X).hom ▷ X' ≫ (α_ X X X').hom ≫
          X ◁ (β_ X X').hom) ≫ X ◁ ε_ X X' ≫ (ρ_ X).hom := by
      simp [swapEvaluation]
    _ = (ρ_ X).inv ≫ (X ◁ η_ X X' ≫ (β_ X (X ⊗ X')).hom) ≫ (α_ X X' X).hom ≫ X ◁ ε_ X X' ≫
          (ρ_ X).hom := by
      rw [hex]; simp
    _ = (ρ_ X).inv ≫ (β_ X (𝟙_ C)).hom ≫ (η_ X X' ▷ X ≫ (α_ X X' X).hom ≫ X ◁ ε_ X X') ≫
          (ρ_ X).hom := by
      rw [braiding_naturality_right]; simp
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation]; simp

/-- The right partial trace of the braiding of `X` with itself, for the pairing twisted by an
automorphism `t` of `X`, is `t`. -/
theorem rightPartialTrace_braiding (X X' : C) [ExactPairing X X'] (t : X ≅ X) :
    @rightPartialTrace C _ _ X X' _ (twistedSwap X X' t) X X (β_ X X).hom = t.hom := by
  let _ := twistedSwap X X' t
  dsimp only [rightPartialTrace]
  rw [twistedSwap_evaluation]
  have hnat : (β_ X X).hom ▷ X' ≫ (α_ X X X').hom ≫ X ◁ t.hom ▷ X' =
      t.hom ▷ X ▷ X' ≫ (β_ X X).hom ▷ X' ≫ (α_ X X X').hom := by
    rw [← associator_naturality_middle, ← comp_whiskerRight_assoc, ← braiding_naturality_left,
      comp_whiskerRight_assoc]
  calc
    _ = (ρ_ X).inv ≫ X ◁ η_ X X' ≫ (α_ X X X').inv ≫ ((β_ X X).hom ▷ X' ≫ (α_ X X X').hom ≫
          X ◁ t.hom ▷ X') ≫ X ◁ swapEvaluation X X' ≫ (ρ_ X).hom := by
      simp
    _ = t.hom ≫ ((ρ_ X).inv ≫ X ◁ η_ X X' ≫ (α_ X X X').inv ≫ (β_ X X).hom ▷ X' ≫
          (α_ X X X').hom ≫ X ◁ swapEvaluation X X' ≫ (ρ_ X).hom) := by
      rw [hnat]
      simp only [Category.assoc]
      rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
        ← rightUnitor_inv_naturality_assoc]
    _ = _ := by
      rw [kink_eq_id, Category.comp_id]

/-- A strand `V` crossing a morphism `c : 𝟙 ⟶ A ⊗ B`: creating `A ⊗ B` on the right of `V` and
braiding `V` over `A` is the same as creating it on the left and braiding `V` under `B`. -/
theorem cup_comp_whiskerRight_braiding (A B V : C) (c : 𝟙_ C ⟶ A ⊗ B) :
    (ρ_ V).inv ≫ V ◁ c ≫ (α_ V A B).inv ≫ (β_ V A).hom ▷ B =
      (λ_ V).inv ≫ c ▷ V ≫ (α_ A B V).hom ≫ A ◁ (β_ V B).inv ≫ (α_ A V B).inv := by
  have h1 : (ρ_ V).inv ≫ V ◁ c ≫ (β_ V (A ⊗ B)).hom = (λ_ V).inv ≫ c ▷ V := by
    rw [braiding_naturality_right]; simp
  rw [braiding_tensor_right_hom] at h1
  rw [← cancel_mono ((α_ A V B).hom ≫ A ◁ (β_ V B).hom ≫ (α_ A B V).inv)]
  simp only [Category.assoc] at h1 ⊢
  rw [h1]
  simp

/-- Closing the first tensor factor `X` of `f : X ⊗ V ⟶ X ⊗ W` on the left, by the coevaluation
of `(X, X')` followed by the braiding and an automorphism `t` of `X`, and by the evaluation, is
the right partial trace, for the pairing twisted by `t`, of `f` conjugated by the braiding. -/
theorem leftClosure_eq_rightPartialTrace_braiding (X X' : C) [ExactPairing X X'] (t : X ≅ X)
    {V W : C} (f : X ⊗ V ⟶ X ⊗ W) :
    (λ_ V).inv ≫ (η_ X X' ≫ (β_ X X').hom ≫ X' ◁ t.hom) ▷ V ≫ (α_ X' X V).hom ≫ X' ◁ f ≫
        (α_ X' X W).inv ≫ ε_ X X' ▷ W ≫ (λ_ W).hom =
      @rightPartialTrace C _ _ X X' _ (twistedSwap X X' t) V W
        ((β_ V X).hom ≫ f ≫ (β_ W X).inv) := by
  let _ := twistedSwap X X' t
  dsimp only [rightPartialTrace]
  rw [twistedSwap_evaluation]
  -- the cap, with the strand `W` moved to its right
  have htop := whiskerLeft_braiding_comp_cap X X' W (t.hom ▷ X' ≫ swapEvaluation X X')
  -- the cup, with the strand `V` moved to its right
  have hbot := cup_comp_whiskerRight_braiding X X' V (η_ X X')
  -- the strand `X'` slides across `f`
  have hmid : f ▷ X' ≫ (β_ (X ⊗ W) X').hom = (β_ (X ⊗ V) X').hom ≫ X' ◁ f :=
    braiding_naturality_left f X'
  rw [braiding_tensor_left_hom, braiding_tensor_left_hom] at hmid
  have hmid' : f ▷ X' ≫ (α_ X W X').hom ≫ X ◁ (β_ W X').hom ≫ (α_ X X' W).inv =
      (α_ X V X').hom ≫ X ◁ (β_ V X').hom ≫ (α_ X X' V).inv ≫ (β_ X X').hom ▷ V ≫
        (α_ X' X V).hom ≫ X' ◁ f ≫ (α_ X' X W).inv ≫ (β_ X X').inv ▷ W := by
    rw [← cancel_mono ((β_ X X').hom ▷ W ≫ (α_ X' X W).hom)]
    simp only [Category.assoc] at hmid ⊢
    rw [hmid]
    simp
  -- the automorphism `t` moves around the loop through its mate
  have hev : (β_ X X').inv ≫ t.hom ▷ X' ≫ swapEvaluation X X' =
      rightMate X X' X X' t.hom ▷ X ≫ ε_ X X' := by
    rw [rightMate_evaluation]
    simp [swapEvaluation]
  have hcoev : η_ X X' ≫ (β_ X X').hom ≫ rightMate X X' X X' t.hom ▷ X =
      η_ X X' ≫ (β_ X X').hom ≫ X' ◁ t.hom := by
    rw [← braiding_naturality_right, ← Category.assoc, coevaluation_rightMate]
    simp
  symm
  calc
    _ = ((ρ_ V).inv ≫ V ◁ η_ X X' ≫ (α_ V X X').inv ≫ (β_ V X).hom ▷ X') ≫ f ▷ X' ≫
          (α_ X W X').hom ≫ ((α_ X W X').inv ≫ (β_ W X).inv ▷ X' ≫ (α_ W X X').hom ≫
            W ◁ (t.hom ▷ X' ≫ swapEvaluation X X') ≫ (ρ_ W).hom) := by
      simp
    _ = (λ_ V).inv ≫ η_ X X' ▷ V ≫ (α_ X X' V).hom ≫ X ◁ (β_ V X').inv ≫ (α_ X V X').inv ≫
          (f ▷ X' ≫ (α_ X W X').hom ≫ X ◁ (β_ W X').hom ≫ (α_ X X' W).inv) ≫
          (t.hom ▷ X' ≫ swapEvaluation X X') ▷ W ≫ (λ_ W).hom := by
      rw [hbot, ← htop]
      simp only [Category.assoc]
    _ = (λ_ V).inv ≫ (η_ X X' ≫ (β_ X X').hom) ▷ V ≫ (α_ X' X V).hom ≫ X' ◁ f ≫
          (α_ X' X W).inv ≫ ((β_ X X').inv ≫ t.hom ▷ X' ≫ swapEvaluation X X') ▷ W ≫
          (λ_ W).hom := by
      rw [hmid']
      simp
    _ = (λ_ V).inv ≫ (η_ X X' ≫ (β_ X X').hom) ▷ V ≫ (α_ X' X V).hom ≫
          (X' ◁ f ≫ rightMate X X' X X' t.hom ▷ (X ⊗ W)) ≫
          (α_ X' X W).inv ≫ ε_ X X' ▷ W ≫ (λ_ W).hom := by
      rw [hev]
      simp
    _ = (λ_ V).inv ≫ (η_ X X' ≫ (β_ X X').hom ≫ rightMate X X' X X' t.hom ▷ X) ▷ V ≫
          (α_ X' X V).hom ≫ X' ◁ f ≫ (α_ X' X W).inv ≫ ε_ X X' ▷ W ≫ (λ_ W).hom := by
      rw [whisker_exchange]
      simp
    _ = _ := by
      rw [hcoev]

end Pivotal

namespace ModifiedTrace

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A twist is the identity on the unit object. (This is also `TensorCat.IsTwist.app_unit`,
which lives in a file with many more imports.) -/
theorem twist_app_tensorUnit {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsTwist θ) :
    θ.hom.app (𝟙_ C) = 𝟙 (𝟙_ C) := by
  have hβ : (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 (𝟙_ C ⊗ 𝟙_ C) := by
    rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]
  have key : ∀ t : 𝟙_ C ⟶ 𝟙_ C, (λ_ (𝟙_ C)).hom ≫ t = (t ⊗ₘ t) ≫ (λ_ (𝟙_ C)).hom →
      t ≫ 𝟙 (𝟙_ C) = t ≫ t := by
    intro t ht
    rw [tensorHom_def, Category.assoc, leftUnitor_naturality, unitors_equal,
      rightUnitor_naturality_assoc] at ht
    exact (Category.comp_id _).trans ((cancel_epi (ρ_ (𝟙_ C)).hom).mp ht)
  have hnat : (λ_ (𝟙_ C)).hom ≫ θ.hom.app (𝟙_ C) =
      θ.hom.app (𝟙_ C ⊗ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom := θ.hom.naturality (λ_ (𝟙_ C)).hom
  rw [hθ (𝟙_ C) (𝟙_ C), hβ, Category.id_comp, Category.id_comp] at hnat
  exact ((cancel_epi (θ.hom.app (𝟙_ C))).mp (key _ hnat)).symm

variable [RightRigidCategory C]

/-- For a twist, the coevaluation of `X` is fixed by the double braiding followed by the twist
on both factors. -/
theorem coevaluation_comp_monodromy_comp_twist {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsTwist θ)
    (X : C) :
    η_ X Xᘁ ≫ Pivotal.monodromy X Xᘁ ≫ (θ.hom.app X ⊗ₘ θ.hom.app Xᘁ) = η_ X Xᘁ := by
  have h := θ.hom.naturality (η_ X Xᘁ)
  simp only [Functor.id_obj, Functor.id_map] at h
  rw [twist_app_tensorUnit hθ, Category.id_comp, hθ X Xᘁ] at h
  simpa [Pivotal.monodromy] using h

/-- For a ribbon structure `θ`, the coevaluation of `X` followed by the braiding and the twist
is the coevaluation of the pairing twisted by `θ`, which is built from the inverse braiding
and the inverse twist. -/
theorem coevaluation_comp_braiding_comp_twist {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)
    (X : C) :
    η_ X Xᘁ ≫ (β_ X Xᘁ).hom ≫ Xᘁ ◁ θ.hom.app X =
      @ExactPairing.coevaluation C _ _ Xᘁ X (TensorCat.twistedPairing θ X) := by
  have hmate : η_ X Xᘁ ≫ X ◁ θ.hom.app Xᘁ = η_ X Xᘁ ≫ θ.hom.app X ▷ Xᘁ := by
    have h := coevaluation_comp_rightAdjointMate (θ.hom.app X)
    rw [hθ.2 X] at h
    exact h
  exact (Pivotal.twistedSwap_coevaluation_eq X Xᘁ (θ.app X)
    (Pivotal.coevaluation_comp_monodromy_comp_sq X Xᘁ (θ.hom.app X) (θ.hom.app Xᘁ)
      (coevaluation_comp_monodromy_comp_twist hθ.1 X) hmate)).symm

end ModifiedTrace
