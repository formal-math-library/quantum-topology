/-
Maps at the bases of coupons given by identities.
-/
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.LegMaps

/-!
# Rescaled colours of coupons

The maps at the bases of coupons given by identities are identities, so that recolouring along
identities changes nothing but the colours of the coupons.

## Main results

* `StandardForms.SkeinBaseChange.baseMap_id`: the maps at a base given by identities.
-/

open CategoryTheory MonoidalCategory RibbonGraphB

universe v u

noncomputable section

namespace StandardForms.SkeinBaseChange

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The maps at a base of a coupon given by identities are identities. -/
theorem baseMap_id (Γ : RibbonGraphB) {X : Fin Γ.ribbons → C} (c : Fin Γ.coupons) (top : Bool) :
    baseMap Γ (fun r => 𝟙 (X r)) (fun r => 𝟙 (X r)) c top = 𝟙 _ := by
  suffices ∀ l, legsMap Γ (fun r => 𝟙 (X r)) (fun r => 𝟙 (X r)) (!top) l = 𝟙 _ from this _
  have hleg : ∀ b, legMap Γ (fun r => 𝟙 (X r)) (fun r => 𝟙 (X r)) (!top) b = 𝟙 _ := fun b => by
    unfold legMap
    split <;> simp [rightAdjointMate_id] <;> exact eqToHom_trans _ _
  intro l
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases l with
    | nil => exact hleg b
    | cons b' l =>
      change legMap Γ _ _ _ b ⊗ₘ legsMap Γ _ _ _ (b' :: l) = _
      rw [hleg, ih, id_tensorHom_id]
      rfl

end StandardForms.SkeinBaseChange

end
