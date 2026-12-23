/-
A bimodule of the toric code with two left actions.
-/
import Canon.Lemmas.Published5.ToCentre
import Canon.Lemmas.TensorCat.ToricRep
import Canon.TensorCat.RightModule.Monoidal

/-!
# A bimodule of the toric code with two left actions

In the toric code the right module `TensorCat.ToricRep.fluxMod` over the algebra `𝟙 ⊕ e` is a
bimodule in two ways: the algebra can act from the left through the braiding or through the inverse
braiding.  The two left actions differ, as the module is not local.

## Main definitions

* `Published5.fluxBimod`, `Published5.fluxBimodInv`: the two bimodules, over the algebra underlying
  `Published5.toCentre chargeAlg`.
-/

open CategoryTheory MonoidalCategory MonObj TensorCat TensorCat.ToricRep DrinfeldCenter
open scoped CategoryTheory.Obj

namespace Published5

/-- The right module `fluxMod` over the algebra `𝟙 ⊕ e` of the toric code. -/
noncomputable def fluxRight : RightMod chargeAlg :=
  ⟨fluxMod, fluxAct, fluxAct_one, fluxAct_mul⟩

/-- The algebra `𝟙 ⊕ e` of the toric code is commutative for the reverse braiding. -/
theorem isCommMonObj_reverse_chargeAlg :
    @IsCommMonObj ToricRep _ _ (reverseBraiding ToricRep) chargeAlg _ :=
  @IsCommMonObj.mk ToricRep _ _ (reverseBraiding ToricRep) chargeAlg _
    ((Iso.inv_comp_eq (β_ chargeAlg chargeAlg)).2 (IsCommMonObj.mul_comm chargeAlg).symm)

/-- The right module `fluxMod` with the left action through the braiding. -/
noncomputable def fluxBimod :
    Bimod (Mon.mk ((forget ToricRep).obj (toCentre chargeAlg)))
      (Mon.mk ((forget ToricRep).obj (toCentre chargeAlg))) :=
  bimodToCentre fluxRight.toBimod

/-- The right module `fluxMod` with the left action through the inverse braiding. -/
noncomputable def fluxBimodInv :
    Bimod (Mon.mk ((forget ToricRep).obj (toCentre chargeAlg)))
      (Mon.mk ((forget ToricRep).obj (toCentre chargeAlg))) :=
  bimodToCentre (@RightMod.toBimod ToricRep _ _ (reverseBraiding ToricRep) chargeAlg _
    isCommMonObj_reverse_chargeAlg fluxRight)

/-- The two left actions on `fluxMod` differ. -/
theorem braiding_act_ne_inv :
    (β_ chargeAlg fluxMod).hom ≫ fluxAct ≠ (β_ fluxMod chargeAlg).inv ≫ fluxAct := fun h =>
  fluxAct_not_local (by rw [h, Iso.hom_inv_id_assoc])

/-- The identity map of right modules between the two bimodules does not commute with the left
actions. -/
theorem exists_right_not_left :
    ∃ f : fluxBimod.X ⟶ fluxBimodInv.X,
      fluxBimod.actRight ≫ f = f ▷ (forget ToricRep).obj (toCentre chargeAlg) ≫
          fluxBimodInv.actRight ∧
        fluxBimod.actLeft ≫ f ≠ (forget ToricRep).obj (toCentre chargeAlg) ◁ f ≫
          fluxBimodInv.actLeft := by
  refine ⟨𝟙 fluxMod, ?_, fun h => braiding_act_ne_inv ?_⟩
  · exact (Category.comp_id fluxAct).trans
      ((congrArg (· ≫ fluxAct) (id_whiskerRight fluxMod chargeAlg)).trans
        (Category.id_comp fluxAct)).symm
  · exact (Category.comp_id ((β_ chargeAlg fluxMod).hom ≫ fluxAct)).symm.trans (h.trans
      ((congrArg (· ≫ (β_ fluxMod chargeAlg).inv ≫ fluxAct)
        (MonoidalCategory.whiskerLeft_id chargeAlg fluxMod)).trans (Category.id_comp _)))

end Published5
