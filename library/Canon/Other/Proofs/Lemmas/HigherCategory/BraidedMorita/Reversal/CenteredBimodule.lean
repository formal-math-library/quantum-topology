import Canon.Other.Proofs.HigherCategory.BraidedMorita.Fusion
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BimoduleActions
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Reversal.Centered

/-!
# Centred bimodules under reversal

A centred bimodule from `C` to `D`, for `A`-`B`-central algebras, is a centred bimodule from the
opposite of `D` to the opposite of `C`, for `B`-`A`-central algebras, and conversely.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite

namespace Canon

universe w v u

attribute [local instance] monoidalOppositePreadditive monoidalOppositeLinear
  monoidalOppositeMonoidalPreadditive monoidalOppositeMonoidalLinear

namespace CenteredBimodule

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, v, u} k} {C D : CentralAlgebra A B}

/-- A centred bimodule from `C` to `D` as one from the opposite of `D` to the opposite of `C`. -/
noncomputable def mop (M : CenteredBimodule C D) : CenteredBimodule D.mop C.mop :=
  letI : MonoidalLeftAction D.carrierᴹᵒᵖ M.carrier :=
    MonoidalLeftAction.monoidalOppositeLeftAction D.carrier M.carrier
  letI : MonoidalRightAction C.carrierᴹᵒᵖ M.carrier :=
    MonoidalRightAction.monoidalOppositeRightAction C.carrier M.carrier
  { toPresentableLinearCategory := M.toPresentableLinearCategory
    leftAction := MonoidalLeftAction.monoidalOppositeLeftAction D.carrier M.carrier
    rightAction := MonoidalRightAction.monoidalOppositeRightAction C.carrier M.carrier
    bimodule := BimoduleCategory.mop k C.carrier D.carrier M.carrier
    preservesColimits_left := fun d ↦ M.preservesColimits_right d.unmop
    preservesColimits_left' := fun m ↦
      have := M.preservesColimits_right' m
      inferInstanceAs (PreservesColimitsOfSize.{v, v}
        ((mopEquiv D.carrier).inverse ⋙ MonoidalRightAction.actionLeft D.carrier m))
    preservesColimits_right := fun c ↦ M.preservesColimits_left c.unmop
    preservesColimits_right' := fun m ↦
      have := M.preservesColimits_left' m
      inferInstanceAs (PreservesColimitsOfSize.{v, v}
        ((mopEquiv C.carrier).inverse ⋙ MonoidalLeftAction.actionRight C.carrier m))
    centeredLeft := M.centeredRight.mop
    centeredRight := M.centeredLeft.mopInv }

/-- A centred bimodule between opposites, read between the original central algebras. -/
noncomputable def unmop (N : CenteredBimodule D.mop C.mop) : CenteredBimodule C D :=
  letI : MonoidalLeftAction D.carrierᴹᵒᵖ N.carrier := N.leftAction
  letI : MonoidalRightAction C.carrierᴹᵒᵖ N.carrier := N.rightAction
  letI : BimoduleCategory k D.carrierᴹᵒᵖ C.carrierᴹᵒᵖ N.carrier := N.bimodule
  { toPresentableLinearCategory := N.toPresentableLinearCategory
    leftAction := MonoidalLeftAction.leftActionOfMonoidalOppositeRightAction C.carrier N.carrier
    rightAction := MonoidalRightAction.rightActionOfMonoidalOppositeLeftAction D.carrier N.carrier
    bimodule := BimoduleCategory.unmop k C.carrier D.carrier N.carrier
    preservesColimits_left := fun c ↦ N.preservesColimits_right (MonoidalOpposite.mop c)
    preservesColimits_left' := fun m ↦
      have : PreservesColimitsOfSize.{v, v}
          (MonoidalRightAction.actionLeft C.carrierᴹᵒᵖ m) := N.preservesColimits_right' m
      inferInstanceAs (PreservesColimitsOfSize.{v, v}
        ((mopEquiv C.carrier).functor ⋙ MonoidalRightAction.actionLeft C.carrierᴹᵒᵖ m))
    preservesColimits_right := fun d ↦ N.preservesColimits_left (MonoidalOpposite.mop d)
    preservesColimits_right' := fun m ↦
      have : PreservesColimitsOfSize.{v, v}
          (MonoidalLeftAction.actionRight D.carrierᴹᵒᵖ m) := N.preservesColimits_left' m
      inferInstanceAs (PreservesColimitsOfSize.{v, v}
        ((mopEquiv D.carrier).functor ⋙ MonoidalLeftAction.actionRight D.carrierᴹᵒᵖ m))
    centeredLeft := CenteredStructure.unmopInv N.centeredRight
    centeredRight := CenteredStructure.unmop N.centeredLeft }

end CenteredBimodule

section

variable {k : Type w} [Field k] {A B : BraidedTensorCat.{w, v, u} k} {C D : CentralAlgebra A B}

/-- Reversal keeps a centred bimodule finite semisimple. -/
theorem CenteredBimodule.IsFiniteSemisimple.unmop {N : CenteredBimodule D.mop C.mop}
    (h : N.IsFiniteSemisimple) : N.unmop.IsFiniteSemisimple := h

/-- Reversal keeps a centred bimodule finite semisimple. -/
theorem CenteredBimodule.IsFiniteSemisimple.mop {M : CenteredBimodule C D}
    (h : M.IsFiniteSemisimple) : M.mop.IsFiniteSemisimple := h

end

end Canon
