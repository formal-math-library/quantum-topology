import Canon.BraidedDualizability.Base.Proofs.Bimodule
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BimoduleComposite.OuterActions

/-!
# The outer actions on a relative Deligne–Kelly product

An official composite `PrTensor.BimodCatB.Composite L R Q` of bimodule categories is a balanced
functor to a bimodule category `Q` that commutes with the outer actions. In the proofs the outer
actions are extended from `L` and `R` to their balanced Deligne–Kelly product. The product with
these actions is a composite, and every composite is equivalent to it.

## Main definitions

* `Published3.Links.outerBimod`: the product with its outer actions, as a bimodule category.
* `Published3.Links.outerComposite`: the composite that it presents.

## Main results

* `Published3.Links.rightAction_outerBimod`, `Published3.Links.bimoduleCategory_outerBimod`,
  `Published3.Links.bimodComposite_outerComposite`: its right action, its middle isomorphisms and
  its balanced functor with the lineators are those of the proofs.
* `Published3.Links.exists_hom_outerBimod`: every composite is equivalent to it.
-/

universe u

noncomputable section

open CategoryTheory MonoidalCategory Canon Canon.Bridge.PrTensorCells BraidedDualizability
open scoped MonoidalLeftAction MonoidalRightAction

namespace Published3.Links

attribute [local instance] BalancedPair.leftAction BalancedPair.rightAction
  MonoidalLeftAction.monoidalOppositeLeftAction bimoduleCategory

variable {k : Type u} [Field k] {C D E : PrTensor.TensCat k} {L : PrTensor.BimodCatB C D}
  {R : PrTensor.BimodCatB D E} {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]

/-- Acting from the right by a fixed object is additive. -/
local instance (d : D.carrier) : (MonoidalRightAction.actionRight L.carrier d).Additive :=
  (L.rightAction_bilinear.1 d).1

/-- Acting from the right by a fixed object is linear. -/
local instance (d : D.carrier) : (MonoidalRightAction.actionRight L.carrier d).Linear k :=
  (L.rightAction_bilinear.1 d).2.1

/-- Acting from the left by a fixed object is additive. -/
local instance (d : D.carrier) : (MonoidalLeftAction.actionLeft R.carrier d).Additive :=
  (R.leftAction_bilinear.1 d).1

/-- Acting from the left by a fixed object is linear. -/
local instance (d : D.carrier) : (MonoidalLeftAction.actionLeft R.carrier d).Linear k :=
  (R.leftAction_bilinear.1 d).2.1

variable {B : Canon.BalancedFunctor k D.carrier L.carrier R.carrier P}
  (h : B.IsBalancedDeligneKellyProduct)
  (l : ActionExtension (BalancedPair.extend B) (cocontinuousLinearFunctors k P P) C.carrier)
  (r : ActionExtension (BalancedPair.extend B) (cocontinuousLinearFunctors k P P) E.carrierᴹᵒᵖ)

/-- A balanced Deligne–Kelly product with its outer actions, as a bimodule category. -/
def outerBimod : PrTensor.BimodCatB C E :=
  letI := l.toAction h.restrictsUniquely
  letI := h.outerRightAction r
  bimodBack
    { carrier := P
      isLocallyPresentable := h.isLocallyPresentable
      leftAction := l.toAction h.restrictsUniquely
      rightAction := h.outerRightAction r
      bimodule := h.outerBimodule
        (fun m => isCocontinuousLinear_iff.1 (L.leftAction_bilinear.2 m))
        (fun n => isCocontinuousLinear_iff.1 (R.rightAction_bilinear.2 n)) l r
      preservesColimits_left := fun c => (l.mem c).3
      preservesColimits_left' := fun p => (h.isCocontinuousLinear_outer_actionRight
        (fun m => isCocontinuousLinear_iff.1 (L.leftAction_bilinear.2 m)) l p).3
      preservesColimits_right := fun e => (r.mem (.mop e)).3
      preservesColimits_right' := fun p => (h.isCocontinuousLinear_outer_actionLeft
        (fun n => isCocontinuousLinear_iff.1 (R.rightAction_bilinear.2 n)) r p).3 }

/-- The balanced functor of a balanced Deligne–Kelly product, with the lineators of the outer
actions, as a bimodule balanced functor to an official bimodule category. -/
abbrev outerPairing : BimoduleBalancedFunctor k (tens C).carrier (tens D).carrier (tens E).carrier
    (bimod L).carrier (bimod R).carrier (bimod (outerBimod h l r)).carrier :=
  h.outerBalanced (fun m => isCocontinuousLinear_iff.1 (L.leftAction_bilinear.2 m))
    (fun n => isCocontinuousLinear_iff.1 (R.rightAction_bilinear.2 n)) l r

/-- The balanced functor of a balanced Deligne–Kelly product presents the product with its outer
actions as a composite. -/
def outerComposite : PrTensor.BimodCatB.Composite L R (outerBimod h l r) :=
  bimodCompositeBack (outerPairing h l r) h

/-- The right action on the product is the outer right action of the proofs. -/
theorem rightAction_outerBimod : (outerBimod h l r).rightAction = h.outerRightAction r :=
  rfl

/-- The middle isomorphisms of the product are those by which the two outer actions commute in the
proofs. -/
theorem bimoduleCategory_outerBimod :
    bimoduleCategory (outerBimod h l r) = h.outerBimodule
      (fun m => isCocontinuousLinear_iff.1 (L.leftAction_bilinear.2 m))
      (fun n => isCocontinuousLinear_iff.1 (R.rightAction_bilinear.2 n)) l r :=
  rfl

/-- The balanced functor of the composite, with its lineators, is the one of the proofs. -/
theorem bimodComposite_outerComposite :
    bimodComposite (outerComposite h l r) = outerPairing h l r :=
  rfl

/-- **Composites are products with their outer actions.** Every official composite is equivalent to
the balanced Deligne–Kelly product with the outer actions of the proofs, by a bimodule functor
compatible with the two balanced functors and their lineators. -/
theorem exists_hom_outerBimod {Q : PrTensor.BimodCatB C E}
    (c : PrTensor.BimodCatB.Composite L R Q) :
    ∃ H : outerBimod h l r ⟶ Q,
      TensorCat.IsInducedFunctor (outerComposite h l r).functor c.functor
        (𝟙 L : L ⟶ L).toBimoduleFunctor (𝟙 R : R ⟶ R).toBimoduleFunctor H.toBimoduleFunctor ∧
      H.toBimoduleFunctor.toFunctor.IsEquivalence :=
  (outerComposite h l r).exists_hom_isEquivalence c

end Published3.Links
