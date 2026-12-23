/-
The comparison equivalence of the constant homomorphism at the unit category.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.ConstantTheory.Chi

/-!
# The comparison equivalence of the constant homomorphism

* `ShortProofs.TuraevViroConstant.constChi`: the comparison and its inverse as an equivalence.
-/

universe w₁ v₁ u₁ v u

open CategoryTheory Bicategory Limits TensorCat TensorComparison
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans
open CategoryTheory.FinSemisimpleLinCat
open CategoryTheory.FinSemisimpleLinCat.Deligne hiding unitCat one Line isLinearDense_one denseLeft
  pureLeft
open BordismPresentation.DeligneUnit

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace ShortProofs.TuraevViroConstant

variable (k : Type) [Field k] [IsAlgClosed k] (M : SymMonBicat.{w₁, v₁, u₁})

/-- The comparison as an equivalence. -/
def constChi : Bicategory.Equivalence (constSource.{w₁, v₁, u₁, v, u} k M)
    (constTarget.{w₁, v₁, u₁, v, u} k M) where
  hom := constChiHom k M
  inv := constChiInv k M
  unit := Pseudofunctor.StrongTrans.isoMk (fun _ => constUnitCell k) (fun {a b} f => by
    change tensorHom (𝟙 (unitCat.{v, u} k)) (𝟙 (unitCat.{v, u} k)) ◁ (constUnitCell k).hom ≫
        ((α_ _ _ _).inv ≫ (constChiCell k).hom ▷ leftInvHom (unitCat.{v, u} k) ≫ (α_ _ _ _).hom ≫
          leftHom (unitCat.{v, u} k) ◁ (constChiInvCell k).hom ≫ (α_ _ _ _).inv) =
      ((ρ_ _).hom ≫ (λ_ _).inv) ≫
        (constUnitCell k).hom ▷ tensorHom (𝟙 (unitCat.{v, u} k)) (𝟙 (unitCat.{v, u} k))
    refine EqAlong.ext (denseOnePoint₂ k) ?_ ?_ <;>
    repeat' first
      | with_reducible exact eqAlong_id _ _
      | with_reducible exact eqAlong_refl _ _
      | with_reducible exact eqAlong_associator _ _ _ _
      | with_reducible exact eqAlong_associator_inv _ _ _ _
      | with_reducible exact eqAlong_leftUnitor _ _
      | with_reducible exact eqAlong_leftUnitor_inv _ _
      | with_reducible exact eqAlong_rightUnitor _ _
      | with_reducible exact eqAlong_rightUnitor_inv _ _
      | with_reducible exact eqAlong_constUnitCell k
      | with_reducible exact eqAlong_constChiCell k
      | with_reducible exact eqAlong_constChiInvCell k
      | with_reducible apply EqAlong.comp
      | with_reducible apply EqAlong.whiskerLeft
      | with_reducible apply EqAlong.whiskerRight)
  counit := Pseudofunctor.StrongTrans.isoMk (fun _ => constCounitCell k) (fun {a b} f => by
    change 𝟙 (unitCat.{v, u} k) ◁ (constCounitCell k).hom ≫ ((ρ_ _).hom ≫ (λ_ _).inv) =
      ((α_ _ _ _).inv ≫ (constChiInvCell k).hom ▷ leftHom (unitCat.{v, u} k) ≫ (α_ _ _ _).hom ≫
          leftInvHom (unitCat.{v, u} k) ◁ (constChiCell k).hom ≫ (α_ _ _ _).inv) ≫
        (constCounitCell k).hom ▷ 𝟙 (unitCat.{v, u} k)
    refine EqAlong.ext (denseOnePoint k) ?_ ?_ <;>
    repeat' first
      | with_reducible exact eqAlong_id _ _
      | with_reducible exact eqAlong_refl _ _
      | with_reducible exact eqAlong_associator _ _ _ _
      | with_reducible exact eqAlong_associator_inv _ _ _ _
      | with_reducible exact eqAlong_leftUnitor _ _
      | with_reducible exact eqAlong_leftUnitor_inv _ _
      | with_reducible exact eqAlong_rightUnitor _ _
      | with_reducible exact eqAlong_rightUnitor_inv _ _
      | with_reducible exact eqAlong_constCounitCell k
      | with_reducible exact eqAlong_constChiCell k
      | with_reducible exact eqAlong_constChiInvCell k
      | with_reducible apply EqAlong.comp
      | with_reducible apply EqAlong.whiskerLeft
      | with_reducible apply EqAlong.whiskerRight)
  left_triangle := by
    refine Iso.ext (Pseudofunctor.StrongTrans.homCategory.ext (fun _ => ?_))
    change leftZigzag (constUnitCell k).hom (constCounitCell k).hom =
      (λ_ (leftHom (unitCat.{v, u} k))).hom ≫ (ρ_ (leftHom (unitCat.{v, u} k))).inv
    dsimp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
      Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    refine EqAlong.ext (denseOnePoint₂ k) ?_ ?_ <;>
    repeat' first
      | with_reducible exact eqAlong_id _ _
      | with_reducible exact eqAlong_refl _ _
      | with_reducible exact eqAlong_associator _ _ _ _
      | with_reducible exact eqAlong_associator_inv _ _ _ _
      | with_reducible exact eqAlong_leftUnitor _ _
      | with_reducible exact eqAlong_leftUnitor_inv _ _
      | with_reducible exact eqAlong_rightUnitor _ _
      | with_reducible exact eqAlong_rightUnitor_inv _ _
      | with_reducible exact eqAlong_constUnitCell k
      | with_reducible exact eqAlong_constCounitCell k
      | with_reducible apply EqAlong.comp
      | with_reducible apply EqAlong.whiskerLeft
      | with_reducible apply EqAlong.whiskerRight

end ShortProofs.TuraevViroConstant
