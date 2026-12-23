/-
The commutation of two actions followed by an inverse associativity.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.TwistSquares
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.LiftCell
import Canon.Lemmas.HigherFusion.FusionTwo.RegularEnd.FreeFunctor.Cells

/-!
# The comparison of a commutation with the braiding

The commutation `b ▷ (x ▷ m) ⟶ x ▷ (b ▷ m)` followed by joining `x` and `b` is joining `b` and `x`
followed by the action of the braiding. The comparison is natural in `b`, `x` and `m`.

* `FarTopology.Fusion.braidCancel`: the comparison.
* `FarTopology.Fusion.braidCancel_squareComm`: its naturality.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M)
  (β : Braiding MC.toTensorAssociator)

/-- The commutation followed by the inverse associativity is the inverse associativity followed
by the action of the braiding. -/
def braidCancel (b x : C) (m : M) :
    Twist.twistApp A β b x m ≫ A.assoc.inv.app ((x, b), m) ≅
      A.assoc.inv.app ((b, x), m) ≫ A.actHom (β.bApp b x) (𝟙 m) :=
  α_ _ _ _ ≪≫ whiskerLeftIso (A.assoc.inv.app ((b, x), m))
    (α_ _ _ _ ≪≫ whiskerLeftIso (A.actHom (β.bApp b x) (𝟙 m)) (A.assocUnit x b m).symm ≪≫ ρ_ _)

/-- The comparison is natural in the two objects and the point. -/
theorem braidCancel_squareComm {b x b' x' : C} {m m' : M} (f : b ⟶ b') (g : x ⟶ x')
    (y : m ⟶ m') :
    SquareComm (pasteNat (Twist.twistNat A β f g y) (actInvNat A g f y))
      (pasteNat (actInvNat A f g y) (A.actNat (β.bNat f g) (idNat y)))
      (braidCancel A β b x m).hom (braidCancel A β b' x' m').hom := by
  let Bn := A.actNat (β.bNat f g) (idNat y)
  let Jn := A.assocNat g f y
  let In := actInvNat A g f y
  have h₁ : SquareComm (pasteNat Jn In) (idNat (A.actHom (MC.tensorHom g f) y))
      (A.assocUnit x b m).inv (A.assocUnit x' b' m').inv :=
    SquareComm.inv (A.assocUnit x b m) (A.assocUnit x' b' m') (assocUnit_squareComm g f y)
  have h₂ := (SquareComm.associator_hom Bn Jn In).comp
    ((h₁.whiskerLeft Bn).comp (SquareComm.rightUnitor_hom Bn))
  exact (SquareComm.associator_hom (actInvNat A f g y) (pasteNat Bn Jn) In).comp
    (h₂.whiskerLeft (actInvNat A f g y))

end FarTopology.Fusion

end
