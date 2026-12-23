/-
Actions of 1-morphisms commute with the actions by objects.
-/
import Canon.Lemmas.Bicategory.OmegaStarNaturality
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.ModificationSquares
import Canon.Lemmas.HigherFusion.FusionTwo.RegularEnd.FreeFunctor.Cells
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.Curry
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.TwistSquares

/-!
# The action of a 1-morphism as a module transformation: the comparison

For `f : b ⟶ b'` the transformation `b ▷ m ⟶ b' ▷ m` commutes with the commutations
`c ▷ (b ▷ m) ⟶ b ▷ (c ▷ m)` up to a modification.

* `FarTopology.Fusion.actTrans`: the transformation.
* `FarTopology.Fusion.Twist.comparisonCell`: the modification.
* `FarTopology.Fusion.Twist.comparisonCell_naturality`: its law.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M)

/-- The action of a 1-morphism, as a transformation between the actions by objects. -/
abbrev actTrans {b b' : C} (f : b ⟶ b') : A.actBy b ⟶ A.actBy b' :=
  (curryPseudo A.act).map f

/-- The naturality of the action of a 1-morphism is the action on two squares. -/
theorem actTrans_naturality {b b' : C} (f : b ⟶ b') {m m' : M} (x : m ⟶ m') :
    (actTrans A f).naturality x = A.actNat (idNat f).symm (idNat x) :=
  Iso.ext rfl

/-- The comparison of the two squares at an identity. -/
theorem actIdIso_inv_squareComm {c c' : C} {m m' : M} (g : c ⟶ c') (x : m ⟶ m') :
    SquareComm (idNat (A.actHom g x)) (A.actNat (idNat g) (idNat x))
      (A.actIdIso c m).inv (A.actIdIso c' m').inv :=
  SquareComm.inv _ _ (SquareComm.mapId_hom A.act ((g ×ₘ x) : (c, m) ⟶ (c', m')))

namespace Twist

variable (β : Braiding MC.toTensorAssociator)

/-- The component `tw ≫ (f ▷ 1) ≅ (1 ▷ (f ▷ 1)) ≫ tw` of the comparison. -/
def comparisonCell {b b' : C} (f : b ⟶ b') (c : C) (m : M) :
    twistApp A β c b m ≫ A.actHom f (𝟙 (A.actObj c m)) ≅
      A.actHom (𝟙 c) (A.actHom f (𝟙 m)) ≫ twistApp A β c b' m :=
  whiskerLeftIso _ (A.actHomIso (Iso.refl f) (A.actIdIso c m).symm) ≪≫
    (twistNat A β (𝟙 c) f (𝟙 m)).symm

/-- The comparison is a modification. -/
theorem comparisonCell_naturality {b b' : C} (f : b ⟶ b') {c c' : C} {m m' : M} (g : c ⟶ c')
    (x : m ⟶ m') :
    SquareComm (pasteNat (twistNat A β g (𝟙 b) x) ((actTrans A f).naturality (A.actHom g x)))
      (pasteNat (A.actNat (idNat g) ((actTrans A f).naturality x)) (twistNat A β g (𝟙 b') x))
      (comparisonCell A β f c m).hom (comparisonCell A β f c' m').hom := by
  rw [actTrans_naturality, actTrans_naturality]
  have h₁ : SquareComm (A.actNat (idNat f).symm (idNat (A.actHom g x)))
      (A.actNat (idNat f).symm (A.actNat (idNat g) (idNat x)))
      (A.actHomIso (Iso.refl f) (A.actIdIso c m).symm).hom
      (A.actHomIso (Iso.refl f) (A.actIdIso c' m').symm).hom :=
    A.toActionData.actNat_squareComm₂ (idNat f).symm (actIdIso_inv_squareComm A g x)
  exact (h₁.whiskerLeft (twistNat A β g (𝟙 b) x)).comp
    (SquareComm.inv _ _ (twistNat_squareComm A β (idNat g) (idNat f).symm (idNat x)))

end Twist

end FarTopology.Fusion

end
