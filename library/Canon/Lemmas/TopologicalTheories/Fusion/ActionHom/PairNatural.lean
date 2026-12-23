/-
The comparison of two successive actions with the action of the tensor product is natural.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.ImageSquares
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.PairComparison

/-!
# Naturality of the comparison of two successive actions with one

For 1-morphisms `γ : a ⟶ a'`, `f : b ⟶ b'`, `g : d ⟶ d'` and `w : y ⟶ y'` the comparison at
`(a, b, d, y)` and the one at `(a', b', d', y')` commute with the squares of the commutations and
of the inverse associativities.

* `FarTopology.Fusion.squareComm_hexagonJoined`, `FarTopology.Fusion.squareComm_hexagonSplit`,
  `FarTopology.Fusion.squareComm_pairPost`: the squares of the pasting.
* `FarTopology.Fusion.squareComm_pairComparison`: **the comparison is natural.**
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M)
  {β : Braiding MC.toTensorAssociator} (H : Hexagonators β)

/-- Joining first, with its associators written out. -/
theorem hexagonJoined_eq (a b d : C) (y : M) :
    hexagonJoined A H a b d y =
      whiskerLeftIso _ (whiskerLeftIso _ (actHexR A H a b d y).symm) ≪≫
        whiskerLeftIso _ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (joinCell A a b d y) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (α_ _ _ _).symm ≪≫
        whiskerLeftIso _ (whiskerRightIso (commuteJoin A β a (MC.tensorObj b d) y).symm _) ≪≫
        whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm := by
  ext
  simp [hexagonJoined, bicategoricalIsoComp]

variable (β) in
/-- Commuting twice, with its associators written out. -/
theorem hexagonSplit_eq (a b d : C) (y : M) :
    hexagonSplit A β a b d y =
      whiskerLeftIso _ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (whiskerLeftIso _ (actInvIdNat A (β.bApp a b) d y).symm) _ ≪≫
        whiskerRightIso (α_ _ _ _).symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerRightIso (commuteJoin A β a b (A.actObj d y)).symm _ ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm) ≪≫
        whiskerLeftIso (moduleActApp A β b a (A.actObj d y))
          (whiskerRightIso (joinCell A b a d y) _) ≪≫
        whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerLeftIso _ (actInvMidNat A b (β.bApp a d) y).symm ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (α_ _ _ _) _ ≪≫
        whiskerRightIso (whiskerLeftIso _ (actCommuteJoin A β b a d y).symm) _ ≪≫
        whiskerRightIso (α_ _ _ _).symm _ ≪≫ α_ _ _ _ := by
  ext
  simp [hexagonSplit, bicategoricalIsoComp]

variable {a b d a' b' d' : C} {y y' : M} (γ : a ⟶ a') (f : b ⟶ b') (g : d ⟶ d') (w : y ⟶ y')

/-- The square of the source of the two sides of the first hexagon law. -/
abbrev hexagonSourceNat (β : Braiding MC.toTensorAssociator) :=
  pasteNat (actInvNat A γ f (A.actHom g w)) (pasteNat (actInvNat A (MC.tensorHom γ f) g w)
    (pasteNat (A.actNat (MC.tensorNat (β.bNat γ f) (idNat g)) (idNat w))
      (pasteNat (A.actNat (MC.assocNat f γ g) (idNat w))
        (A.actNat (MC.tensorNat (idNat f) (β.bNat γ g)) (idNat w)))))

/-- The square of the two successive commutations. -/
abbrev twistTwiceNat (β : Braiding MC.toTensorAssociator) :=
  pasteNat (Twist.twistNat A β γ f (A.actHom g w))
    (A.actNat (idNat f) (Twist.twistNat A β γ g w))

/-- The square of joining first and commuting then. -/
abbrev joinTwistNat (β : Braiding MC.toTensorAssociator) :=
  pasteNat (A.actNat (idNat γ) (actInvNat A f g w))
    (Twist.twistNat A β γ (MC.tensorHom f g) w)

/-- The square of an inverse associativity followed by an associator. -/
abbrev joinEndNat :=
  pasteNat (actInvNat A (MC.tensorHom f g) γ w) (A.actNat (MC.assocNat f g γ) (idNat w))

/-- **Joining first is natural.** -/
theorem squareComm_hexagonJoined :
    SquareComm (hexagonSourceNat A γ f g w β)
      (pasteNat (joinTwistNat A γ f g w β) (joinEndNat A γ f g w))
      (hexagonJoined A H a b d y).hom (hexagonJoined A H a' b' d' y').hom := by
  rw [hexagonJoined_eq, hexagonJoined_eq]
  let J₁ := actInvNat A γ f (A.actHom g w)
  let J₂ := actInvNat A (MC.tensorHom γ f) g w
  let J := actInvNat A γ (MC.tensorHom f g) w
  let S := A.actNat (idNat γ) (actInvNat A f g w)
  let E := A.actNat (MC.assocNat γ f g) (idNat w)
  let B := A.actNat (β.bNat γ (MC.tensorHom f g)) (idNat w)
  let E' := A.actNat (MC.assocNat f g γ) (idNat w)
  have hH : SquareComm (pasteNat E (pasteNat B E'))
      (pasteNat (A.actNat (MC.tensorNat (β.bNat γ f) (idNat g)) (idNat w))
        (pasteNat (A.actNat (MC.assocNat f γ g) (idNat w))
          (A.actNat (MC.tensorNat (idNat f) (β.bNat γ g)) (idNat w))))
      (actHexR A H a b d y).hom (actHexR A H a' b' d' y').hom :=
    squareComm_free_mapIso3 A w (H.hexR a b d) (H.hexR a' b' d') (H.hexR_naturality γ f g)
  simp only [Iso.trans_hom]
  exact (((SquareComm.inv _ _ hH).whiskerLeft J₂).whiskerLeft J₁).comp <|
    ((SquareComm.associator_inv J₂ E (pasteNat B E')).whiskerLeft J₁).comp <|
    (SquareComm.associator_inv J₁ (pasteNat J₂ E) (pasteNat B E')).comp <|
    ((joinCell_squareComm A γ f g w).whiskerRight (pasteNat B E')).comp <|
    (SquareComm.associator_hom S J (pasteNat B E')).comp <|
    ((SquareComm.associator_inv J B E').whiskerLeft S).comp <|
    (((SquareComm.inv _ _ (braidCancel_squareComm A β γ (MC.tensorHom f g) w)).whiskerRight
      E').whiskerLeft S).comp <|
    ((SquareComm.associator_hom _ _ E').whiskerLeft S).comp
      (SquareComm.associator_inv S _ _)

/-- **Commuting twice is natural.** -/
theorem squareComm_hexagonSplit :
    SquareComm (hexagonSourceNat A γ f g w β)
      (pasteNat (twistTwiceNat A γ f g w β) (nestedInvNat A f g γ w))
      (hexagonSplit A β a b d y).hom (hexagonSplit A β a' b' d' y').hom := by
  rw [hexagonSplit_eq, hexagonSplit_eq]
  let J₁ := actInvNat A γ f (A.actHom g w)
  let J₂ := actInvNat A (MC.tensorHom γ f) g w
  let J₁' := actInvNat A f γ (A.actHom g w)
  let J₂' := actInvNat A (MC.tensorHom f γ) g w
  let T := Twist.twistNat A β γ f (A.actHom g w)
  let S := A.actNat (idNat f) (actInvNat A γ g w)
  let J := actInvNat A f (MC.tensorHom γ g) w
  let G := A.actNat (β.bNat γ f) (idNat (A.actHom g w))
  let G' := A.actNat (idNat f) (A.actNat (β.bNat γ g) (idNat w))
  let T' := A.actNat (idNat f) (Twist.twistNat A β γ g w)
  let S' := A.actNat (idNat f) (actInvNat A g γ w)
  let J' := actInvNat A f (MC.tensorHom g γ) w
  let E := A.actNat (MC.assocNat f γ g) (idNat w)
  let P := A.actNat (MC.tensorNat (β.bNat γ f) (idNat g)) (idNat w)
  let Q := A.actNat (MC.tensorNat (idNat f) (β.bNat γ g)) (idNat w)
  have hG : SquareComm (pasteNat G J₂') (pasteNat J₂ P)
      (actInvIdNat A (β.bApp a b) d y).hom (actInvIdNat A (β.bApp a' b') d' y').hom :=
    ((A.toActionData.actNat_squareComm₂ (β.bNat γ f)
      (actIdIso_inv_squareComm A g w)).whiskerRight J₂').comp
      (squareComm_actInvNat A (β.bNat γ f) (idNat g) (idNat w))
  have hG' : SquareComm (pasteNat G' J') (pasteNat J Q)
      (actInvMidNat A b (β.bApp a d) y).hom (actInvMidNat A b' (β.bApp a' d') y').hom :=
    squareComm_actInvNat A (idNat f) (β.bNat γ g) (idNat w)
  have hC : SquareComm (pasteNat T' S') (pasteNat S G')
      (actCommuteJoin A β b a d y).hom (actCommuteJoin A β b' a' d' y').hom :=
    squareComm_actBy_mapSquare A f (commuteJoin A β a d y) (commuteJoin A β a' d' y')
      (braidCancel_squareComm A β γ g w)
  simp only [Iso.trans_hom]
  exact ((SquareComm.associator_inv J₂ P (pasteNat E Q)).whiskerLeft J₁).comp <|
    (SquareComm.associator_inv J₁ (pasteNat J₂ P) (pasteNat E Q)).comp <|
    (((SquareComm.inv _ _ hG).whiskerLeft J₁).whiskerRight (pasteNat E Q)).comp <|
    ((SquareComm.associator_inv J₁ G J₂').whiskerRight (pasteNat E Q)).comp <|
    (SquareComm.associator_hom (pasteNat J₁ G) J₂' (pasteNat E Q)).comp <|
    ((SquareComm.inv _ _ (braidCancel_squareComm A β γ f (A.actHom g w))).whiskerRight
      (pasteNat J₂' (pasteNat E Q))).comp <|
    (SquareComm.associator_hom T J₁' _).comp <|
    ((((SquareComm.associator_inv J₂' E Q).whiskerLeft J₁').comp
      (SquareComm.associator_inv J₁' (pasteNat J₂' E) Q)).whiskerLeft T).comp <|
    (((joinCell_squareComm A f γ g w).whiskerRight Q).whiskerLeft T).comp <|
    ((SquareComm.associator_hom S J Q).whiskerLeft T).comp <|
    (SquareComm.associator_inv T S (pasteNat J Q)).comp <|
    ((SquareComm.inv _ _ hG').whiskerLeft (pasteNat T S)).comp <|
    (SquareComm.associator_inv (pasteNat T S) G' J').comp <|
    ((SquareComm.associator_hom T S G').whiskerRight J').comp <|
    (((SquareComm.inv _ _ hC).whiskerLeft T).whiskerRight J').comp <|
    ((SquareComm.associator_inv T T' S').whiskerRight J').comp
      (SquareComm.associator_hom _ S' J')

/-- The comparison after two inverse associativities and an associator is natural. -/
theorem squareComm_pairPost :
    SquareComm
      (pasteNat (pasteNat (twistTwiceNat A γ f g w β) (actInvNat A f g (A.actHom γ w)))
        (joinEndNat A γ f g w))
      (pasteNat (joinTwistNat A γ f g w β) (joinEndNat A γ f g w))
      (pairPost A H a b d y).hom (pairPost A H a' b' d' y').hom :=
  (SquareComm.associator_hom _ _ _).comp <|
    ((joinCell_squareComm A f g γ w).whiskerLeft _).comp <|
    (SquareComm.inv _ _ (squareComm_hexagonSplit A γ f g w)).comp
      (squareComm_hexagonJoined A H γ f g w)

/-- **The comparison of two successive actions with one is natural.** -/
theorem squareComm_pairComparison :
    SquareComm (pasteNat (twistTwiceNat A γ f g w β) (actInvNat A f g (A.actHom γ w)))
      (joinTwistNat A γ f g w β)
      (pairComparison A H a b d y).hom (pairComparison A H a' b' d' y').hom := by
  have h := squareComm_pairPost A H γ f g w
  rw [← pairComparison_whiskerRight, ← pairComparison_whiskerRight] at h
  exact SquareComm.of_whiskerRight (joinEndNat A γ f g w) (pairEndUnit A b' d' a' y').symm h

end FarTopology.Fusion

end
