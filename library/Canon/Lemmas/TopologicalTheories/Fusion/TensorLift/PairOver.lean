/-
The comparison of two successive actions with one lies over itself along a module 2-functor.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.PairComparison
import Canon.Lemmas.TopologicalTheories.Fusion.HalfBraid.Comparison
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.ConjOver

/-!
# Two successive actions along a module 2-functor

Passing `x` and `y` one after the other through a module 2-functor and passing `x ⊗ y` differ by
the lift cell, compatibly with the comparison of the two commutations with an acting object: the
comparison lies over itself.

* `FarTopology.Fusion.passAt`: passing at an end.
* `FarTopology.Fusion.overCell_joinCell`, `FarTopology.Fusion.overCell_commuteJoin`,
  `FarTopology.Fusion.overCell_hexagonJoined`, `FarTopology.Fusion.overCell_hexagonSplit`: the
  pieces.
* `FarTopology.Fusion.overCell_pairComparison`: the law.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} (F : ModuleTwoFunctor A B)
  {β : Braiding MC.toTensorAssociator}

variable (β) in
/-- Passing `x` past `c` at an end. -/
def passAt (x c : C) {z : N} {X : M} (e : z ⟶ F.obj X) :
    moduleActApp B β x c z ≫ actEnd F x (actEnd F c e) ≅
      actEnd F c (actEnd F x e) ≫ F.map (moduleActApp A β x c X) :=
  F.toPseudofunctor.compOver (liftAt F c x e)
    (F.toPseudofunctor.compOver (actSquare F (β.bApp c x) (F.toPseudofunctor.idOver e))
      (assocAt F x c e))

variable (a b d : C) (m : M)

/-- Joining three lies over itself. -/
theorem overCell_joinCell :
    F.toPseudofunctor.OverCell
      (F.toPseudofunctor.compOver (liftAt F a b (F.χApp d m))
        (F.toPseudofunctor.compOver (liftCell F (MC.tensorObj a b) d m)
          (passNat F (MC.assocApp a b d) m)))
      (F.toPseudofunctor.compOver (actSquare F (𝟙 a) (liftCell F b d m))
        (liftCell F a (MC.tensorObj b d) m))
      (joinCell B a b d (F.obj m)).hom (joinCell A a b d m).hom :=
  (Pseudofunctor.OverCell.associator_inv _ _ _).comp <|
    ((Pseudofunctor.OverCell.inv (overCell_actConj F a b d m)).whiskerRight _).comp <|
    (Pseudofunctor.OverCell.associator_hom _ _ _).comp <|
    ((Pseudofunctor.OverCell.inv (overCell_pointUnit F m
      (MC.assocCounitIso a b d).symm)).whiskerLeft _).comp <|
    Pseudofunctor.OverCell.rightUnitor_hom _

/-- A commutation followed by joining lies over itself. -/
theorem overCell_commuteJoin :
    F.toPseudofunctor.OverCell
      (F.toPseudofunctor.compOver (passSquare F β b a m) (liftCell F b a m))
      (F.toPseudofunctor.compOver (liftCell F a b m) (passNat F (β.bApp a b) m))
      (commuteJoin B β a b (F.obj m)).hom (commuteJoin A β a b m).hom :=
  (Pseudofunctor.OverCell.associator_hom _ _ _).comp <|
    ((Pseudofunctor.OverCell.associator_hom _ _ _).comp <|
      ((Pseudofunctor.OverCell.inv (overCell_assocUnit F b a m)).whiskerLeft _).comp <|
      Pseudofunctor.OverCell.rightUnitor_hom _).whiskerLeft _

/-- A commutation at an end followed by joining lies over itself. -/
theorem overCell_commuteJoin_at {z : N} {X : M} (e : z ⟶ F.obj X) :
    F.toPseudofunctor.OverCell
      (F.toPseudofunctor.compOver (passAt F β b a e) (liftAt F b a e))
      (F.toPseudofunctor.compOver (liftAt F a b e)
        (actSquare F (β.bApp a b) (F.toPseudofunctor.idOver e)))
      (commuteJoin B β a b z).hom (commuteJoin A β a b X).hom :=
  (Pseudofunctor.OverCell.associator_hom _ _ _).comp <|
    ((Pseudofunctor.OverCell.associator_hom _ _ _).comp <|
      ((Pseudofunctor.OverCell.inv (overCell_assocUnit_at F b a e)).whiskerLeft _).comp <|
      Pseudofunctor.OverCell.rightUnitor_hom _).whiskerLeft _

variable (H : Hexagonators β)

/-- The image of the hexagonator lies over itself. -/
theorem overCell_actHexR :
    F.toPseudofunctor.OverCell
      (F.toPseudofunctor.compOver (passNat F (MC.assocApp a b d) m)
        (F.toPseudofunctor.compOver (passNat F (β.bApp a (MC.tensorObj b d)) m)
          (passNat F (MC.assocApp b d a) m)))
      (F.toPseudofunctor.compOver (passNat F (MC.tensorHom (β.bApp a b) (𝟙 d)) m)
        (F.toPseudofunctor.compOver (passNat F (MC.assocApp b a d) m)
          (passNat F (MC.tensorHom (𝟙 b) (β.bApp a d)) m)))
      (actHexR B H a b d (F.obj m)).hom (actHexR A H a b d m).hom :=
  overCell_mapIso3 F m (H.hexR a b d)

variable (β) in
/-- The square over the source of the two sides of the first hexagon law. -/
abbrev hexagonSourceSq :=
  F.toPseudofunctor.compOver (liftAt F a b (F.χApp d m))
    (F.toPseudofunctor.compOver (liftCell F (MC.tensorObj a b) d m)
      (F.toPseudofunctor.compOver (passNat F (MC.tensorHom (β.bApp a b) (𝟙 d)) m)
        (F.toPseudofunctor.compOver (passNat F (MC.assocApp b a d) m)
          (passNat F (MC.tensorHom (𝟙 b) (β.bApp a d)) m))))

-- The coherence of squares over squares is found up to unfolding the ends.
set_option backward.isDefEq.respectTransparency false in
/-- Joining first lies over itself. -/
theorem overCell_hexagonJoined :
    F.toPseudofunctor.OverCell (hexagonSourceSq F β a b d m)
      (F.toPseudofunctor.compOver
        (F.toPseudofunctor.compOver (actSquare F (𝟙 a) (liftCell F b d m))
          (passSquare F β (MC.tensorObj b d) a m))
        (F.toPseudofunctor.compOver (liftCell F (MC.tensorObj b d) a m)
          (passNat F (MC.assocApp b d a) m)))
      (hexagonJoined B H a b d (F.obj m)).hom (hexagonJoined A H a b d m).hom :=
  Pseudofunctor.OverCell.bicategoricalIsoComp (cD := _) (cA := _)
    (((Pseudofunctor.OverCell.inv (overCell_actHexR F a b d m H)).whiskerLeft
      (liftCell F (MC.tensorObj a b) d m)).whiskerLeft (liftAt F a b (F.χApp d m)))
    (Pseudofunctor.OverCell.bicategoricalIsoComp (cD := _) (cA := _)
      ((overCell_joinCell F a b d m).whiskerRight
        (F.toPseudofunctor.compOver (passNat F (β.bApp a (MC.tensorObj b d)) m)
          (passNat F (MC.assocApp b d a) m)))
      (Pseudofunctor.OverCell.bicategoricalIsoComp (cD := _) (cA := _)
        (((Pseudofunctor.OverCell.inv
          (overCell_commuteJoin F a (MC.tensorObj b d) m)).whiskerRight
            (passNat F (MC.assocApp b d a) m)).whiskerLeft (actSquare F (𝟙 a) (liftCell F b d m)))
        (Pseudofunctor.OverCell.refl _)))

-- The coherence of squares over squares is found up to unfolding the ends.
set_option backward.isDefEq.respectTransparency false in
/-- Commuting twice lies over itself. -/
theorem overCell_hexagonSplit :
    F.toPseudofunctor.OverCell (hexagonSourceSq F β a b d m)
      (F.toPseudofunctor.compOver
        (F.toPseudofunctor.compOver (passAt F β b a (F.χApp d m))
          (actSquare F (𝟙 b) (passSquare F β d a m)))
        (F.toPseudofunctor.compOver (actSquare F (𝟙 b) (liftCell F d a m))
          (liftCell F b (MC.tensorObj d a) m)))
      (hexagonSplit B β a b d (F.obj m)).hom (hexagonSplit A β a b d m).hom :=
  Pseudofunctor.OverCell.bicategoricalIsoComp (cD := _) (cA := _) (Pseudofunctor.OverCell.refl _)
    (Pseudofunctor.OverCell.bicategoricalIsoComp (cD := _) (cA := _)
      (((Pseudofunctor.OverCell.inv
        (overCell_actInvIdNat F (β.bApp a b) d m)).whiskerLeft
          (liftAt F a b (F.χApp d m))).whiskerRight
            (F.toPseudofunctor.compOver (passNat F (MC.assocApp b a d) m)
              (passNat F (MC.tensorHom (𝟙 b) (β.bApp a d)) m)))
    (Pseudofunctor.OverCell.bicategoricalIsoComp (cD := _) (cA := _)
      ((Pseudofunctor.OverCell.inv
        (overCell_commuteJoin_at F a b (F.χApp d m))).whiskerRight
          (F.toPseudofunctor.compOver (liftCell F (MC.tensorObj b a) d m)
            (F.toPseudofunctor.compOver (passNat F (MC.assocApp b a d) m)
              (passNat F (MC.tensorHom (𝟙 b) (β.bApp a d)) m))))
    (Pseudofunctor.OverCell.bicategoricalIsoComp (cD := _) (cA := _)
      (((overCell_joinCell F b a d m).whiskerRight
        (passNat F (MC.tensorHom (𝟙 b) (β.bApp a d)) m)).whiskerLeft
          (passAt F β b a (F.χApp d m)))
    (Pseudofunctor.OverCell.bicategoricalIsoComp (cD := _) (cA := _)
      ((Pseudofunctor.OverCell.inv
        (overCell_actInvMidNat F b (β.bApp a d) m)).whiskerLeft
          (F.toPseudofunctor.compOver (passAt F β b a (F.χApp d m))
            (actSquare F (𝟙 b) (liftCell F a d m))))
    (Pseudofunctor.OverCell.bicategoricalIsoComp (cD := _) (cA := _)
      (((Pseudofunctor.OverCell.inv
        (overCell_actByMapSquare F b (overCell_commuteJoin F a d m))).whiskerLeft
          (passAt F β b a (F.χApp d m))).whiskerRight (liftCell F b (MC.tensorObj d a) m))
      (Pseudofunctor.OverCell.refl _))))))

/-- The comparison after two inverse associativities and an associator lies over itself. -/
theorem overCell_pairPost :
    F.toPseudofunctor.OverCell
      (F.toPseudofunctor.compOver
        (F.toPseudofunctor.compOver
          (F.toPseudofunctor.compOver (passAt F β b a (F.χApp d m))
            (actSquare F (𝟙 b) (passSquare F β d a m)))
          (liftAt F b d (F.χApp a m)))
        (F.toPseudofunctor.compOver (liftCell F (MC.tensorObj b d) a m)
          (passNat F (MC.assocApp b d a) m)))
      (F.toPseudofunctor.compOver
        (F.toPseudofunctor.compOver (actSquare F (𝟙 a) (liftCell F b d m))
          (passSquare F β (MC.tensorObj b d) a m))
        (F.toPseudofunctor.compOver (liftCell F (MC.tensorObj b d) a m)
          (passNat F (MC.assocApp b d a) m)))
      (pairPost B H a b d (F.obj m)).hom (pairPost A H a b d m).hom :=
  (Pseudofunctor.OverCell.associator_hom _ _ _).comp <|
    ((overCell_joinCell F b d a m).whiskerLeft _).comp <|
    (Pseudofunctor.OverCell.inv (overCell_hexagonSplit F a b d m)).comp
      (overCell_hexagonJoined F a b d m H)

/-- **The comparison of two successive actions with one lies over itself.** -/
theorem overCell_pairComparison (c x y : C) :
    F.toPseudofunctor.OverCell
      (F.toPseudofunctor.compOver
        (F.toPseudofunctor.compOver (passAt F β x c (F.χApp y m))
          (actSquare F (𝟙 x) (passSquare F β y c m)))
        (liftAt F x y (F.χApp c m)))
      (F.toPseudofunctor.compOver (actSquare F (𝟙 c) (liftCell F x y m))
        (passSquare F β (MC.tensorObj x y) c m))
      (pairComparison B H c x y (F.obj m)).hom (pairComparison A H c x y m).hom := by
  refine Pseudofunctor.OverCell.of_whiskerRight
    (nx' := F.toPseudofunctor.compOver (liftCell F (MC.tensorObj x y) c m)
      (passNat F (MC.assocApp x y c) m))
    ⟨pairEndInv A x y c m, ⟨pairEndUnit A x y c m⟩, ⟨pairEndCounit A x y c m⟩⟩ ?_
  have hB := congrArg Iso.hom (pairComparison_whiskerRight B H c x y (F.obj m))
  have hA := congrArg Iso.hom (pairComparison_whiskerRight A H c x y m)
  rw [whiskerRightIso_hom] at hB hA
  exact LegsComm.of_eq (overCell_pairPost F c x y m H) hB.symm (congrArg F.map₂ hA.symm)

end FarTopology.Fusion

end
