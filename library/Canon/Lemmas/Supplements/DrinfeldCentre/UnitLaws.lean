/-
The laws by which the unit object is the unit of the Drinfeld centre.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.UnitorCells

/-!
# The laws of the unit of the Drinfeld centre

The unit object of a monoidal bicategory passes an object through the two unitors
(`HigherFusion.unitBraid`).  `Supplements.UnitLaws` says that this is a
half-braiding, that the unitors are 1-morphisms of the centre, and that the middle 2-unitors are
2-morphisms of the centre.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FurtherProofs.EmergentFermions
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace Supplements

/-- The laws by which the unit object with the half-braiding of the two unitors is the unit of the
Drinfeld centre. -/
structure UnitLaws {C : Type u} [Bicategory.{w, v} C] (MC : MonoidalBicategory C) : Prop where
  /-- The monoidality cells of the unit are natural. -/
  natural {x y x' y' : C} (g : x ⟶ x') (g' : y ⟶ y') :
    MC.tensorHom (MC.tensorHom (𝟙 MC.tensorUnit.unit) g) g' ◁ (unitMonoidality MC x' y').hom ≫
        (pasteNat (MC.tensorNat ((unitBraid MC).naturality g) (idNat g'))
          (pasteNat (MC.assocNat g (𝟙 MC.tensorUnit.unit) g')
            (MC.tensorNat (idNat g) ((unitBraid MC).naturality g')))).hom =
      (pasteNat (MC.assocNat (𝟙 MC.tensorUnit.unit) g g')
          (pasteNat ((unitBraid MC).naturality (MC.tensorHom g g'))
            (MC.assocNat g g' (𝟙 MC.tensorUnit.unit)))).hom ≫
        (unitMonoidality MC x y).hom ▷ MC.tensorHom g (MC.tensorHom g' (𝟙 MC.tensorUnit.unit))
  /-- The monoidality cells of the unit are coherent at three objects. -/
  cocycle (x y z : C) :
    cocycleA MC.pentagonator (fun g => (unitBraid MC).naturality g) (unitMonoidality MC) x y z =
      cocycleB MC.pentagonator (unitMonoidality MC) x y z
  /-- Left unitors are 1-morphisms of the centre. -/
  left {a : C} (g : TwoHalfBraiding MC a) : CellMonoidal
    (tensorMonoidality MC.pentagonator (unitMonoidality MC) g.monoidality) g.monoidality
    (leftUnitorCell MC g.app)
  /-- Right unitors are 1-morphisms of the centre. -/
  right {a : C} (g : TwoHalfBraiding MC a) : CellMonoidal
    (tensorMonoidality MC.pentagonator g.monoidality (unitMonoidality MC)) g.monoidality
    (rightUnitorCell MC g.app)
  /-- The middle 2-unitors are 2-morphisms of the centre. -/
  mu {a b : C} (h : TwoHalfBraiding MC a) (g : TwoHalfBraiding MC b) :
    CellCompatible (tensorCell (rightUnitorCell MC h.app) (idCell g.app))
      (compCell (associatorCell MC.pentagonator h.app (b := MC.tensorUnit.unit)
          (unitBraid MC).app g.app) (tensorCell (idCell h.app) (leftUnitorCell MC g.app)))
      (MC.twoUnitors.mu a b).hom

end Supplements
