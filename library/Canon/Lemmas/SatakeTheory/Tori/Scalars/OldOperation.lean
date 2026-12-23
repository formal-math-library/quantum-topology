import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.ColourFamily
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.KeptPaths
import Canon.Lemmas.SatakeTheory.Tori.Scalars.ColourPart

/-!
# Colours with and without those that stand for scalars

The colours of an operator with a further label of the module are those of the operator whose
scalars are base colours, without these.  So an operation with such a colour as output gives one of
the operators whose scalars are colours, one between them, and the operations of the colours alone,
with maps among them.

## Main definitions and results

* `SatakeTheory.OldOperation`: the operations with a colour as output that stands for no scalar.
* `SatakeTheory.OldOperation.withColours`: the operation of operators whose scalars are colours.
* `SatakeTheory.OldOperation.forgotten`: the operation of their colours.
* `SatakeTheory.OldOperation.addColours`, `SatakeTheory.OldOperation.addMiddle`: the operation of the
  colours among those with further base colours.
-/

universe u

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory

/-- The colours of the operator with a further label, as its positions. -/
abbrev oldPositions : PositionEmbedding (furtherLabel.{u + 1} ⋙ algebraPart)
    (furtherLabel ⋙ toFinPtd) FactorisationOperad.toFinPtd :=
  algebraEmbedding.comap furtherLabel

/-- The colours of the operator whose scalars are colours, as positions of that with a further
label. -/
abbrev colourPositions : PositionEmbedding (asColours.{u + 1} ⋙ algebraPart)
    (furtherLabel ⋙ toFinPtd) FactorisationOperad.toFinPtd :=
  labelPositions.comp (Φ₁ := 𝟭 _) (π₂ := toFinPtd) algebraEmbedding

lemma isCompositeEmbedding_colourPositions : IsCompositeEmbedding (Φ₁ := 𝟭 _) labelPositions.{u}
    algebraEmbedding colourPositions :=
  fun _ _ => rfl

lemma isCompositeEmbedding_oldPositions : IsCompositeEmbedding (G := oldColours)
    (Φ₁ := ColourPart.whole) colourPositions.{u} ColourPart.positions oldPositions :=
  fun _ _ => Fin.ext rfl

/-- An operation of operators with a further label, with a colour as output. -/
abbrev OldOperation : Type (u + 1) :=
  KeptOperation oldPositions.{u}

namespace OldOperation

/-- The operation of all colours. -/
abbrev toColours : OldOperation.{u} ⥤ KeptOperation colourPositions.{u} :=
  isCompositeEmbedding_oldPositions.first

/-- The operation of the operators whose scalars are colours. -/
abbrev withColours : OldOperation.{u} ⥤ ColourScalarOperation.{u} :=
  toColours ⋙ isCompositeEmbedding_colourPositions.first

/-- The operation of their colours, where those that stand for scalars are forgotten. -/
abbrev forgotten : OldOperation.{u} ⥤ KeptOperation ColourPart.positions.{u + 1} :=
  isCompositeEmbedding_oldPositions.second

/-- The output is no scalar. -/
lemma isNoScalar_withColours (κ : OldOperation.{u}) : (withColours.obj κ).IsNoScalar :=
  fun _ h => nomatch (slot_castAdd (X := κ.tgt) κ.root).symm.trans h

/-- The output of the middle operation is a colour. -/
def middleOutputs : KeptOutputs algebraEmbedding (withColours.{u} ⋙ middleOperation) where
  root κ := Fin.castAdd κ.tgt.scalars.card κ.root
  toFun_root κ := (congrArg (fun s => slotPosition (besideSlot (F := scalarsAsColours) s))
    (slot_castAdd (X := asColours.obj κ.tgt) (Fin.castAdd κ.tgt.scalars.card κ.root))).symm

/-- The output among the colours. -/
def colourOutputs :
    KeptOutputs algebraEmbedding (withColours.{u} ⋙ KeptOperation.toKept labelPositions) where
  root κ := Fin.castAdd κ.tgt.scalars.card κ.root
  toFun_root _ := rfl

/-- The output among the colours of the operator with a further label. -/
def labelOutputs : KeptOutputs algebraEmbedding (withColours.{u} ⋙
    KeptOperation.toWhole labelPositions ⋙ Operation.along furtherLabel toFinPtd) where
  root κ := κ.root
  toFun_root _ := Fin.ext rfl

/-- The middle operation before the one whose scalars are colours. -/
abbrev toColourOutputs : middleOutputs.{u}.operations ⟶ colourOutputs.operations :=
  middleOutputs.map colourOutputs (Functor.whiskerLeft withColours middleToColours)

/-- The middle operation before the one with a further label. -/
abbrev toLabelOutputs : middleOutputs.{u}.operations ⟶ labelOutputs.operations :=
  middleOutputs.map labelOutputs
    (Functor.whiskerLeft (ObjectProperty.lift _ withColours isNoScalar_withColours) middleToLabelOn)

/-- Colours stay when base colours are added and forgotten. -/
lemma dropped_comp_oldColours (X : HeckeActionOperad.{u + 1}) :
    (asColours ⋙ algebraPart).map (dropped.app X) ≫ (oldColours.obj X).map = 𝟙 _ := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ WithBase.add X.points 0)
    ((WithBase.comp_forget (Hom.points (dropped.app X)) _).trans
      (Category.comp_id (WithBase.forget X.points 0)))).trans ?_)
  exact WithBase.forget_add_zero X.points

/-- **The operation of the colours** before the one where base colours are new inputs. -/
def addColours : KeptOperation.toKept oldPositions.{u} ⟶ forgotten ⋙ ColourPart.middle where
  app κ :=
    { pre := (asColours ⋙ algebraPart).map (dropped.app κ.src)
      post := 𝟙 _
      fac := by
        refine (congrArg (_ ≫ ·) ((Category.comp_id _).trans
          (ColourPart.Hom.comm (oldColours.map κ.hom)))).trans ?_
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) (dropped_comp_oldColours κ.src)).trans (Category.id_comp _))
      map_root := congrFun (positionMap_id _ _) _ }
  naturality _ _ f := Operation.Hom.ext
    (((asColours ⋙ algebraPart).map_comp _ _).symm.trans
      ((congrArg (asColours ⋙ algebraPart).map (dropped.naturality f.pre)).trans
        ((asColours ⋙ algebraPart).map_comp _ _)))
    ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- **The operation of the colours** before the middle one. -/
def addMiddle : KeptOperation.toKept oldPositions.{u} ⟶
    middleOutputs.operations ⋙ KeptOperation.toKept algebraEmbedding where
  app κ :=
    { pre := 𝟙 _
      post := (oldColours.obj κ.tgt).map
      fac := by
        have h : algebraPart.map (middleOperation.obj (withColours.obj κ)).hom =
            (asColours ⋙ algebraPart).map (dropped.app κ.src) ≫ (oldColours.map κ.hom).all :=
          ((algebraPart.map_comp _ _).trans (Category.comp_id _)).trans
            ((asColours ⋙ algebraPart).map_comp _ _)
        refine (Category.id_comp _).trans ((congrArg (· ≫ _) h).trans ((Category.assoc _ _ _).trans
          (Eq.trans ?_ (addColours.app κ).fac)))
        exact congrArg (_ ≫ ·) (Category.comp_id _).symm
      map_root := (oldColours.obj κ.tgt).index_eq_some.2 rfl }
  naturality _ _ f := Operation.Hom.ext
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    (ColourPart.Hom.comm (oldColours.map f.post)).symm

lemma addColours_comp_middleToPart :
    addColours.{u} ≫ Functor.whiskerLeft forgotten ColourPart.middleToPart = 𝟙 _ :=
  NatTrans.ext (funext fun κ => Operation.Hom.ext (dropped_comp_oldColours κ.src)
    (Category.comp_id _))

lemma addMiddle_comp_toLabelOutputs :
    addMiddle.{u} ≫ Functor.whiskerRight toLabelOutputs (KeptOperation.toKept algebraEmbedding) =
      𝟙 _ :=
  NatTrans.ext (funext fun κ => Operation.Hom.ext (Category.comp_id _)
    (dropped_comp_oldColours κ.tgt))

lemma addMiddle_comp_toColourOutputs :
    addMiddle.{u} ≫ Functor.whiskerRight toColourOutputs (KeptOperation.toKept algebraEmbedding) =
      addColours ≫ Functor.whiskerLeft forgotten ColourPart.middleToWhole :=
  NatTrans.ext (funext fun _ => Operation.Hom.ext
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm))

end OldOperation

end SatakeTheory

end
