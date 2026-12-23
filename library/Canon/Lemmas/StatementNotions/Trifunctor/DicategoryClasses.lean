/-
Readings in the homotopy 2-category of the tricategory of a dicategory object.
-/
import Canon.Lemmas.StatementNotions.HomotopyBicategory.SimplexReading
import Canon.Lemmas.StatementNotions.Tricategory.HomotopyTwoCategory
import Canon.StatementNotions.Dicategory.HomotopyTwoCategory
import Canon.StatementNotions.Dicategory.Tricategory

/-!
# Readings in the homotopy 2-category of the tricategory of a dicategory object

The homotopy 2-category of the tricategory of a dicategory object `C` is that of `C`, with
whiskerings that are defined in another way. So readings in one are readings in the other.

## Main definitions

* `StatementNotions.SimplexReading.ofTricategory`
-/

universe w v u v' u'

noncomputable section

open CategoryTheory Bicategory Opposite CobordismLurie FieldTheoryResults
open scoped CategoryTheory.Prod

namespace StatementNotions

open HomotopyOneCategory HomotopyTwoCategory HomBicategory

variable {K : ConcreteTwoCategory.{u', v'}} {C : Dicategory K} {a b c : ZeroCell C}

/-- Whiskering on the left through the composition of the tricategory. -/
theorem pairMap_id_left (D : HomotopyOneCategory (HomBicategory C a b))
    {F F' : HomotopyOneCategory (HomBicategory C b c)} (η : F ⟶ F') :
    pairMap (composition C a b c) (𝟙 D) η = whiskerLeftClass D.as η :=
  Quotient.inductionOn η fun h => Quotient.sound
    ⟨whiskerRightIso (expandR D.as F.as) _ ≪≫ λ_ (whiskerL D.as h)⟩

/-- Whiskering on the right through the composition of the tricategory. -/
theorem pairMap_id_right {D D' : HomotopyOneCategory (HomBicategory C a b)} (η : D ⟶ D')
    (F : HomotopyOneCategory (HomBicategory C b c)) :
    pairMap (composition C a b c) η (𝟙 F) = whiskerRightClass η F.as :=
  Quotient.inductionOn η fun h => Quotient.sound
    ⟨whiskerLeftIso _ (expandL D'.as F.as) ≪≫ ρ_ (whiskerR h F.as)⟩

variable {O : Type w} {P : (LabelledSimplex O)ᵒᵖ ⥤ Cat.{v, u}}

/-- A reading in the homotopy 2-category of the tricategory. -/
def SimplexReading.ofTricategory (R : SimplexReading P (TricategoryClasses C.tricategory)) :
    SimplexReading P (HomotopyTwoCategory C) where
  obj a := ⟨(R.obj a).as⟩
  edge s _ _ ij := R.edge s ij
  edge_restrict := R.edge_restrict
  glue s _ _ _ ij jk T := R.glue s ij jk T
  glue_natural s _ _ _ ij jk _ T' φ :=
    (congrArg (· ≫ (R.glue s ij jk T').hom) (congrArg₂ (fun p q => p ≫ q)
      (pairMap_id_right ((R.edge s ij).map φ) _).symm
      (pairMap_id_left _ ((R.edge s jk).map φ)).symm)).trans (R.glue_natural s ij jk φ)
  glue_restrict := R.glue_restrict
  unit s i T := R.unit s i T
  unit_natural := R.unit_natural
  unit_restrict := R.unit_restrict
  assoc s _ _ _ _ ij jk kl T :=
    (congrArg (· ≫ (R.glue s (ij.trans jk) kl T).hom) (pairMap_id_right (R.glue s ij jk T).hom
      ((R.edge s kl).obj T)).symm).trans ((R.assoc s ij jk kl T).trans
        (congrArg (fun p => (α_ _ _ _).hom ≫ p ≫ (R.glue s ij (jk.trans kl) T).hom)
          (pairMap_id_left ((R.edge s ij).obj T) (R.glue s jk kl T).hom)))
  left s _ _ ij T := (congrArg (· ≫ (R.glue s (le_refl _) ij T).hom)
    (pairMap_id_right (R.unit s _ T).hom ((R.edge s ij).obj T)).symm).trans (R.left s ij T)
  right s _ _ ij T := (congrArg (· ≫ (R.glue s ij (le_refl _) T).hom)
    (pairMap_id_left ((R.edge s ij).obj T) (R.unit s _ T).hom).symm).trans (R.right s ij T)

end StatementNotions
