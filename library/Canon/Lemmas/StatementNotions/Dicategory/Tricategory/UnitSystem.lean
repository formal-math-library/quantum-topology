/-
The 2-unitors of a dicategory object and the unit axioms.
-/
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.PentagonatorLaws
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.TwoUnitorLaws
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.UnitPrisms
import Canon.Lemmas.StatementNotions.Tricategory.UnitCores
import Canon.StatementNotions.Dicategory.Tricategory.Pentagonator

/-!
# The 2-unitors in terms of companions

The 2-unitors of a dicategory object are those of its isomorphisms of 2-cells. So they satisfy the
unit axioms of a tricategory.

## Main definitions

* `StatementNotions.HomBicategory.unitCores`: the isomorphisms of 2-cells, with their equations.

## Main results

* `StatementNotions.HomBicategory.unitPrisms`: the unit axioms.
-/

universe u v

noncomputable section

open CategoryTheory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory
open AlgebraicTricategory hiding pasteNat idNat

namespace StatementNotions.HomBicategory

variable {K : ConcreteTwoCategory.{u, v}} (C : Dicategory K)

/-- The isomorphisms of 2-cells of the 2-unitors satisfy the equations of the unit axioms. -/
def unitCores : UnitCores (associatorCompanions C) (id := identity C) (leftUnitor C)
    (rightUnitor C) where
  left D F := some (leftCore D F)
  isOver_left D F := ⟨rfl, (leftSquare D F).2⟩
  middle D F := some (middleCore D F)
  isOver_middle D F := ⟨rfl, (middleSquare D F).2⟩
  right D F := some (rightCore D F)
  isOver_right D F := ⟨rfl, (rightSquare D F).2⟩
  unit D F := some (toCellIso (besideOne D F))
  isTwoCell_unit _ _ := isTwoCell_some _
  unitInv D F := some (toCellIso (besideOne D F).symm)
  isTwoCell_unitInv _ _ := isTwoCell_some _
  left_prism := core_prism_left
  right_prism := core_prism_right

variable {C} {a b c : ZeroCell C}

/-- Isomorphisms of 2-morphisms before and after the 3-morphism of an isomorphism of 2-cells. -/
theorem sideIso_eq {D E F : HomBicategory C a b} {k k' : D ⟶ F} {l l' : E ⟶ F} {φ : Tight D E}
    {p : k.1 ≅ l.1} {p' : k'.1 ≅ l'.1} (h : IsOver φ.1.hom (𝟙 F.1) p.hom)
    (h' : IsOver φ.1.hom (𝟙 F.1) p'.hom) (i : k ≅ k') (j : l ≅ l')
    (w : Corresponds p.hom p'.hom i.hom j.hom) :
    (companions C a b).sideIso (φ := φ) (p := some p) ⟨rfl, h⟩ =
      i ≪≫ sideCell φ p' h' ≪≫ whiskerLeftIso φ.companion j.symm := by
  rw [← sideCell_eq_sideIso h]
  have e : (sideCell φ p h).hom ≫ φ.companion ◁ j.hom = i.hom ≫ (sideCell φ p' h').hom := by
    rw [sideCell_eq_sideIso, sideCell_eq_sideIso]
    exact Companions.sideIso_comm (K := companions C a b) (p := some p) (q := some p')
      (isTwoCell_some i) (isTwoCell_some j) ⟨rfl, h⟩ ⟨rfl, h'⟩ (congrArg some (Iso.ext (Eq.symm w)))
  ext
  rw [Iso.trans_hom, Iso.trans_hom, ← reassoc_of% e]
  simp

variable (D : HomBicategory C a b) (F : HomBicategory C b c)

/-- The left 2-unitor. -/
theorem leftIso_unitCores :
    (unitCores C).leftIso D F = (besideId (leftOne D) F ≪≫ leftSide D F).symm := by
  refine congrArg Iso.symm (Eq.trans (sideIso_eq (φ := assocTight (idOne C a) D F)
    (p := leftCore D F) (leftSquare D F).2 (absorbLeft D F).2 (besideId (leftOne D) F) (Iso.refl _)
      (corresponds_leftSquare D F)) ?_)
  exact congrArg (_ ≪≫ ·) (Iso.ext ((congrArg (_ ≫ ·) (whiskerLeft_id _ _)).trans
    (Category.comp_id _)))

/-- The middle 2-unitor. -/
theorem middleIso_unitCores :
    (unitCores C).middleIso D F = (besideId (rightOne D) F ≪≫ middleSide D F ≪≫
      whiskerLeftIso _ (idBeside D (leftOne F)).symm).symm :=
  congrArg Iso.symm (sideIso_eq (φ := assocTight D (idOne C b) F) (p := middleCore D F)
    (middleSquare D F).2 (absorbMiddle D F).2 (besideId (rightOne D) F) (idBeside D (leftOne F))
      (corresponds_middleSquare D F))

/-- The right 2-unitor. -/
theorem rightIso_unitCores :
    (unitCores C).rightIso D F = (rightSide D F ≪≫
      whiskerLeftIso _ (idBeside D (rightOne F)).symm).symm := by
  refine congrArg Iso.symm (Eq.trans (sideIso_eq (φ := assocTight D F (idOne C c))
    (p := rightCore D F) (rightSquare D F).2 (absorbRight D F).2 (Iso.refl _)
      (idBeside D (rightOne F)) (corresponds_rightSquare D F)) ?_)
  exact Iso.ext (Category.id_comp _)

/-- The 2-unitors satisfy the two unit axioms. -/
theorem unitPrisms : UnitPrisms (comp := composition C) (id := identity C)
    (associator := associator C) (leftUnitor := leftUnitor C) (rightUnitor := rightUnitor C)
    (pentagonator C).app
    (fun D F => (besideId (rightOne D) F ≪≫ middleSide D F ≪≫
      whiskerLeftIso _ (idBeside D (leftOne F)).symm).symm)
    (fun D F => (besideId (leftOne D) F ≪≫ leftSide D F).symm)
    (fun D F => (rightSide D F ≪≫ whiskerLeftIso _ (idBeside D (rightOne F)).symm).symm) := by
  constructor
  · intro a b c d A B D
    have h := (unitCores C).unitPrisms.1 A B D
    simp only [leftIso_unitCores, middleIso_unitCores, ← compare_associators] at h
    exact h
  · intro a b c d A B D
    have h := (unitCores C).unitPrisms.2 A B D
    simp only [rightIso_unitCores, middleIso_unitCores, ← compare_associators] at h
    exact h

end StatementNotions.HomBicategory
