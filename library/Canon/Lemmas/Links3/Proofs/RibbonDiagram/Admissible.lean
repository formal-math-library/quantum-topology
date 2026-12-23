/-
Ribbon diagrams with an admissible row are the admissible ones.
-/
import Canon.Lemmas.RibbonDiagram.Marks
import Canon.Published3.RibbonGraph.CuttingPresentation

/-!
# Admissible ribbon diagrams

`RibbonDiagramB.HasAdm` looks for a colour of the class `I` in the rows next to the elementary
graphs of a diagram, `Published3.RibbonGraph.IsAdmissibleDiagram` among the colours of the edges of
a closed diagram.  Every edge ends at a row, so the two conditions are the same.

## Main results

* `Published3.Links.RibbonAdmissible.exists_mem_strandColours_iff`: for all diagrams.
* `Published3.Links.RibbonAdmissible.hasAdm_iff`: for closed ones.
-/

universe v u

open CategoryTheory RibbonDiagramB

namespace Published3.Links.RibbonAdmissible

variable {C : Type u} [Category.{v} C] {I : ObjectProperty C}

/-- A row is admissible exactly when one of its colours is in the class. -/
theorem adm_iff (X : FreeMonoidalCategory (C × Bool)) : Adm I X ↔ ∃ V ∈ endColours X, I V := by
  induction X with
  | of p => simp [endColours_of]
  | unit =>
    rw [adm_unit, endColours_unit]
    simp
  | tensor X Y ihX ihY =>
    rw [adm_tensor, ihX, ihY, endColours_tensor]
    simp [or_and_right, exists_or]

variable [MonoidalCategory C] [RightRigidCategory C]

/-- Some row of a diagram next to one of its elementary graphs is admissible exactly when one of its
edges has a colour in the class. -/
theorem exists_mem_strandColours_iff {X Y : FreeMonoidalCategory (C × Bool)}
    (D : RibbonDiagramB C X Y) : RibbonDiagramB.HasAdm I D ↔ ∃ V ∈ strandColours D, I V := by
  induction D with
  | comp f g ihf ihg =>
    simp [hasAdm_comp, ihf, ihg, strandColours, or_and_right, exists_or]
  | tensor f g ihf ihg =>
    simp [hasAdm_tensor, ihf, ihg, strandColours, or_and_right,
      exists_or]
  | id X => simp [hasAdm_id, adm_iff, strandColours]
  | struct s =>
    simp [hasAdm_struct, adm_iff, endColours_eq_of_hom s, strandColours]
  | crossing X Y =>
    rw [hasAdm_crossing, adm_tensor, adm_tensor, or_comm (a := Adm I Y), or_self, adm_iff, adm_iff]
    simp [strandColours, or_and_right, exists_or]
  | crossingInv X Y =>
    rw [hasAdm_crossingInv, adm_tensor, adm_tensor, or_comm (a := Adm I Y), or_self, adm_iff,
      adm_iff]
    simp [strandColours, or_and_right, exists_or]
  | twist X => simp [hasAdm_twist, adm_iff, strandColours]
  | twistInv X => simp [hasAdm_twistInv, adm_iff, strandColours]
  | cup V => simp [hasAdm_cup, strandColours]
  | cap V => simp [hasAdm_cap, strandColours]
  | coupon X Y f =>
    simp [hasAdm_coupon, adm_iff, strandColours, or_and_right,
      exists_or]

/-- **Admissible diagrams.**  A closed diagram has an admissible row next to one of its elementary
graphs exactly when it is admissible. -/
theorem hasAdm_iff (L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) :
    RibbonDiagramB.HasAdm I L ↔ RibbonGraph.IsAdmissibleDiagram I L :=
  exists_mem_strandColours_iff L

end Published3.Links.RibbonAdmissible
