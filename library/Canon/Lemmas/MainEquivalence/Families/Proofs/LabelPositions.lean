import Canon.Lemmas.MainEquivalence.Families.Proofs.CoverActions

/-!
# Positions of a colour and of the module beside it

A colour acts on the module beside it.  Before the action there are two positions, one for the
module and one for the colour, and both go to the module after it.

## Main definitions and results

* `SatakeTheory.MainEquivalence.LabelParts.selectModule`, `selectColour`, `selectBoth`: the positions.
* `SatakeTheory.MainEquivalence.LabelParts.disjoint_select`: the first two are disjoint.
* `SatakeTheory.MainEquivalence.LabelParts.selectBoth_eq`: the third is their union.
-/

noncomputable section

universe u w

open CategoryTheory InfinityCat InfinityCat.Operators LanglandsStatement SatakeTheory.ModuleFibre
open LanglandsStatement.HeckeActionOperad (positionsMap toFinPtd)
open ModuleOperation (modulePosition)

namespace SatakeTheory.MainEquivalence.LabelParts

variable (n : ℕ)

/-- The position of the module, -/
@[reducible] def selectModule : (start.{u} n).part ⟶ FinPtd.of.{u + 1} 1 :=
  PartTuple.Hom.part (PartTuple.fromAll (𝟙 _) : start.{u} n ⟶ module n)

/-- that of the colour, -/
@[reducible] def selectColour : (start.{u} n).part ⟶ FinPtd.of.{u + 1} 1 :=
  PartTuple.Hom.part (PartTuple.fromAll (𝟙 _) : start.{u} n ⟶ colour n)

/-- and both of them. -/
@[reducible] def selectBoth : (start.{u} n).part ⟶ FinPtd.of.{u + 1} 1 :=
  PartTuple.Hom.part (PartTuple.fromAll (Ends.isInitial.{u + 1}.to ⟨1⟩) : start.{u} n ⟶ finish n)

section

variable {D : Type w} [Category.{0} D] {F : D ⥤ FinPtd.{w}} {X : D} {i j : Fin (F.obj X).card}

private theorem part_of_ne (h : i ≠ j) : PartTuple.Hom.part
    (PartTuple.fromAll (𝟙 X) : PartTuple.all X ⟶ PartTuple.atPosition (F := F) X i) j = none :=
  (congrArg (Option.bind · _) (congrFun (F.map_id X) j)).trans
    (Option.eq_none_iff_forall_ne_some.2 fun _ hl =>
      h ((PartTuple.atPosition (F := F) X i).select_eq_some.1 hl))

private theorem part_self (l : Fin 1) : PartTuple.Hom.part
    (PartTuple.fromAll (𝟙 X) : PartTuple.all X ⟶ PartTuple.atPosition (F := F) X i) i = some l :=
  (congrArg (Option.bind · _) (congrFun (F.map_id X) i)).trans
    ((PartTuple.atPosition (F := F) X i).select_eq_some.2 rfl)

end

private theorem selectModule_zero : selectModule.{u} n (0 : Fin 2) = none :=
  part_of_ne fun h => Nat.one_ne_zero (congrArg Fin.val h)

private theorem selectModule_one : selectModule.{u} n (1 : Fin 2) = some (0 : Fin 1) :=
  part_self (0 : Fin 1)

private theorem selectColour_zero : selectColour.{u} n (0 : Fin 2) = some (0 : Fin 1) :=
  part_self (0 : Fin 1)

private theorem selectColour_one : selectColour.{u} n (1 : Fin 2) = none :=
  part_of_ne fun h => Nat.zero_ne_one (congrArg Fin.val h)

theorem disjoint_select : Disjoint (selectModule n) (selectColour n) := fun (i : Fin 2) => by
  match i with
  | 0 => exact .inl (selectModule_zero n)
  | 1 => exact .inr (selectColour_one n)

/-- All positions go to the module. -/
theorem positionMap_colourAction (i : Fin (start.{u} n).part.card) :
    InfinityCat.positionMap toFinPtd (colourAction.{u + 1} n id) i =
      some (modulePosition (HeckeActionOperad.moduleObject.{u + 1} (n + 1))) := by
  change positionsMap (colourAction n id) i = _
  induction i using Fin.addCases with
  | left a => exact (Fin.addCases_left _).trans (if_pos rfl)
  | right b =>
    obtain rfl : b = Fin.last _ := Subsingleton.elim (α := Fin 1) _ _
    exact ModuleOperation.positionsMap_modulePosition _

theorem selectBoth_apply (i : Fin (start.{u} n).part.card) :
    selectBoth.{u} n i = some (0 : Fin 1) :=
  (congrArg (Option.bind · _) (positionMap_colourAction n i)).trans
    ((finish.{u} n).select_eq_some.2 rfl)

theorem selectBoth_eq_map : selectBoth.{u} n = toFinPtd.map (colourAction.{u + 1} n id) :=
  funext fun i => (selectBoth_apply n i).trans ((positionMap_colourAction n i).trans
    (congrArg some (Subsingleton.elim (α := Fin 1) _ _))).symm

theorem selectBoth_eq : selectBoth n = union (selectModule n) (selectColour n) :=
  funext fun (i : Fin 2) => by
  refine (selectBoth_apply n i).trans ?_
  match i with
  | 0 => exact (congrArg₂ Option.or (selectModule_zero n) (selectColour_zero n)).symm
  | 1 => exact (congrArg₂ Option.or (selectModule_one n) (selectColour_one n)).symm

end SatakeTheory.MainEquivalence.LabelParts

end
