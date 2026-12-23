import Canon.LanglandsStatement.HeckeActionOperad.Slots
import Canon.Lemmas.LanglandsTheory.Tori.FamilyTransform.UniversalParts
import Canon.Lemmas.MainEquivalence.TensorLinear.MarkedSides

/-!
# The module among the positions of operations of Hecke actions

Operators of Hecke actions take the module to the module.  So the parts of operations have two
sides, those whose output is the module and the others, and over the first ones the module is one of
the positions in between.

## Main definitions

* `SatakeTheory.MainEquivalence.outputSide`: the two sides.
* `SatakeTheory.MainEquivalence.moduleLeaf`: the module in between, as a natural transformation.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement LanglandsTheory.FamilyTransform
  LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- The position of the module. -/
abbrev modulePosition (X : HeckeActionOperad.{w}) : Fin (HeckeActionOperad.toFinPtd.obj X).card :=
  (Fin.natAdd _ (Fin.last _) : Fin X.positions)

/-- It is the only one of this kind. -/
theorem slot_eq_module_iff {X : HeckeActionOperad.{w}} (p : Fin X.positions) :
    X.slot p = .module ↔ p = modulePosition X := by
  refine ⟨fun h => ?_, fun h => h ▸ (slot_natAdd _).trans Fin.lastCases_last⟩
  induction p using Fin.addCases with
  | left a => rw [slot_castAdd] at h; cases h
  | right i =>
    rw [slot_natAdd] at h
    induction i using Fin.lastCases with
    | last => rfl
    | cast j => rw [Fin.lastCases_castSucc] at h; cases h

/-- Operators take the module to the module. -/
theorem positionMap_modulePosition {X Y : HeckeActionOperad.{w}} (f : X ⟶ Y) :
    positionMap HeckeActionOperad.toFinPtd f (modulePosition X) = some (modulePosition Y) := by
  have h := slot_positionsMap f (modulePosition X)
  rw [(slot_eq_module_iff _).2 rfl] at h
  obtain ⟨q, hq, hq'⟩ := Option.map_eq_some_iff.1 h
  exact hq.trans (congrArg some ((slot_eq_module_iff q).1 hq'))

/-- The parts of operations of Hecke actions, those with the module as output first. -/
def outputSide : UniversalPart HeckeActionOperad.toFinPtd.{w} ⥤ Fin 2 where
  obj x := if x.root = modulePosition x.tgt then 0 else 1
  map {x y} f := homOfLE (by
    by_cases h : y.root = modulePosition y.tgt
    · have := f.map_root
      rw [h, positionMap_modulePosition] at this
      rw [if_pos (Option.some_injective _ this).symm]
      exact Fin.zero_le _
    · rw [if_neg h]
      exact Fin.le_last _)

/-- One point for the parts with the module as output, none for the others. -/
abbrev moduleMark : UniversalPart HeckeActionOperad.toFinPtd.{w} ⥤ FinPtd.{w} :=
  outputSide ⋙ markChain

/-- The module in between lies under the output exactly if the output is the module. -/
theorem modulePosition_mem_leaves {x : UniversalPart HeckeActionOperad.toFinPtd.{w}} :
    modulePosition x.mid ∈ x.leaves ↔ x.root = modulePosition x.tgt := by
  rw [UniversalPart.mem_leaves, positionMap_modulePosition, Option.some_inj, eq_comm]

/-- The module among the positions in between under the output. -/
def leafOfModule (x : UniversalPart HeckeActionOperad.toFinPtd.{w}) : Option (Fin x.leaves.card) :=
  if h : modulePosition x.mid ∈ x.leaves then
    some ((x.leaves.orderIsoOfFin rfl).symm ⟨_, h⟩) else none

/-- It moves with the parts. -/
theorem leafOfModule_bind {x y : UniversalPart HeckeActionOperad.toFinPtd.{w}} (f : x ⟶ y)
    (h : modulePosition x.mid ∈ x.leaves) :
    (leafOfModule x).bind (UniversalPart.leavesMap f) = leafOfModule y := by
  have e : x.leaves.orderEmbOfFin rfl ((x.leaves.orderIsoOfFin rfl).symm ⟨_, h⟩) =
      modulePosition x.mid :=
    congrArg Subtype.val ((x.leaves.orderIsoOfFin rfl).apply_symm_apply ⟨_, h⟩)
  rw [leafOfModule, dif_pos h, Option.bind_some, UniversalPart.leavesMap, e,
    positionMap_modulePosition, Option.bind_some, leafOfModule]

/-- The module among the positions in between. -/
def moduleLeaf : moduleMark.{w} ⟶ UniversalPart.toFinPtd HeckeActionOperad.toFinPtd where
  app x _ := leafOfModule x
  naturality x y f := by
    funext i
    have hi := markMap_cases (outputSide.map f) i
    change (markMap (outputSide.map f) i).bind (fun _ => leafOfModule y) =
      (leafOfModule x).bind (UniversalPart.leavesMap f)
    by_cases hx : modulePosition x.mid ∈ x.leaves
    · rw [leafOfModule_bind f hx]
      by_cases hy : modulePosition y.mid ∈ y.leaves
      · obtain ⟨j, hj⟩ := hi.1 (if_pos (modulePosition_mem_leaves.1 hy))
        rw [hj, Option.bind_some]
      · rw [hi.2 (if_neg fun h => hy (modulePosition_mem_leaves.2 h)), Option.bind_none,
          leafOfModule, dif_neg hy]
    · have : outputSide.obj x = 1 := if_neg fun h => hx (modulePosition_mem_leaves.2 h)
      exact Fin.elim0 (Fin.cast (congrArg (fun a => (markChain.obj a).card) this) i)

end SatakeTheory.MainEquivalence
