import Canon.LanglandsStatement.GlobalNode
import Canon.Lemmas.LanglandsTheory.Sections.Fibres.Positions
import Canon.Lemmas.SatakeTheory.GivenTransport.Inputs
import Canon.Lemmas.SatakeTheory.Tori.Fibres.ModuleTuplesDescent

/-!
# The module among the colours of a tuple

The spectral points over the part at the module of a tuple are local systems with as many points of
the curve as the module has labels.  Transport along a map to another module restricts the points
along the map of labels.

## Main definitions and results

* `SatakeTheory.slotLabel_module`, `SatakeTheory.slotLabel_colour_module`: the maps of labels.
* `SatakeTheory.moduleSystems`: the spectral points at the module.
* `SatakeTheory.isTransportedMap_moduleSystems`: their transport.
-/

universe u w

open CategoryTheory AlgebraicGeometry Limits DerivedGeometry InfinityCat LanglandsStatement SSet
  LanglandsStatement.HeckeActionOperad LanglandsTheory.ModuleLabels LanglandsTheory.SpectralFibration
open LanglandsTheory.Sections (positionPoints positionOperation)

noncomputable section

namespace SatakeTheory

section Labels

variable {Y Z : HeckeActionOperad.{w}} (f : Y ⟶ Z) {s : Slot Y} {t : Slot Z}

/-- Labels of the module go to labels of the module. -/
theorem slotLabel_module (hs : s = .module) (ht : t = .module) (h) (i : Fin s.labels) :
    Fin.cast (congrArg Slot.labels ht) (slotLabel f s t h i) =
      f.label (Fin.cast (congrArg Slot.labels hs) i) := by
  subst hs ht
  rfl

/-- The labels of a colour that acts go where it acts. -/
theorem slotLabel_colour_module {a} (hs : s = .colour a) (ht : t = .module) (h) {e}
    (he : f.act a = some e) (i : Fin s.labels) :
    Fin.cast (congrArg Slot.labels ht) (slotLabel f s t h i) =
      e (Fin.cast (congrArg Slot.labels hs) i) := by
  subst hs ht
  exact congrFun (Option.get_of_eq_some _ he) i

end Labels

variable (Y : HeckeActionOperad.{u + 1})

/-- The operation of the part at the module. -/
abbrev modulePart : HeckeOperation.{u} :=
  positionOperation (π := toFinPtd) (ComposableArrows.mk₀ Y) (ModuleOperation.modulePosition Y)

/-- Its output is the module. -/
theorem outputSlot_modulePart : outputSlot (modulePart Y) = .module :=
  (slot_natAdd _).trans Fin.lastCases_last

/-- Its labels are those of the module. -/
abbrev partLabels : Fin (outputSlot (modulePart Y)).labels ≃ ULift.{u} (Fin Y.size) :=
  (finCongr (congrArg Slot.labels (outputSlot_modulePart Y))).trans Equiv.ulift.symm

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- **The spectral points at the module** as local systems with a tuple. -/
def moduleSystems :
    positionPoints (dgOperations X W) (ComposableArrows.mk₀ Y) (ModuleOperation.modulePosition Y) ⟶
      (Prestack.dgPoints (localSystemsWithTuples X W (ULift.{u} (Fin Y.size))) : SSet.{u + 1}) :=
  moduleTuples X W (outputSlot_modulePart Y) (partLabels Y)

/-- They keep the dg algebras. -/
theorem moduleSystems_algebra :
    moduleSystems Y X W ≫ Prestack.dgPoints.algebra _ = pullback.snd _ _ ≫ dgAlgebrasOf X W :=
  moduleTuples_algebra _ _ _ _

variable {Y X W} {t : ℕ} (f : Y ⟶ HeckeActionOperad.moduleObject t)

/-- The map of labels of the module. -/
abbrev moduleLabelMap (i : ULift.{u} (Fin Y.size)) : ULift.{u} (Fin t) :=
  ULift.up (f.label i.down)

/-- **Transport of the spectral points at the module** restricts the tuples along the map of
labels. -/
theorem isTransportedMap_moduleSystems
    (h : positionMap toFinPtd f (ModuleOperation.modulePosition Y) = some (labelRoot.{u} t)) :
    IsTransportedMap (dgAlgebrasOf X W) (toInput h)
      (Prestack.dgPoints.algebra (localSystemsWithTuples X W (ULift.{u} (Fin Y.size))))
      (operationSystems X W f ≫ Prestack.dgPointsMap (tupleChange X W (moduleLabelMap f)))
      (moduleSystems Y X W) :=
  isTransportedMap_moduleTuples (f := toInput h) (operationLabels f) (partLabels Y)
    (φ := moduleLabelMap f) (fun i => congrArg ULift.up (slotLabel_module f
      (outputSlot_modulePart Y) (outputSlot_labelIdentity t)
        (slotMap_outputSlot ((SubOperation.toOperation (.mk₁ f)).map (toInput h))) i))
    (outputSlot_labelIdentity t) (outputSlot_modulePart Y)

end SatakeTheory

end
