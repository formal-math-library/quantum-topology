import Canon.InfinityCat.RightAdjointValueAt
import Canon.InfinityCat.UnitVertex
import Canon.Lemmas.DerivedGeometry.MappingPrestack.PointValues
import Canon.Lemmas.DerivedGeometry.MappingPrestack.UncurryEquivalence
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.MappingPrestack.Proofs.MappingStackOfEquivalence

/-!
# Mapping prestacks: currying and the mapping stack

Over a field of characteristic zero composition with evaluation into a mapping prestack is an
equivalence, natural in the source, and maps into a derived stack form a derived stack.

## Main results

* `DerivedGeometry.isDerivedStack_mappingPrestack`: the mapping stack.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u}

/-- **Maps into a derived stack form a derived stack.** -/
theorem isDerivedStack_mappingPrestack [Field k] [CharZero k] (Z W : Prestack k)
    (hW : IsDerivedStack W.obj) : IsDerivedStack (mappingFibration Z.obj W.obj) :=
  isDerivedStack_mappingFibration_of_isEquivalence (isEquivalence_toAnimated k) Z.2 hW

end SatakeTheory.RankOne.DerivedGeometry

end
