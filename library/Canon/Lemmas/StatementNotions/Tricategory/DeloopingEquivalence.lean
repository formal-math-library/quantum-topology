/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StatementNotions.Tricategory.DeloopingClasses

/-!
# The homotopy category of a dicategory object and its delooping

The classes of 1-morphisms of a dicategory object in its homotopy category are those in its homotopy
2-category, so its homotopy category is equivalent to the monoidal category of its delooping.

## Main results

* `StatementNotions.HoCat.isEquivalence_classes`
* `StatementNotions.HoCat.isEquivalence_toDelooping`
-/

universe u v

open CategoryTheory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory

namespace StatementNotions.HoCat

open HomotopyOneCategory

/-- The classes of 1-morphisms in the homotopy category are those in the homotopy 2-category. -/
instance isEquivalence_classes {K : ConcreteTwoCategory.{u, v}} (C : Dicategory K) :
    (classes C).IsEquivalence where
  faithful := ⟨fun {_ _} => Quot.ind fun _ => Quot.ind fun _ h =>
    oneClass_eq_iff.2 (homMk_eq_iff.1 h)⟩
  full := ⟨Quotient.ind fun D => ⟨oneClass D.as, rfl⟩⟩
  essSurj := ⟨fun a => ⟨⟨a.as.cell⟩, ⟨Iso.refl _⟩⟩⟩

/-- The homotopy category is equivalent to the monoidal category of the delooping. -/
instance isEquivalence_toDelooping (C : Dicategory smc.{u, v}) : (toDelooping C).IsEquivalence :=
  isEquivalence_classes C

end StatementNotions.HoCat
