/-
Isomorphism classes of simple modules.
-/
import Canon.AlgebraicTopology.TQFT.FiniteGauge.Coalgebra
import Canon.Lemmas.TensorCat.SimpleClass
import Mathlib.Algebra.Category.ModuleCat.Simple

/-!
# Isomorphism classes of simple modules

The classes of simple objects of a category are `TensorCat.SimpleClass`; for the modules over a ring
`ModuleCat.SimpleIsoClass` takes the classes of the simple modules.

## Main results

* `SharedLemmasB.simpleIsoClassEquiv`: over a ring, the two sets of classes correspond.
-/

universe u

open CategoryTheory TensorCat

namespace SharedLemmasB

variable (B : Type u) [Ring B]

/-- The classes of simple modules over a ring are the classes of simple objects of the category of
modules. -/
def simpleIsoClassEquiv : ModuleCat.SimpleIsoClass B ≃ SimpleClass (ModuleCat.{u} B) :=
  Quotient.congr
    { toFun := fun M => ⟨M.obj, (simple_iff_isSimpleModule' _).2 M.property⟩
      invFun := fun M => ⟨M.1, (simple_iff_isSimpleModule' _).1 M.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    fun _ _ => ⟨fun ⟨e⟩ => ⟨(ObjectProperty.ι _).mapIso e⟩, fun ⟨e⟩ => ⟨ObjectProperty.isoMk _ e⟩⟩

end SharedLemmasB
