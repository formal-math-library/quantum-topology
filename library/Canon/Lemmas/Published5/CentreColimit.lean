/-
The tensor product of the Drinfeld centre preserves colimits.
-/
import Canon.Lemmas.TensorCat.DrinfeldCenterColimit
import Canon.Lemmas.TensorCat.ToricRep

/-!
# The tensor product of the Drinfeld centre preserves colimits

If a monoidal category has small colimits, preserved by tensoring on either side, then tensoring in
its Drinfeld centre preserves small colimits as well.  This is the case for the toric code.
-/

universe v u

open CategoryTheory MonoidalCategory Limits TensorCat DrinfeldCenter

namespace Published5

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [HasColimitsOfSize.{0, 0} D]
variable [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- Tensoring on the left in the Drinfeld centre preserves small colimits. -/
theorem preservesColimits_tensorLeft_center (X : DrinfeldCenter D) :
    PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
  ⟨fun {_} _ => ⟨fun {K} => ⟨fun {c} hc => by
    have := preservesColimit_forget K
    have h : IsColimit ((tensorLeft ((forget D).obj X)).mapCocone ((forget D).mapCocone c)) :=
      isColimitOfPreserves _ (isColimitOfPreserves (forget D) hc)
    exact ⟨isColimitOfForget (c := (tensorLeft X).mapCocone c) h⟩⟩⟩⟩

/-- Tensoring on the right in the Drinfeld centre preserves small colimits. -/
theorem preservesColimits_tensorRight_center (X : DrinfeldCenter D) :
    PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
  ⟨fun {_} _ => ⟨fun {K} => ⟨fun {c} hc => by
    have := preservesColimit_forget K
    have h : IsColimit ((tensorRight ((forget D).obj X)).mapCocone ((forget D).mapCocone c)) :=
      isColimitOfPreserves _ (isColimitOfPreserves (forget D) hc)
    exact ⟨isColimitOfForget (c := (tensorRight X).mapCocone c) h⟩⟩⟩⟩

/-- The category of the toric code has small colimits. -/
instance hasColimits_toricRep : HasColimitsOfSize.{0, 0} ToricRep :=
  inferInstanceAs (HasColimitsOfSize.{0, 0} (Rep.{0} ℂ (ℤˣ × ℤˣ)))

end Published5
