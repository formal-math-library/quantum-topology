import Mathlib.Data.Set.Restrict
import Mathlib.Algebra.Group.End
import Mathlib.Logic.Function.Iterate

namespace Set

variable {α : Type*}

def IsClosedUnder (op : α → α → α) (s : Set α) : Prop :=
  ∀ ⦃a : α⦄, a ∈ s → ∀ ⦃b : α⦄, b ∈ s → op a b ∈ s

end Set
