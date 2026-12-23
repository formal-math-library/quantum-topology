import Mathlib.Data.Set.Defs
import Mathlib.Logic.Relation

namespace Relation

variable {α : Type*}

def Confluent (r : α → α → Prop) : Prop :=
  ∀ a b : α, EqvGen r a b → Join (ReflTransGen r) a b

def LocallyConfluent (r : α → α → Prop) : Prop :=
  ∀ a b c : α, r a b → r a c → Join (ReflTransGen r) b c

def Terminating (r : α → α → Prop) : Prop :=
  WellFounded (flip r)

def IsNormalForm (r : α → α → Prop) (a : α) : Prop :=
  ∀ b : α, ¬ r a b

def normalForms (r : α → α → Prop) : Set α :=
  {a | IsNormalForm r a}

@[simp]
theorem mem_normalForms (r : α → α → Prop) (a : α) : a ∈ normalForms r ↔ IsNormalForm r a :=
  Iff.rfl

end Relation
