import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import Mathlib.Topology.Algebra.Valued.WithVal


open scoped RestrictedProduct Valued

noncomputable section

namespace FunctionField

variable (k F : Type*) [Field k] [Field F] [Algebra k F]

def Place : Type _ :=
  {A : ValuationSubring F // A ≠ ⊤ ∧ ∀ c : k, algebraMap k F c ∈ A}

variable {k F}

namespace Place

def valuation (x : Place k F) : Valuation F x.1.ValueGroup := x.1.valuation

abbrev Completion (x : Place k F) : Type _ := x.valuation.Completion

abbrev integers (x : Place k F) : Subring x.Completion := 𝒪[x.Completion]

abbrev ResidueField (x : Place k F) : Type _ := 𝓀[x.Completion]

def residueCard (x : Place k F) : ℕ := Nat.card x.ResidueField

def IsUniformizer (x : Place k F) (π : x.integers) : Prop :=
  IsLocalRing.maximalIdeal x.integers = Ideal.span {π}

end Place

variable (k F)

abbrev AdeleRing : Type _ := Πʳ x : Place k F, [x.Completion, x.integers]

instance : Fact (∀ x : Place k F, IsOpen (x.integers : Set x.Completion)) :=
  ⟨fun _ => Valued.isOpen_integer _⟩

def integralAdeles : Subring (AdeleRing k F) where
  carrier := {a | ∀ x, a x ∈ x.integers}
  mul_mem' ha hb x := mul_mem (ha x) (hb x)
  one_mem' _ := one_mem _
  add_mem' ha hb x := add_mem (ha x) (hb x)
  zero_mem' _ := zero_mem _
  neg_mem' ha x := neg_mem (ha x)

end FunctionField

end
