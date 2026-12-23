/-
The simple families over a system of 6j-symbols.
-/
import Canon.Published3.TensorCat.SixjCat
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The simple families over a system of 6j-symbols

The families of vector spaces over a system of 6j-symbols that are a line at one label and zero at
the others.
-/

universe u w

namespace Published3.SixjSymbols

variable {k : Type u} [Field k] {M : Type w} [Fintype M] [DecidableEq M]

/-- The object with a line at the label `a` and zero elsewhere. -/
def line (D : SixjSymbols k M) (a : M) : D.Cat where
  space b := ULift.{w} (PLift (b = a)) → k

/-- The line at `a` has dimension one at `a` and zero at the other labels. -/
theorem finrank_line (D : SixjSymbols k M) (a b : M) :
    Module.finrank k ((line D a).space b) = if b = a then 1 else 0 := by
  change Module.finrank k (ULift.{w} (PLift (b = a)) → k) = _
  split_ifs with h
  · have : Unique (ULift.{w} (PLift (b = a))) := ⟨⟨⟨⟨h⟩⟩⟩, fun _ => rfl⟩
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_unique]
  · have : IsEmpty (ULift.{w} (PLift (b = a))) := ⟨fun x => h x.down.down⟩
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_eq_zero]

/-- The line at `a` is not zero at `a`. -/
theorem nontrivial_line (D : SixjSymbols k M) (a : M) : Nontrivial ((line D a).space a) :=
  have : Nonempty (ULift.{w} (PLift (a = a))) := ⟨⟨⟨rfl⟩⟩⟩
  inferInstanceAs (Nontrivial (ULift.{w} (PLift (a = a)) → k))

end Published3.SixjSymbols
