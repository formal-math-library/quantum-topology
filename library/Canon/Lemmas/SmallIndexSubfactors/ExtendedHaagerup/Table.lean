import Mathlib.Init

/-!
# Decision trees for tables indexed by numbers

A table is a binary tree; a lookup compares the number with the thresholds at the branches, so its
evaluation takes logarithmically many comparisons.

## Main definitions

* `SmallIndexSubfactors.ExtendedHaagerup.Table`, `Table.get`.
-/

namespace SmallIndexSubfactors

namespace ExtendedHaagerup

/-- A table of values in `A` indexed by natural numbers. -/
inductive Table (A : Type) : Type where
  /-- A constant table. -/
  | leaf : A → Table A
  /-- The first table below the threshold, the second from it on. -/
  | branch : Nat → Table A → Table A → Table A

/-- The value of a table at a number. It is defined by the recursor, which the kernel evaluates
several times faster than a structural recursion. -/
noncomputable def Table.get {A : Type} (t : Table A) : Nat → A :=
  Table.rec (motive := fun _ => Nat → A) (fun x _ => x)
    (fun p _ _ l r n => bif Nat.ble p n then r n else l n) t

end ExtendedHaagerup

end SmallIndexSubfactors
