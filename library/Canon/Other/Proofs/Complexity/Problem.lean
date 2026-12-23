import Mathlib.Logic.Function.Basic
import Canon.Other.Proofs.Complexity.Basic

/-!
# Computational problems

A computational problem on bit strings consists of a promise on the inputs and, for each promised
input, a non-empty set of acceptable answers. Function problems, promise decision problems and
approximation problems are all of this kind.
-/

namespace Canon.Complexity

/-- A computational problem: a promise on the input strings together with the relation saying which
output strings are acceptable answers, every promised input having at least one acceptable answer.



-/
structure Problem where
  /-- The inputs on which the problem is posed. -/
  Promise : List Bool → Prop
  /-- `Acceptable x y` says that `y` is an acceptable answer on input `x`. -/
  Acceptable : List Bool → List Bool → Prop
  /-- Every promised input has an acceptable answer. -/
  exists_acceptable : ∀ x, Promise x → ∃ y, Acceptable x y

namespace Problem

variable {α β : Type*}

/-- A string function solves a problem if its value on each promised input is acceptable. -/
def IsSolvedBy (P : Problem) (g : List Bool → List Bool) : Prop :=
  ∀ x, P.Promise x → P.Acceptable x (g x)

/-- The problem of computing a total function on strings: the only acceptable answer on `x` is
`f x`. -/
def ofFun (f : List Bool → List Bool) : Problem where
  Promise _ := True
  Acceptable x y := y = f x
  exists_acceptable x := by simp

/-- The problem of computing `f : α → β` through string encodings: the promise is that the input
is the code of some element `a`, and then the only acceptable answer is the code of `f a`. -/
def ofEncoded (ea : α → List Bool) (hea : Function.Injective ea) (eb : β → List Bool) (f : α → β) :
    Problem where
  Promise x := ∃ a, ea a = x
  Acceptable x y := ∀ a, ea a = x → y = eb (f a)
  exists_acceptable _ h :=
    h.elim fun a ha => ⟨eb (f a), fun _ hb => by rw [hea (hb.trans ha.symm)]⟩

/-- A problem is in FP if some polynomial-time computable string function solves it.


-/
def InFP (P : Problem) : Prop :=
  ∃ g, PolyTimeComputable g ∧ P.IsSolvedBy g

end Problem

end Canon.Complexity
