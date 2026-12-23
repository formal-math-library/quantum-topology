import Mathlib.Computability.Language
import Mathlib.Computability.TuringMachine.Computable
import Canon.Other.Proofs.Complexity.Encoding

/-!
# Polynomial time, and the classes P, NP and coNP

The machine model is Mathlib's bundled multi-stack Turing machine `Turing.FinTM2`; its running
time is the number of its steps. Inputs and outputs are bit strings; decision problems are
languages of bit strings.

## Main definitions

* `Canon.Complexity.PolyTimeComputable`: the functions on bit strings in FP.
* `Canon.Complexity.PolyTimeComputableOn`: the same for a problem whose instances and answers
  are given through codes.
* `Canon.Complexity.problemLanguage`: the language of the codes of the positive instances.
* `Canon.Complexity.P`, `Canon.Complexity.NP`, `Canon.Complexity.coNP`.

Decidability without a time bound is Mathlib's `ComputablePred`.
-/

namespace Canon.Complexity

open Computability

/-- A function on bit strings is computable in polynomial time (is in FP) when a Turing machine
computes it within a number of steps bounded by a polynomial in the length of the input.

-/
def PolyTimeComputable (f : List Bool → List Bool) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime id id f)

/-- The problem of computing `f`, with instances coded by `ea` and answers by `eb`, is solvable in
polynomial time: some Turing machine turns the code of every instance `a` into the code of `f a`
within a number of steps bounded by a polynomial in the length of the code of `a`.


-/
def PolyTimeComputableOn {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (f : α → β) :
    Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime ea eb f)

/-- The language of a decision problem: the codes of the instances for which the answer is yes.


-/
def problemLanguage {α : Type*} (ea : α → List Bool) (p : α → Prop) : Language Bool :=
  {s | ∃ a, p a ∧ ea a = s}

/-- The class P: languages whose membership test is computable in polynomial time.


-/
def P : Set (Language Bool) :=
  {L | ∃ f : List Bool → Bool, PolyTimeComputableOn id encodeBool f ∧ ∀ x, x ∈ L ↔ f x = true}

/-- The class NP: `x` is in the language exactly when some certificate `y`, of length bounded by a
polynomial in the length of `x`, makes a verifier in P accept the pair `(x, y)`.


-/
def NP : Set (Language Bool) :=
  {L | ∃ p : Polynomial ℕ, ∃ V ∈ P,
    ∀ x, x ∈ L ↔ ∃ y : List Bool, y.length ≤ p.eval x.length ∧ pairCode x y ∈ V}

/-- The class coNP: languages whose complement is in NP.


-/
def coNP : Set (Language Bool) :=
  {L | Lᶜ ∈ NP}

end Canon.Complexity
