/-
Multisets grown from the last candidate, with a test on what may still follow.
-/
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.Multisets

/-!
# Multisets grown from the last candidate

The lists of `multisets`, each grown from its first entry, so that a candidate is fixed before all
candidates that come earlier in the list; a test on the candidates that remain cuts a branch.

## Main definitions

* `FarTopology.Subf.backMultisets`: the enumeration.
-/

namespace FarTopology.Subf

variable {β : Type*}

/-- The lists obtained from `acc` by appending copies of `b`, at most `f` of them, stopping at the
first list that fails the test `P`. -/
def backGrow (P : List β → Bool) (b : β) : ℕ → List β → List (List β)
  | 0, acc => [acc]
  | f + 1, acc => acc :: if P (acc ++ [b]) then backGrow P b f (acc ++ [b]) else []

/-- The lists that prolong `acc` by the candidates in their order, of length at most `N`, that
pass `P` at every stage and, with the candidates that remain at that stage, the test `R`. -/
def backMultisets (P : List β → Bool) (R : List β → List β → Bool) (N : ℕ) :
    List β → List β → List (List β)
  | [], acc => if R [] acc then [acc] else []
  | b :: bs, acc => if R (b :: bs) acc then
      (backGrow P b (N - acc.length) acc).flatMap (backMultisets P R N bs) else []

end FarTopology.Subf
