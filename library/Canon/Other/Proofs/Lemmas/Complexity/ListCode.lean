import Canon.Other.Proofs.Complexity.Encoding

/-!
# The code of a list as a concatenation

The code of a list is written entry by entry, so that a loop can emit it. The entries are often
numbers with a flag.

## Main results

* `Canon.Complexity.listCode_eq_flatMap`.
* `Canon.Complexity.length_le_length_listCode`: a list is no longer than its code.
-/

namespace Canon.Complexity

open Computability

/-- The code of a number with a flag, as of a literal or of a braid letter: the flag, then the
number in unary. -/
def flaggedNatCode (l : ℕ × Bool) : List Bool :=
  l.2 :: unaryEncodeNat l.1

/-- The unary code determines the number. -/
theorem unaryEncodeNat_injective : Function.Injective unaryEncodeNat :=
  Function.LeftInverse.injective unary_decode_encode_nat

/-- A list code is the concatenation of the entries, each paired with the empty word. -/
theorem listCode_eq_flatMap {α : Type*} (c : α → List Bool) (l : List α) :
    listCode c l = l.flatMap fun a => pairCode (c a) [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [listCode, ih, pairCode]

/-- A list is no longer than its code. -/
theorem length_le_length_listCode {α : Type*} (c : α → List Bool) (l : List α) :
    l.length ≤ (listCode c l).length := by
  induction l with
  | nil => simp
  | cons a l ih => rw [listCode, length_pairCode, List.length_cons]; omega

end Canon.Complexity
