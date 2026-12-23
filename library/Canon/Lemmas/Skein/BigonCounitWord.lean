/-
The counit of the generators and words attached to signs.
-/
import Canon.Lemmas.QuantumGroup.OqSL2.Coalgebra

/-!
# The counit of words in the bigon algebra

## Main results

* `QuantumGroup.OqSL2.counit_signGen`: the counit of the generator attached to a pair of signs: `1`
  if the signs are equal, `0` otherwise.
* `QuantumGroup.OqSL2.counit_signWord`: the counit of the word attached to two sequences of signs:
  `1` if the sequences are equal, `0` otherwise.
-/

namespace QuantumGroup.OqSL2

variable {R : Type*} [CommRing R] {q : Rˣ}

/-- The counit of the generator attached to a pair of signs: `1` if the signs are equal, `0`
otherwise. -/
theorem counit_signGen (s t : ℤˣ) :
    counit (signGen s t : OqSL2 R q) = if s = t then 1 else 0 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl
  · rw [signGen_one_one, counit_a, if_pos rfl]
  · rw [signGen_one_neg_one, counit_b, if_neg (by decide)]
  · rw [signGen_neg_one_one, counit_c, if_neg (by decide)]
  · rw [signGen_neg_one_neg_one, counit_d, if_pos rfl]

/-- The counit of the word attached to two sequences of signs: `1` if the sequences are equal,
`0` otherwise. -/
theorem counit_signWord {n : ℕ} (η μ : Fin n → ℤˣ) :
    counit (signWord η μ : OqSL2 R q) = if η = μ then 1 else 0 := by
  induction n with
  | zero => rw [signWord_zero, map_one, if_pos (funext fun i => i.elim0)]
  | succ n ih =>
    rw [signWord_succ, map_mul, counit_signGen, ih]
    by_cases h : η = μ
    · subst h
      simp
    · rw [if_neg h]
      by_cases h1 : η (Fin.last n) = μ (Fin.last n)
      · rw [if_pos h1, one_mul, if_neg]
        intro h2
        refine h (funext fun j => ?_)
        induction j using Fin.lastCases with
        | last => exact h1
        | cast j => exact congrFun h2 j
      · rw [if_neg h1, zero_mul]

end QuantumGroup.OqSL2
