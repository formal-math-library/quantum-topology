/-
The sign in which letters of a composite boundary field are exchanged.
-/
import Canon.FieldTheory.BVBFV.CompositeFields

/-!
# The exchange of letters of a composite field

A functional of composite boundary fields is unchanged, up to a sign, when two letters of a word are
exchanged.  The sign is not the one of two fields of the degree `a` of a letter: it is fixed by the
product `∫ u 𝔸ⁱ • ∫ v 𝔸ʲ`, in which the composite field of the letters `i`, `j` stands with the
exponent `a (n + v) + u n`.  The product is graded commutative when an exchange costs the Koszul
sign of the two fields inserted at the letters, of degree `d - 2 = n - 1` for `[𝔸ⁱ 𝔸ʲ]` and `1` for
`[𝔹ᵢ 𝔹ⱼ]`.

## Main results

* `QuantisationTheory.BVBFV.negOnePow_letters`: the sign of an exchange of two letters.

This file contains a lemma only.
-/

namespace QuantisationTheory.BVBFV

/-- **The sign of an exchange of letters**: for coefficients of degrees `u` and `v` the composite
fields of the letters `i`, `j` and `j`, `i` enter the products `∫ u 𝔸ⁱ • ∫ v 𝔸ʲ` and
`∫ v 𝔸ʲ • ∫ u 𝔸ⁱ` with the exponents `a (n + v) + u n` and `a (n + u) + v n`.  The quotient of the two
signs, times the Koszul signs of the two integrals and of `u` and `v`, is the Koszul sign of two
fields of degree `n - 1` for letters `𝔸` and of degree `1` for letters `𝔹`. -/
theorem negOnePow_letters (n : ℕ) (inA : Bool) (u v : ℤ) :
    let a := BVBFV.compositeDegree n inA 1
    ((a * (n + v) + u * n) + (a * (n + u) + v * n) + (u + a - n) * (v + a - n) + u * v).negOnePow =
      ((if inA then (n : ℤ) - 1 else 1) * (if inA then (n : ℤ) - 1 else 1)).negOnePow := by
  intro a
  rw [Int.negOnePow_eq_iff]
  cases inA
  · refine ⟨n * (n - 1) + (n - 1) * (u + v) + u * v, ?_⟩
    simp only [a, BVBFV.compositeDegree, Bool.false_eq_true, if_false]
    push_cast
    ring
  · refine ⟨n + (u + v) + u * v, ?_⟩
    simp only [a, BVBFV.compositeDegree, if_true]
    push_cast
    ring

end QuantisationTheory.BVBFV
