/-
The pairing of words in the generators of a quantum group, for different normalisations.
-/
import Canon.Published3.QuantumGroup.WordPairing

/-!
# The normalisation of the pairing of words

* `Published3.QuantumGroup.wordPairing_one_cons`: the recursion of the pairing of words with the
  values `⟨F_i, E_i⟩ = 1`.
* `Published3.QuantumGroup.wordPairing_eq_prod_mul`: the pairing with the values `⟨F_i, E_i⟩ = c i` is
  the one with the values `1`, multiplied by the numbers `c i` of the letters.
-/

namespace Published3.QuantumGroup

variable {I : Type*} {k : Type*} [CommRing k] (q : kˣ) (C : _root_.QuantumGroup.CartanDatum I)

open Classical in
/-- The pairing with the values `⟨F_i, E_i⟩ = 1`, letter by letter. -/
theorem wordPairing_one_cons (i : I) (u v : List I) : wordPairing q C (1 : I → k) (i :: u) v =
    ∑ p : Fin v.length, if v.get p = i then
      ((q ^ ((v.take p).map (C.pairing i)).sum : kˣ) : k) * wordPairing q C 1 u (v.eraseIdx p)
        else 0 := by
  rw [wordPairing, Pi.one_apply, one_mul]

/-- The pairing with the values `⟨F_i, E_i⟩ = c i` is the one with the values `1`, multiplied by the
product of the numbers `c i` over the letters. -/
theorem wordPairing_eq_prod_mul (c : I → k) (u v : List I) :
    wordPairing q C c u v = (u.map c).prod * wordPairing q C 1 u v := by
  classical
  induction u generalizing v with
  | nil => rw [wordPairing, wordPairing, List.map_nil, List.prod_nil, one_mul]
  | cons i u ih =>
    rw [wordPairing, wordPairing_one_cons, List.map_cons, List.prod_cons, mul_assoc]
    refine congrArg (c i * ·) ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [ih, mul_ite, mul_zero, mul_left_comm]

end Published3.QuantumGroup
