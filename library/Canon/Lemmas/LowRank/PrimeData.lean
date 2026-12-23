import Canon.Lemmas.LowRank.Data

/-!
# Primality of modular data

A modular category is prime when its only modular subcategories are the trivial one and the
category itself.  A fusion subcategory is a set of labels that contains the unit label and is
closed under the fusion rule, and it is modular exactly when the block of the `S`-matrix on its
labels is invertible; so primality is a condition on the fusion rule and the `S`-matrix alone.

* `ModularData.IsPrimeData N one S`: every set of labels that contains `one`, is closed under
  the fusion rule `N` and on which the block of `S` is invertible is `{one}` or the set of all
  labels.
-/

namespace ModularData

/-- Primality of modular data, as a condition on the fusion rule `N`, the unit label `one` and
the `S`-matrix: every finite set `K` of labels that contains `one`, that contains every label
occurring in the product of two of its labels, and on which the block of `S` is invertible
consists of `one` alone or of all labels. -/
def IsPrimeData {I R : Type*} [DecidableEq I] [CommRing R] (N : I → I → I → ℕ) (one : I)
    (S : Matrix I I R) : Prop :=
  ∀ K : Finset I, one ∈ K → (∀ i j l : I, i ∈ K → j ∈ K → N i j l ≠ 0 → l ∈ K) →
    IsUnit (Matrix.of fun a b : K => S a b).det → (∀ a ∈ K, a = one) ∨ ∀ a, a ∈ K

end ModularData
