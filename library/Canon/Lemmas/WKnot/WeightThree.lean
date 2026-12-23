import Canon.Lemmas.WKnot.WeightSystem
import Canon.Lemmas.WKnot.DegreeTwo

/-!
# The weight system in degrees at most three

The sum over the permutations of a set with one, two or three points, written out, and the
values of the weight system that follow: the diagram with one arrow has weight `X 0`, the
diagram of two crossed arrows has weight `X 0 ^ 2 - X 1`, and the alternating sum of the
eight diagrams of the wheel with three spokes has weight `X 2`. So the wheel with three
spokes does not vanish in the space of arrow diagrams, and it is not a combination of
products of the arrow and the wheel with two spokes.
-/

namespace WKnot

open Finset

section CycleSum

variable {A : Type*} [CommRing A]

/-- The two permutations of the set `{0, 1}`. -/
theorem cycleSum_zero_one (x : ℕ → A) (B : ℕ → ℕ → A) :
    cycleSum x B ({0, 1} : Finset ℕ) =
      x 1 ^ 2 * (B 0 0 * B 1 1) + x 2 * (B 0 1 * B 1 0) := by
  have e : (({0, 1} : Finset ℕ).erase 0).powerset = {∅, {1}} := by decide
  have e1 : ({0, 1} : Finset ℕ) \ insert 0 ∅ = {1} := by decide
  have e2 : ({0, 1} : Finset ℕ) \ insert 0 {1} = ∅ := by decide
  rw [cycleSum_eq_sum x B (show (0 : ℕ) ∈ ({0, 1} : Finset ℕ) by decide), e,
    sum_insert (by decide), sum_singleton, e1, e2, card_empty, card_singleton, pathSum_empty,
    pathSum_singleton, cycleSum_singleton, cycleSum_empty]
  ring

/-- The two permutations of the set `{1, 2}`. -/
theorem cycleSum_one_two (x : ℕ → A) (B : ℕ → ℕ → A) :
    cycleSum x B ({1, 2} : Finset ℕ) =
      x 1 ^ 2 * (B 1 1 * B 2 2) + x 2 * (B 1 2 * B 2 1) := by
  have e : (({1, 2} : Finset ℕ).erase 1).powerset = {∅, {2}} := by decide
  have e1 : ({1, 2} : Finset ℕ) \ insert 1 ∅ = {2} := by decide
  have e2 : ({1, 2} : Finset ℕ) \ insert 1 {2} = ∅ := by decide
  rw [cycleSum_eq_sum x B (show (1 : ℕ) ∈ ({1, 2} : Finset ℕ) by decide), e,
    sum_insert (by decide), sum_singleton, e1, e2, card_empty, card_singleton, pathSum_empty,
    pathSum_singleton, cycleSum_singleton, cycleSum_empty]
  ring

/-- The six permutations of the set `{0, 1, 2}`: the identity, the three transpositions and
the two cycles of length three. -/
theorem cycleSum_zero_one_two (x : ℕ → A) (B : ℕ → ℕ → A) :
    cycleSum x B ({0, 1, 2} : Finset ℕ) =
      x 1 ^ 3 * (B 0 0 * B 1 1 * B 2 2) +
        x 1 * x 2 * (B 0 0 * (B 1 2 * B 2 1) + B 1 1 * (B 0 2 * B 2 0) +
          B 2 2 * (B 0 1 * B 1 0)) +
        x 3 * (B 0 1 * B 1 2 * B 2 0 + B 0 2 * B 2 1 * B 1 0) := by
  have e : (({0, 1, 2} : Finset ℕ).erase 0).powerset = {∅, {1}, {2}, {1, 2}} := by decide
  have e0 : ({0, 1, 2} : Finset ℕ) \ insert 0 ∅ = {1, 2} := by decide
  have e1 : ({0, 1, 2} : Finset ℕ) \ insert 0 {1} = {2} := by decide
  have e2 : ({0, 1, 2} : Finset ℕ) \ insert 0 {2} = {1} := by decide
  have e3 : ({0, 1, 2} : Finset ℕ) \ insert 0 {1, 2} = ∅ := by decide
  have e4 : ({1, 2} : Finset ℕ).erase 1 = {2} := by decide
  have e5 : ({1, 2} : Finset ℕ).erase 2 = {1} := by decide
  have hc : ({1, 2} : Finset ℕ).card = 2 := by decide
  rw [cycleSum_eq_sum x B (show (0 : ℕ) ∈ ({0, 1, 2} : Finset ℕ) by decide), e,
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton,
    e0, e1, e2, e3, card_empty, card_singleton, card_singleton, hc, pathSum_empty,
    pathSum_singleton,
    pathSum_singleton, pathSum_of_nonempty B (by decide : ({1, 2} : Finset ℕ).Nonempty),
    sum_insert (by decide), sum_singleton, e4, e5, pathSum_singleton, pathSum_singleton,
    cycleSum_one_two, cycleSum_singleton, cycleSum_singleton, cycleSum_empty]
  ring

end CycleSum

/-- The weight of a word with the single arrow `0`. -/
theorem wordWeight_of_tails_one {w : List (ℕ ⊕ ℕ)} (ht : (tails w).toFinset = {0}) :
    wordWeight w = MvPolynomial.X 0 := by
  rw [wordWeight, ht, cycleSum_singleton, spanEntry_self]
  simp

/-- The weight of a word with the two arrows `0` and `1`: the identity contributes `X 0 ^ 2`
and the transposition `X 1` times the product of the two entries of the matrix of the word
off the diagonal. -/
theorem wordWeight_of_tails_two {w : List (ℕ ⊕ ℕ)} (ht : (tails w).toFinset = {0, 1}) (t : ℤ)
    (h2 : spanEntry w 0 1 * spanEntry w 1 0 = t) :
    wordWeight w = MvPolynomial.X 0 ^ 2 + (t : MvPolynomial ℕ ℚ) * MvPolynomial.X 1 := by
  rw [wordWeight, ht, cycleSum_zero_one, spanEntry_self, spanEntry_self, ← h2]
  push_cast
  ring

/-- The weight of a word with the three arrows `0`, `1` and `2`: the identity contributes
`X 0 ^ 3`, the transpositions `X 0 * X 1` times the sum `t` of the products of two opposite
entries of the matrix of the word, and the cycles of length three `X 2` times the sum `c` of
the two products of three entries along a cycle. -/
theorem wordWeight_of_tails_three {w : List (ℕ ⊕ ℕ)} (ht : (tails w).toFinset = {0, 1, 2})
    (t c : ℤ)
    (h2 : spanEntry w 1 2 * spanEntry w 2 1 + spanEntry w 0 2 * spanEntry w 2 0 +
      spanEntry w 0 1 * spanEntry w 1 0 = t)
    (h3 : spanEntry w 0 1 * spanEntry w 1 2 * spanEntry w 2 0 +
      spanEntry w 0 2 * spanEntry w 2 1 * spanEntry w 1 0 = c) :
    wordWeight w = MvPolynomial.X 0 ^ 3 +
      (t : MvPolynomial ℕ ℚ) * (MvPolynomial.X 0 * MvPolynomial.X 1) +
        (c : MvPolynomial ℕ ℚ) * MvPolynomial.X 2 := by
  rw [wordWeight, ht, cycleSum_zero_one_two, spanEntry_self, spanEntry_self, spanEntry_self,
    ← h2, ← h3]
  push_cast
  ring

namespace ArrowSpace

/-- The weight of the diagram with one arrow is the variable `X 0`. -/
theorem weightSystem_of_arrowRight :
    weightSystem (of ⟨[Sum.inl 0, Sum.inr 0], by decide⟩) = MvPolynomial.X 0 :=
  (weightSystem_of _).trans (wordWeight_of_tails_one (by decide))

/-- The weight of the diagram of two crossed arrows with their heads between their tails. -/
theorem weightSystem_of_crossed :
    weightSystem (of crossed) = MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 := by
  rw [weightSystem_of, wordWeight_of_tails_two (w := crossed.word) (by decide) (-1) (by decide)]
  push_cast
  ring

/-- The weight of the alternating sum of the eight diagrams of the wheel with three spokes is
the variable `X 2`. -/
theorem weightSystem_wheelThree :
    weightSystem
      (of ⟨[Sum.inr 2, Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1, Sum.inl 2], by decide⟩ -
        of ⟨[Sum.inl 0, Sum.inr 2, Sum.inr 0, Sum.inl 1, Sum.inr 1, Sum.inl 2], by decide⟩ -
        of ⟨[Sum.inr 2, Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1, Sum.inl 2], by decide⟩ -
        of ⟨[Sum.inr 2, Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inl 2, Sum.inr 1], by decide⟩ +
        of ⟨[Sum.inl 0, Sum.inr 2, Sum.inl 1, Sum.inr 0, Sum.inr 1, Sum.inl 2], by decide⟩ +
        of ⟨[Sum.inl 0, Sum.inr 2, Sum.inr 0, Sum.inl 1, Sum.inl 2, Sum.inr 1], by decide⟩ +
        of ⟨[Sum.inr 2, Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inl 2, Sum.inr 1], by decide⟩ -
        of ⟨[Sum.inl 0, Sum.inr 2, Sum.inl 1, Sum.inr 0, Sum.inl 2, Sum.inr 1], by decide⟩) =
      MvPolynomial.X 2 := by
  have h0 : weightSystem
      (of ⟨[Sum.inr 2, Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1, Sum.inl 2], by decide⟩) =
        _ :=
    (weightSystem_of _).trans (wordWeight_of_tails_three (by decide) 0 0 (by decide) (by decide))
  have h1 : weightSystem
      (of ⟨[Sum.inl 0, Sum.inr 2, Sum.inr 0, Sum.inl 1, Sum.inr 1, Sum.inl 2], by decide⟩) =
        _ :=
    (weightSystem_of _).trans
      (wordWeight_of_tails_three (by decide) (-1) 0 (by decide) (by decide))
  have h2 : weightSystem
      (of ⟨[Sum.inr 2, Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1, Sum.inl 2], by decide⟩) =
        _ :=
    (weightSystem_of _).trans (wordWeight_of_tails_three (by decide) 0 0 (by decide) (by decide))
  have h3 : weightSystem
      (of ⟨[Sum.inr 2, Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inl 2, Sum.inr 1], by decide⟩) =
        _ :=
    (weightSystem_of _).trans (wordWeight_of_tails_three (by decide) 0 0 (by decide) (by decide))
  have h4 : weightSystem
      (of ⟨[Sum.inl 0, Sum.inr 2, Sum.inl 1, Sum.inr 0, Sum.inr 1, Sum.inl 2], by decide⟩) =
        _ :=
    (weightSystem_of _).trans
      (wordWeight_of_tails_three (by decide) (-1) 1 (by decide) (by decide))
  have h5 : weightSystem
      (of ⟨[Sum.inl 0, Sum.inr 2, Sum.inr 0, Sum.inl 1, Sum.inl 2, Sum.inr 1], by decide⟩) =
        _ :=
    (weightSystem_of _).trans
      (wordWeight_of_tails_three (by decide) (-1) 0 (by decide) (by decide))
  have h6 : weightSystem
      (of ⟨[Sum.inr 2, Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inl 2, Sum.inr 1], by decide⟩) =
        _ :=
    (weightSystem_of _).trans (wordWeight_of_tails_three (by decide) 0 0 (by decide) (by decide))
  have h7 : weightSystem
      (of ⟨[Sum.inl 0, Sum.inr 2, Sum.inl 1, Sum.inr 0, Sum.inl 2, Sum.inr 1], by decide⟩) =
        _ :=
    (weightSystem_of _).trans
      (wordWeight_of_tails_three (by decide) (-1) 0 (by decide) (by decide))
  simp only [map_sub, map_add, h0, h1, h2, h3, h4, h5, h6, h7]
  push_cast
  ring

end ArrowSpace

end WKnot
