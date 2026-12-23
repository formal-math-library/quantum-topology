/-
A bracketing put in the place of a leaf of another bracketing.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.Insertion.Levels

/-!
# Grafting bracketings

A monomial `u` put in the place of the leaf `i` of a monomial `t` gives again a monomial, the one
that carries the word `NonAssocWord.substAt u t i`.  It is needed as the tree of a level whose node
lies inside a bundle of bracketed strands.

* `SkeinStructure.LoopExpansion.graftLeaf`: the monomial.
* `SkeinStructure.LoopExpansion.substAt_graftLeaf`: a word put at one of the new leaves.
-/

namespace SkeinStructure.LoopExpansion

/-- The monomial `t` with the monomial `u` in the place of its leaf `i`. -/
def graftLeaf {α : Type*} (u : FreeMagma α) : FreeMagma α → ℕ → FreeMagma α
  | .of a, i => if i = 0 then u else .of a
  | .mul x y, i =>
    if i < x.length then graftLeaf u x i * y else x * graftLeaf u y (i - x.length)

variable {α : Type*}

/-- Grafting at a product grafts at one of its factors. -/
theorem graftLeaf_mul (u x y : FreeMagma α) (i : ℕ) :
    graftLeaf u (x * y) i =
      if i < x.length then graftLeaf u x i * y else x * graftLeaf u y (i - x.length) := rfl

/-- Substitution at a product substitutes at one of its factors. -/
theorem substAt_mul (v : NonAssocWord α) (x y : FreeMagma α) (i : ℕ) :
    NonAssocWord.substAt v (x * y) i =
      if i < x.length then NonAssocWord.substAt v x i * (y : NonAssocWord α)
      else (x : NonAssocWord α) * NonAssocWord.substAt v y (i - x.length) := rfl

/-- The number of leaves after grafting. -/
theorem length_graftLeaf (u t : FreeMagma α) {i : ℕ} (hi : i < t.length) :
    (graftLeaf u t i).length + 1 = t.length + u.length := by
  induction t generalizing i with
  | ih1 a =>
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    exact Nat.add_comm _ _
  | ih2 x y hx hy =>
    have hl : (x * y).length = x.length + y.length := rfl
    rw [graftLeaf_mul, hl]
    split_ifs with h
    · have := hx h
      show (graftLeaf u x i).length + y.length + 1 = _
      omega
    · have := hy (i := i - x.length) (by omega)
      show x.length + (graftLeaf u y (i - x.length)).length + 1 = _
      omega

/-- A leaf of the grafted monomial is a leaf of the result. -/
theorem add_lt_length_graftLeaf (u t : FreeMagma α) {i j : ℕ} (hi : i < t.length)
    (hj : j < u.length) : i + j < (graftLeaf u t i).length := by
  have := length_graftLeaf u t hi
  omega

/-- A word put at a leaf of the grafted monomial is the monomial with the word, put at the old
leaf. -/
theorem substAt_graftLeaf (v : NonAssocWord α) (u t : FreeMagma α) {i j : ℕ}
    (hi : i < t.length) (hj : j < u.length) :
    NonAssocWord.substAt v (graftLeaf u t i) (i + j) =
      NonAssocWord.substAt (NonAssocWord.substAt v u j) t i := by
  induction t generalizing i with
  | ih1 a =>
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    rw [Nat.zero_add]
    rfl
  | ih2 x y hx hy =>
    have hl : (x * y).length = x.length + y.length := rfl
    rw [graftLeaf_mul, substAt_mul (NonAssocWord.substAt v u j)]
    by_cases h : i < x.length
    · have := add_lt_length_graftLeaf u x h hj
      rw [if_pos h, if_pos h, substAt_mul, if_pos this, hx h]
    · rw [if_neg h, if_neg h, substAt_mul, if_neg (by omega),
        show i + j - x.length = i - x.length + j by omega, hy (i := i - x.length) (by omega)]

end SkeinStructure.LoopExpansion
