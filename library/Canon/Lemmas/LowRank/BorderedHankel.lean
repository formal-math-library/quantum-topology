import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination

/-!
# Representations of the modular group by a bordered group-Hankel matrix

When the Galois orbit of the unit label of modular data of rank five has four labels, the matrix
`S / D` becomes, after changing the signs of its rows and columns, a matrix `w (a + b)` indexed
by a group with four elements, bordered by a constant column `φ` and a corner `ψ`.  This file
treats the two groups with four elements and shows that the relations `s² = 1` and
`s t s = t⁻¹ s t⁻¹` of the modular group leave very few diagonal matrices `t`.

* `ModularData.IsBorderedHankel`: the two relations, entry by entry, for the group law `op` on
  `Fin 4`.
* `ModularData.kleinAdd`: the group law of the Klein four-group on `Fin 4`.
* For the cyclic group: `IsBorderedHankel.false_of_const` (the four entries of `t` are equal),
  `IsBorderedHankel.pow_six_of_alternating` (they alternate in sign),
  `IsBorderedHankel.false_of_pair` (they have period two, for a real matrix and `t` of norm
  one) and `IsBorderedHankel.false_of_neg` (the translation by two changes their sign).
* For the Klein four-group: `IsBorderedHankel.klein_of_const`,
  `IsBorderedHankel.klein_false_of_neg_pair`, `IsBorderedHankel.klein_of_pair` and
  `IsBorderedHankel.klein_false_of_neg`.
-/

namespace ModularData

open scoped ComplexConjugate

/-- The relations `s t s = t⁻¹ s t⁻¹` and `s² = 1` for the symmetric matrix `s` with the
entries `w (op a b)` on four labels, bordered by a constant column `φ` and the corner `ψ`, and
the diagonal matrix `t` with the entries `t a` and `te`; the border relations are divided by
`φ`. -/
structure IsBorderedHankel (op : Fin 4 → Fin 4 → Fin 4) (w t : Fin 4 → ℂ) (φ ψ te : ℂ) :
    Prop where
  /-- The relation `s t s = t⁻¹ s t⁻¹` at two of the four labels. -/
  rel : ∀ a b, (∑ c, w (op a c) * t c * w (op c b) + φ ^ 2 * te) * (t a * t b) = w (op a b)
  /-- The relation `s t s = t⁻¹ s t⁻¹` at one of the four labels and the border. -/
  rel_border : ∀ a, (∑ c, w (op a c) * t c + ψ * te) * (t a * te) = 1
  /-- The relation `s t s = t⁻¹ s t⁻¹` at the corner. -/
  rel_corner : (φ ^ 2 * ∑ c, t c + ψ ^ 2 * te) * te ^ 2 = ψ
  /-- The relation `s² = 1` at two of the four labels. -/
  orth : ∀ a b, ∑ c, w (op a c) * w (op c b) + φ ^ 2 = if a = b then 1 else 0
  /-- The relation `s² = 1` at one of the four labels and the border. -/
  orth_border : ∀ a, ∑ c, w (op a c) + ψ = 0
  /-- The relation `s² = 1` at the corner. -/
  orth_corner : 4 * φ ^ 2 + ψ ^ 2 = 1

/-- The group law of the Klein four-group on `Fin 4`: the sum of two distinct nonzero elements
is the third one. -/
def kleinAdd : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]

variable {w t : Fin 4 → ℂ} {φ ψ te : ℂ}

section Cyclic

/-- For the cyclic group, the four entries of `t` are not all equal. -/
theorem IsBorderedHankel.false_of_const (H : IsBorderedHankel (· + ·) w t φ ψ te)
    (h1 : t 1 = t 0) (h2 : t 2 = t 0) (h3 : t 3 = t 0) : False := by
  have r00 := H.rel 0 0
  have r02 := H.rel 0 2
  have r11 := H.rel 1 1
  have r13 := H.rel 1 3
  have b0 := H.rel_border 0
  have o00 := H.orth 0 0
  have o02 := H.orth 0 2
  simp [Fin.sum_univ_four, h1, h2, h3] at r00 r02 r11 r13 b0 o00 o02
  have ht : t 0 ≠ 0 := by
    rintro h
    simp [h] at b0
  grind

/-- For the cyclic group, if the entries of `t` alternate in sign then they are sixth roots of
unity. -/
theorem IsBorderedHankel.pow_six_of_alternating (H : IsBorderedHankel (· + ·) w t φ ψ te)
    (h1 : t 1 = -t 0) (h2 : t 2 = t 0) (h3 : t 3 = -t 0) : t 0 ^ 6 = 1 := by
  have r00 := H.rel 0 0
  have r01 := H.rel 0 1
  have r02 := H.rel 0 2
  have r03 := H.rel 0 3
  have o00 := H.orth 0 0
  have o02 := H.orth 0 2
  simp [Fin.sum_univ_four, h1, h2, h3] at r00 r01 r02 r03 o00 o02
  have e1 : ((w 0 - w 2) ^ 2 - (w 1 - w 3) ^ 2) * t 0 ^ 3 = w 0 - w 2 := by
    linear_combination r00 - r02
  have e2 : -2 * (w 0 - w 2) * (w 1 - w 3) * t 0 ^ 3 = w 1 - w 3 := by
    linear_combination r01 - r03
  have e3 : (w 0 - w 2) ^ 2 + (w 1 - w 3) ^ 2 = 1 := by
    linear_combination o00 - o02
  generalize w 0 - w 2 = A at e1 e2 e3
  generalize w 1 - w 3 = B at e1 e2 e3
  clear r00 r01 r02 r03 o00 o02
  by_cases hB : B = 0
  · subst hB
    grind
  · have e4 : 2 * A * t 0 ^ 3 = -1 := by
      have e5 : B * (2 * A * t 0 ^ 3 + 1) = 0 := by linear_combination -e2
      rcases mul_eq_zero.mp e5 with h | h
      · exact absurd h hB
      · linear_combination h
    grind

/-- For the cyclic group and a real matrix, the entries of `t`, of norm one, do not have period
two unless they are equal or alternate in sign. -/
theorem IsBorderedHankel.false_of_pair (H : IsBorderedHankel (· + ·) w t φ ψ te)
    (hw : ∀ a, conj (w a) = w a) (hψ : conj ψ = ψ) (ht : ∀ a, conj (t a) = (t a)⁻¹)
    (h2 : t 2 = t 0) (h3 : t 3 = t 1) (hne : t 1 ≠ t 0) (hne' : t 1 ≠ -t 0) : False := by
  have r00 := H.rel 0 0
  have r02 := H.rel 0 2
  have r11 := H.rel 1 1
  have r13 := H.rel 1 3
  have b0 := H.rel_border 0
  have b1 := H.rel_border 1
  have o00 := H.orth 0 0
  have o01 := H.orth 0 1
  have o02 := H.orth 0 2
  have o03 := H.orth 0 3
  have ob := H.orth_border 0
  simp [Fin.sum_univ_four, h2, h3] at r00 r02 r11 r13 b0 b1 o00 o01 o02 o03 ob
  have ht0 : t 0 ≠ 0 := by
    rintro h
    simp [h] at b0
  have ht1 : t 1 ≠ 0 := by
    rintro h
    simp [h] at b1
  have hsum : t 0 + t 1 ≠ 0 := fun h => hne' (by linear_combination h)
  have hdiff : t 0 - t 1 ≠ 0 := fun h => hne (by linear_combination -h)
  have eA : (t 0 * t 1) ^ 2 + (w 0 - w 2) * (t 0 - t 1) = 0 := by
    have e : (t 0 + t 1) * ((t 0 * t 1) ^ 2 + (w 0 - w 2) * (t 0 - t 1)) = 0 := by
      linear_combination t 1 ^ 2 * (r00 - r02) + t 0 ^ 2 * (r11 - r13)
        - (t 0 ^ 2 * t 1 ^ 3 + t 0 ^ 3 * t 1 ^ 2) * (o00 - o02)
    exact (mul_eq_zero.mp e).resolve_left hsum
  have eW : (w 0 - w 1 + w 2 - w 3) ^ 2 = 1 := by
    linear_combination o00 - o01 + o02 - o03
  have eP : (w 0 - w 1 + w 2 - w 3) * (t 0 * t 1) * te = -1 := by
    have e : (t 0 - t 1) * ((w 0 - w 1 + w 2 - w 3) * (t 0 * t 1) * te + 1) = 0 := by
      linear_combination t 1 * b0 - t 0 * b1
    linear_combination (mul_eq_zero.mp e).resolve_left hdiff
  have eG : (t 0 + t 1) * (t 0 * t 1) * (1 - (w 0 - w 1 + w 2 - w 3) * ψ) = 2 * ψ := by
    have e1 : (t 0 * t 1) * te * (-ψ * (t 0 + t 1) + 2 * ψ * te) = t 0 + t 1 := by
      linear_combination t 1 * b0 + t 0 * b1 - (t 0 * t 1) * te * (t 0 + t 1) * ob
    linear_combination (-(w 0 - w 1 + w 2 - w 3) ^ 2 * (t 0 * t 1)) * e1
      + ((w 0 - w 1 + w 2 - w 3) * (t 0 * t 1) * (-ψ * (t 0 + t 1) + 2 * ψ * te) - 2 * ψ) * eP
      - (t 0 + t 1) * (t 0 * t 1) * eW
  have eA' := congrArg conj eA
  have eG' := congrArg conj eG
  simp only [map_add, map_mul, map_sub, map_pow, map_zero, map_one, map_ofNat, hw, hψ, ht]
    at eA' eG'
  have hu0 : t 0 * (t 0)⁻¹ = 1 := mul_inv_cancel₀ ht0
  have hu1 : t 1 * (t 1)⁻¹ = 1 := mul_inv_cancel₀ ht1
  generalize (t 0)⁻¹ = u0 at *
  generalize (t 1)⁻¹ = u1 at *
  clear r00 r02 r11 r13 b0 b1 o00 o01 o02 o03 ob eP
  grind

/-- For the cyclic group, the translation by two does not change the sign of `t`. -/
theorem IsBorderedHankel.false_of_neg (H : IsBorderedHankel (· + ·) w t φ ψ te) (hφ : φ ≠ 0)
    (h2 : t 2 = -t 0) (h3 : t 3 = -t 1) : False := by
  have r00 := H.rel 0 0
  have r01 := H.rel 0 1
  have r02 := H.rel 0 2
  have r03 := H.rel 0 3
  have r11 := H.rel 1 1
  have r12 := H.rel 1 2
  have r13 := H.rel 1 3
  have r22 := H.rel 2 2
  have r23 := H.rel 2 3
  have r33 := H.rel 3 3
  have b0 := H.rel_border 0
  have b1 := H.rel_border 1
  have b2 := H.rel_border 2
  have b3 := H.rel_border 3
  have c := H.rel_corner
  have o00 := H.orth 0 0
  have o01 := H.orth 0 1
  have o02 := H.orth 0 2
  have o03 := H.orth 0 3
  have ob := H.orth_border 0
  have oc := H.orth_corner
  simp [Fin.sum_univ_four, h2, h3] at r00 r01 r02 r03 r11 r12 r13 r22 r23 r33
  simp [Fin.sum_univ_four, h2, h3] at b0 b1 b2 b3 c o00 o01 o02 o03 ob
  grind

end Cyclic

section Klein

/-- For the Klein four-group, if the four entries of `t` are equal then `w 1 = w 3` and
`w 0 ≠ w 2`. -/
theorem IsBorderedHankel.klein_of_const (H : IsBorderedHankel kleinAdd w t φ ψ te)
    (h1 : t 1 = t 0) (h2 : t 2 = t 0) (h3 : t 3 = t 0) : w 1 = w 3 ∧ w 0 ≠ w 2 := by
  have r00 := H.rel 0 0
  have r01 := H.rel 0 1
  have r02 := H.rel 0 2
  have r03 := H.rel 0 3
  have b0 := H.rel_border 0
  have o00 := H.orth 0 0
  have o01 := H.orth 0 1
  have o02 := H.orth 0 2
  have o03 := H.orth 0 3
  simp [Fin.sum_univ_four, kleinAdd, h1, h2, h3] at r00 r01 r02 r03 b0 o00 o01 o02 o03
  have ht : t 0 ≠ 0 := by
    rintro h
    simp [h] at b0
  constructor
  · grind
  · grind

/-- For the Klein four-group, the entries of `t` are not `t 0, t 0, -t 0, -t 0`. -/
theorem IsBorderedHankel.klein_false_of_neg_pair (H : IsBorderedHankel kleinAdd w t φ ψ te)
    (h1 : t 1 = t 0) (h2 : t 2 = -t 0) (h3 : t 3 = -t 0) : False := by
  have r00 := H.rel 0 0
  have r01 := H.rel 0 1
  have r02 := H.rel 0 2
  have r03 := H.rel 0 3
  have r11 := H.rel 1 1
  have r12 := H.rel 1 2
  have r13 := H.rel 1 3
  have r22 := H.rel 2 2
  have r23 := H.rel 2 3
  have r33 := H.rel 3 3
  have b0 := H.rel_border 0
  have b1 := H.rel_border 1
  have b2 := H.rel_border 2
  have b3 := H.rel_border 3
  have c := H.rel_corner
  have o00 := H.orth 0 0
  have o01 := H.orth 0 1
  have o02 := H.orth 0 2
  have o03 := H.orth 0 3
  have ob := H.orth_border 0
  have oc := H.orth_corner
  simp [Fin.sum_univ_four, kleinAdd, h1, h2, h3] at r00 r01 r02 r03 r11 r12 r13 r22 r23 r33
  simp [Fin.sum_univ_four, kleinAdd, h1, h2, h3] at b0 b1 b2 b3 c o00 o01 o02 o03 ob
  grind

/-- For the Klein four-group, if the entries of `t` are `t 0, t 0, t 2, t 2` with
`t 2 ≠ ± t 0`, then `t 2 / t 0` is a primitive cube root of unity. -/
theorem IsBorderedHankel.klein_of_pair (H : IsBorderedHankel kleinAdd w t φ ψ te)
    (h1 : t 1 = t 0) (h3 : t 3 = t 2) (hne : t 2 ≠ t 0) (hne' : t 2 ≠ -t 0) :
    t 2 ^ 2 + t 2 * t 0 + t 0 ^ 2 = 0 := by
  have r00 := H.rel 0 0
  have r01 := H.rel 0 1
  have r02 := H.rel 0 2
  have r03 := H.rel 0 3
  have r11 := H.rel 1 1
  have r12 := H.rel 1 2
  have r13 := H.rel 1 3
  have r22 := H.rel 2 2
  have r23 := H.rel 2 3
  have r33 := H.rel 3 3
  have b0 := H.rel_border 0
  have b1 := H.rel_border 1
  have b2 := H.rel_border 2
  have b3 := H.rel_border 3
  have c := H.rel_corner
  have o00 := H.orth 0 0
  have o01 := H.orth 0 1
  have o02 := H.orth 0 2
  have o03 := H.orth 0 3
  have ob := H.orth_border 0
  have oc := H.orth_corner
  simp [Fin.sum_univ_four, kleinAdd, h1, h3] at r00 r01 r02 r03 r11 r12 r13 r22 r23 r33
  simp [Fin.sum_univ_four, kleinAdd, h1, h3] at b0 b1 b2 b3 c o00 o01 o02 o03 ob
  grind

/-- For the Klein four-group, a translation does not change the sign of `t`. -/
theorem IsBorderedHankel.klein_false_of_neg (H : IsBorderedHankel kleinAdd w t φ ψ te)
    (hφ : φ ≠ 0) (h1 : t 1 = -t 0) (h3 : t 3 = -t 2) : False := by
  have r00 := H.rel 0 0
  have r01 := H.rel 0 1
  have r02 := H.rel 0 2
  have r03 := H.rel 0 3
  have r11 := H.rel 1 1
  have r12 := H.rel 1 2
  have r13 := H.rel 1 3
  have r22 := H.rel 2 2
  have r23 := H.rel 2 3
  have r33 := H.rel 3 3
  have b0 := H.rel_border 0
  have b1 := H.rel_border 1
  have b2 := H.rel_border 2
  have b3 := H.rel_border 3
  have c := H.rel_corner
  have o00 := H.orth 0 0
  have o01 := H.orth 0 1
  have o02 := H.orth 0 2
  have o03 := H.orth 0 3
  have ob := H.orth_border 0
  have oc := H.orth_corner
  simp [Fin.sum_univ_four, kleinAdd, h1, h3] at r00 r01 r02 r03 r11 r12 r13 r22 r23 r33
  simp [Fin.sum_univ_four, kleinAdd, h1, h3] at b0 b1 b2 b3 c o00 o01 o02 o03 ob
  grind

end Klein

end ModularData
