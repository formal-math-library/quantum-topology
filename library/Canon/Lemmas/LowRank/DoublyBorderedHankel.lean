import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination

/-!
# Representations of the modular group by a doubly bordered group-Hankel matrix

When a Galois permutation of modular data of rank five permutes the unit and two further
labels cyclically and every Galois permutation fixes the two remaining labels, the matrix
`S / D` becomes, after changing the signs of its rows and columns, a matrix `w (a + b)` indexed
by the cyclic group with three elements, bordered by two constant columns `φ` and `ψ` and a
symmetric corner with the entries `p`, `q`, `r`.  This file shows that the relations `s² = 1`
and `s t s = t⁻¹ s t⁻¹` of the modular group force the two border entries of the diagonal
matrix `t` to be equal, and express the sum of its three other entries by the corner.

* `ModularData.IsDoublyBorderedHankel`: the entries of the two relations that are used.
* `ModularData.IsDoublyBorderedHankel.false_of_const`: the three entries of `t` at the cyclic
  group are not equal.
* `ModularData.IsDoublyBorderedHankel.twist_eq`: the two border entries of `t` are equal.
* `ModularData.IsDoublyBorderedHankel.twist_cube_eq`,
  `ModularData.IsDoublyBorderedHankel.sum_twist_eq`,
  `ModularData.IsDoublyBorderedHankel.corner_eq`: the border entry of `t`, the sum of its three
  other entries and the relation of the corner, in terms of the ratios `p / φ`, `q / φ` and
  `q / ψ`.
-/

namespace ModularData

/-- The entries of the relations `s t s = t⁻¹ s t⁻¹` and `s² = 1` that the lemmas below use,
for the symmetric matrix `s` with the entries `w (a + b)` on three labels, bordered by two
constant columns `φ` and `ψ` and the symmetric corner with the entries `p`, `q`, `r`, and the
diagonal matrix `t` with the entries `t a`, `tu` and `tv`: all of them but the entry of the
first relation at the second corner and the entries of the second relation at one of the three
labels and a border. -/
structure IsDoublyBorderedHankel (w t : Fin 3 → ℂ) (φ ψ p q r tu tv : ℂ) : Prop where
  /-- The relation `s t s = t⁻¹ s t⁻¹` at two of the three labels. -/
  rel : ∀ a b,
    (∑ c, w (a + c) * t c * w (c + b) + φ ^ 2 * tu + ψ ^ 2 * tv) * (t a * t b) = w (a + b)
  /-- The relation `s t s = t⁻¹ s t⁻¹` at one of the three labels and the first border. -/
  rel_left : ∀ a, (φ * ∑ c, w (a + c) * t c + φ * tu * p + ψ * tv * q) * (t a * tu) = φ
  /-- The relation `s t s = t⁻¹ s t⁻¹` at one of the three labels and the second border. -/
  rel_right : ∀ a, (ψ * ∑ c, w (a + c) * t c + φ * tu * q + ψ * tv * r) * (t a * tv) = ψ
  /-- The relation `s t s = t⁻¹ s t⁻¹` at the first corner. -/
  rel_corner_left : (φ ^ 2 * ∑ c, t c + p ^ 2 * tu + q ^ 2 * tv) * tu ^ 2 = p
  /-- The relation `s t s = t⁻¹ s t⁻¹` at the mixed corner. -/
  rel_corner : (φ * ψ * ∑ c, t c + p * q * tu + q * r * tv) * (tu * tv) = q
  /-- The relation `s² = 1` at two of the three labels. -/
  orth : ∀ a b, ∑ c, w (a + c) * w (c + b) + φ ^ 2 + ψ ^ 2 = if a = b then 1 else 0
  /-- The relation `s² = 1` at the first corner. -/
  orth_corner_left : 3 * φ ^ 2 + p ^ 2 + q ^ 2 = 1
  /-- The relation `s² = 1` at the mixed corner. -/
  orth_corner : 3 * φ * ψ + p * q + q * r = 0
  /-- The relation `s² = 1` at the second corner. -/
  orth_corner_right : 3 * ψ ^ 2 + q ^ 2 + r ^ 2 = 1

namespace IsDoublyBorderedHankel

variable {w t : Fin 3 → ℂ} {φ ψ p q r tu tv : ℂ}

/-- The three entries of `t` are not equal. -/
theorem false_of_const (H : IsDoublyBorderedHankel w t φ ψ p q r tu tv) (hφ : φ ≠ 0)
    (h1 : t 1 = t 0) (h2 : t 2 = t 0) : False := by
  have r00 := H.rel 0 0
  have r12 := H.rel 1 2
  have b0 := H.rel_left 0
  have o00 := H.orth 0 0
  have o12 := H.orth 1 2
  simp [Fin.sum_univ_three, h1, h2] at r00 r12 b0 o00 o12
  have ht : t 0 ≠ 0 := by
    rintro h
    simp [h] at b0
    exact hφ b0.symm
  grind

/-- The two border entries of `t` are equal. -/
theorem twist_eq (H : IsDoublyBorderedHankel w t φ ψ p q r tu tv) (hφ : φ ≠ 0) (hψ : ψ ≠ 0) :
    tu = tv := by
  by_contra hne
  have l0 := H.rel_left 0
  have r0 := H.rel_right 0
  have key : ∀ a, (ψ * (φ * tu * p + ψ * tv * q) - φ * (φ * tu * q + ψ * tv * r)) * (t a * tu * tv)
      = φ * ψ * (tv - tu) := fun a => by
    linear_combination ψ * tv * H.rel_left a - φ * tu * H.rel_right a
  have hK : ψ * (φ * tu * p + ψ * tv * q) - φ * (φ * tu * q + ψ * tv * r) ≠ 0 := by
    intro h0
    have := key 0
    rw [h0, zero_mul] at this
    rcases mul_eq_zero.mp this.symm with e | e
    · exact (mul_ne_zero hφ hψ) e
    · exact hne (sub_eq_zero.mp e).symm
  have htu : tu ≠ 0 := by
    rintro h
    simp [h] at l0
    exact hφ l0.symm
  have htv : tv ≠ 0 := by
    rintro h
    simp [h] at r0
    exact hψ r0.symm
  have e1 : t 1 = t 0 := by
    have := (key 1).trans (key 0).symm
    have h2 := mul_left_cancel₀ hK this
    exact mul_right_cancel₀ htu (mul_right_cancel₀ htv h2)
  have e2 : t 2 = t 0 := by
    have := (key 2).trans (key 0).symm
    have h2 := mul_left_cancel₀ hK this
    exact mul_right_cancel₀ htu (mul_right_cancel₀ htv h2)
  exact H.false_of_const hφ e1 e2

/-- The cube of the border entry of `t`, in terms of the corner. -/
theorem twist_cube_eq (H : IsDoublyBorderedHankel w t φ ψ p q r tu tv) (hφ : φ ≠ 0)
    (hψ : ψ ≠ 0) {x z : ℂ} (hp : p = x * φ) (hq : q = z * ψ) : tu ^ 3 = (x - z) * φ := by
  have e := H.twist_eq hφ hψ
  subst e
  have c1 := H.rel_corner_left
  have c2 := H.rel_corner
  have o1 := H.orth_corner_left
  have o2 := H.orth_corner
  simp only [Fin.sum_univ_three] at c1 c2
  subst hp
  grind

/-- The sum of the three entries of `t`, in terms of the corner. -/
theorem sum_twist_eq (H : IsDoublyBorderedHankel w t φ ψ p q r tu tv) (hφ : φ ≠ 0)
    (hψ : ψ ≠ 0) {x z : ℂ} (hp : p = x * φ) (hq : q = z * ψ) (h6 : tu ^ 6 = 1) :
    t 0 + t 1 + t 2 = (3 + z * (x - z)) * tu := by
  have e := H.twist_eq hφ hψ
  have h3 := H.twist_cube_eq hφ hψ hp hq
  subst e
  have c2 := H.rel_corner
  have o2 := H.orth_corner
  simp only [Fin.sum_univ_three] at c2
  grind

/-- The relation between the entries of the corner. -/
theorem corner_eq (H : IsDoublyBorderedHankel w t φ ψ p q r tu tv) (hφ : φ ≠ 0) (hψ : ψ ≠ 0)
    {x y z : ℂ} (hp : p = x * φ) (hq : q = y * φ) (hq' : q = z * ψ) :
    2 * x * z = z ^ 2 - y ^ 2 - 3 := by
  have o1 := H.orth_corner_left
  have o2 := H.orth_corner
  have o3 := H.orth_corner_right
  grind

end IsDoublyBorderedHankel

end ModularData
