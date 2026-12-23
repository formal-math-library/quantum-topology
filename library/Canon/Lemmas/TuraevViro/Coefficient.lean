/-
Relations between the Kauffman–Lins coefficients and the face and 6j-symbols.
-/
import Canon.TuraevViro.Admissible
import Canon.TuraevViro.Coefficient
import Canon.Lemmas.TuraevViro.QNumber
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Relations between the coefficients of the two state sums

The trihedral coefficient and the face symbol of an admissible triple, and the tetrahedral
coefficient and the `6j`-symbol of an admissible 6-tuple, differ by products of quantum factorials.
These products are written here as functions of the multiset of the three colours of a triangle,
which makes their symmetry evident.
-/

namespace TuraevViro

open QuantumGroup

variable {K : Type*} [Field K]

/-- The product of the quantum factorials `[s - p]!` over the colours `p` of a multiset of colours
with half sum `s`. -/
def triX (A : Kˣ) (m : Multiset ℕ) : K :=
  (m.map fun p => qFactorial (A ^ 2) (m.sum / 2 - p)).prod

/-- The product of the quantum factorials `[p]!` over the colours `p` of a multiset of colours. -/
def triD (A : Kˣ) (m : Multiset ℕ) : K :=
  (m.map fun p => qFactorial (A ^ 2) p).prod

/-- The trihedral coefficient in terms of `triX` and `triD`. -/
theorem theta_eq (A : Kˣ) (i j k : ℕ) :
    theta A i j k = (-1) ^ ((i + j + k) / 2) * triX A {i, j, k} *
      qFactorial (A ^ 2) ((i + j + k) / 2 + 1) / triD A {i, j, k} := by
  have h1 : (i + j - k) / 2 = (i + (j + k)) / 2 - k := by omega
  have h2 : (j + k - i) / 2 = (i + (j + k)) / 2 - i := by omega
  have h3 : (k + i - j) / 2 = (i + (j + k)) / 2 - j := by omega
  simp only [theta, triX, triD, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
    Multiset.map_singleton, Multiset.prod_singleton, Multiset.sum_cons, Multiset.sum_singleton,
    h1, h2, h3]
  ring

/-- The face symbol in terms of `triX`. -/
theorem faceSymbol_eq (A : Kˣ) (i j k : ℕ) :
    faceSymbol A i j k = (-1) ^ ((i + j + k) / 2) * triX A {i, j, k} /
      qFactorial (A ^ 2) ((i + j + k) / 2 + 1) := by
  have h1 : (i + j - k) / 2 = (i + (j + k)) / 2 - k := by omega
  have h2 : (j + k - i) / 2 = (i + (j + k)) / 2 - i := by omega
  have h3 : (k + i - j) / 2 = (i + (j + k)) / 2 - j := by omega
  simp only [faceSymbol, triX, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
    Multiset.map_singleton, Multiset.prod_singleton, Multiset.sum_cons, Multiset.sum_singleton,
    h1, h2, h3]
  ring

/-- The face symbol depends only on the multiset of its three colours. -/
theorem faceSymbol_congr (A : Kˣ) {i j k i' j' k' : ℕ}
    (h : ({i, j, k} : Multiset ℕ) = {i', j', k'}) : faceSymbol A i j k = faceSymbol A i' j' k' := by
  have hs : i + j + k = i' + j' + k' := by
    have := congrArg Multiset.sum h
    simpa [Multiset.insert_eq_cons, add_assoc] using this
  rw [faceSymbol_eq, faceSymbol_eq, h, hs]

/-- For an admissible triple at a level `r` at which `[1], …, [r - 1]` do not vanish, the product
`triX` of the triple does not vanish. -/
theorem triX_ne_zero {A : Kˣ} {r : ℕ} (hA : QIntNeZero (A ^ 2) r) {i j k : ℕ}
    (h : Admissible r i j k) : triX A {i, j, k} ≠ 0 := by
  obtain ⟨hi, hj, hk, -, -, -, -, hs⟩ := h
  simp only [triX, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
    Multiset.map_singleton, Multiset.prod_singleton, Multiset.sum_cons, Multiset.sum_singleton]
  refine mul_ne_zero (hA.qFactorial_ne_zero (by omega))
    (mul_ne_zero (hA.qFactorial_ne_zero (by omega)) (hA.qFactorial_ne_zero (by omega)))

/-- For an admissible triple at a level `r` at which `[1], …, [r - 1]` do not vanish, the product
`triD` of the triple does not vanish. -/
theorem triD_ne_zero {A : Kˣ} {r : ℕ} (hA : QIntNeZero (A ^ 2) r) {i j k : ℕ}
    (h : Admissible r i j k) : triD A {i, j, k} ≠ 0 := by
  obtain ⟨hi, hj, hk, -, -, -, -, hs⟩ := h
  simp only [triD, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
    Multiset.map_singleton, Multiset.prod_singleton]
  refine mul_ne_zero (hA.qFactorial_ne_zero (by omega))
    (mul_ne_zero (hA.qFactorial_ne_zero (by omega)) (hA.qFactorial_ne_zero (by omega)))

/-- The inverse of the trihedral coefficient of an admissible triple is its face symbol times
`triD / triX ^ 2`. -/
theorem inv_theta_eq {A : Kˣ} {r : ℕ} (hA : QIntNeZero (A ^ 2) r) {i j k : ℕ}
    (h : Admissible r i j k) :
    (theta A i j k)⁻¹ = faceSymbol A i j k * triD A {i, j, k} / triX A {i, j, k} ^ 2 := by
  have hX := triX_ne_zero hA h
  have hD := triD_ne_zero hA h
  have hF : qFactorial (A ^ 2) ((i + j + k) / 2 + 1) ≠ (0 : K) :=
    hA.qFactorial_ne_zero (by obtain ⟨-, -, -, -, -, -, -, hs⟩ := h; omega)
  have hε : ((-1 : K) ^ ((i + j + k) / 2)) * (-1) ^ ((i + j + k) / 2) = 1 := by
    rw [← mul_pow]; simp
  have hε0 : ((-1 : K) ^ ((i + j + k) / 2)) ≠ 0 := pow_ne_zero _ (by simp)
  rw [theta_eq, faceSymbol_eq]
  field_simp
  linear_combination (-1 : K) * hε

/-- The tetrahedral coefficient of an admissible 6-tuple is its `6j`-symbol times the products
`triX` of its four faces, divided by the quantum factorials of its six colours. -/
theorem tet_eq (A : Kˣ) {i j k l m n : ℕ}
    (h₁ : Even (i + j + k) ∧ k ≤ i + j ∧ i ≤ j + k ∧ j ≤ k + i)
    (h₂ : Even (i + m + n) ∧ n ≤ i + m ∧ i ≤ m + n ∧ m ≤ n + i)
    (h₃ : Even (j + l + n) ∧ n ≤ j + l ∧ j ≤ l + n ∧ l ≤ n + j)
    (h₄ : Even (k + l + m) ∧ m ≤ k + l ∧ k ≤ l + m ∧ l ≤ m + k) :
    tet A i j k l m n =
      triX A {i, j, k} * triX A {i, m, n} * triX A {j, l, n} * triX A {k, l, m} /
          (qFactorial (A ^ 2) i * qFactorial (A ^ 2) j * qFactorial (A ^ 2) k *
            qFactorial (A ^ 2) l * qFactorial (A ^ 2) m * qFactorial (A ^ 2) n) *
        sixJ A i j k l m n := by
  obtain ⟨e₁, a₁, b₁, c₁⟩ := h₁
  obtain ⟨e₂, a₂, b₂, c₂⟩ := h₂
  obtain ⟨e₃, a₃, b₃, c₃⟩ := h₃
  obtain ⟨e₄, a₄, b₄, c₄⟩ := h₄
  rw [Nat.even_iff] at e₁ e₂ e₃ e₄
  have q11 : (i + j + l + m) / 2 - (i + j + k) / 2 = (k + (l + m)) / 2 - k := by omega
  have q12 : (i + j + l + m) / 2 - (i + m + n) / 2 = (j + (l + n)) / 2 - n := by omega
  have q13 : (i + j + l + m) / 2 - (j + l + n) / 2 = (i + (m + n)) / 2 - n := by omega
  have q14 : (i + j + l + m) / 2 - (k + l + m) / 2 = (i + (j + k)) / 2 - k := by omega
  have q21 : (i + k + l + n) / 2 - (i + j + k) / 2 = (j + (l + n)) / 2 - j := by omega
  have q22 : (i + k + l + n) / 2 - (i + m + n) / 2 = (k + (l + m)) / 2 - m := by omega
  have q23 : (i + k + l + n) / 2 - (j + l + n) / 2 = (i + (j + k)) / 2 - j := by omega
  have q24 : (i + k + l + n) / 2 - (k + l + m) / 2 = (i + (m + n)) / 2 - m := by omega
  have q31 : (j + k + m + n) / 2 - (i + j + k) / 2 = (i + (m + n)) / 2 - i := by omega
  have q32 : (j + k + m + n) / 2 - (i + m + n) / 2 = (i + (j + k)) / 2 - i := by omega
  have q33 : (j + k + m + n) / 2 - (j + l + n) / 2 = (k + (l + m)) / 2 - l := by omega
  have q34 : (j + k + m + n) / 2 - (k + l + m) / 2 = (j + (l + n)) / 2 - l := by omega
  simp only [tet, sixJ, triX, Fin.prod_univ_four, Fin.prod_univ_three, Multiset.insert_eq_cons,
    Multiset.map_cons, Multiset.prod_cons, Multiset.map_singleton, Multiset.prod_singleton,
    Multiset.sum_cons, Multiset.sum_singleton, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, q11, q12,
    q13, q14, q21, q22, q23, q24, q31, q32, q33, q34]
  ring

end TuraevViro
