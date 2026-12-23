import Canon.Published5.SuThreeConnection
import Mathlib.Algebra.BigOperators.Field

/-!
# The connection of the `SU(3)` subfactors is biunitary

Identities of quantum integers at `q = e^{πi/(k+3)}` give the two equations of Ocneanu for the
cells of the graph `𝒜^(k+3)` (`sum_cell`, `sum_cell_four`) and the Frobenius-Perron condition for
the weights (`sum_weight_succ`, `sum_weight_pred`). From these it follows that the connection is
biunitary (`isBiunitary_connection`).
-/

open Complex SmallIndexSubfactors
open scoped ComplexConjugate

namespace Published5.SuThree

variable {k : ℕ}

/-- The sine of the angle `π / (k + 3)` is positive. -/
theorem sin_angle_pos (k : ℕ) : 0 < Real.sin (Real.pi / (k + 3)) := by
  apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [Real.pi_pos, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-- The quantum integer `[0]` vanishes. -/
@[simp] theorem quantum_zero (k : ℕ) : quantum k 0 = 0 := by simp [quantum]

/-- The quantum integer `[1]` is `1`. -/
@[simp] theorem quantum_one (k : ℕ) : quantum k 1 = 1 := by
  simp [quantum, (sin_angle_pos k).ne']

/-- The quantum integer `[k + 3]` vanishes. -/
theorem quantum_top (k : ℕ) : quantum k (k + 3) = 0 := by
  have : ((k + 3 : ℕ) : ℝ) * (Real.pi / (k + 3)) = Real.pi := by
    push_cast
    field_simp
  rw [quantum, this, Real.sin_pi, zero_div]

/-- The quantum integers `[1], …, [k + 2]` are positive. -/
theorem quantum_pos {m : ℕ} (h0 : 0 < m) (h : m < k + 3) : 0 < quantum k m := by
  apply div_pos _ (sin_angle_pos k)
  have h0' : (0 : ℝ) < m := by exact_mod_cast h0
  have h' : (m : ℝ) < k + 3 := by exact_mod_cast h
  apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  nlinarith [Real.pi_pos]

/-- The quantum integers are quotients of differences of powers of one root of unity. -/
theorem quantum_eq (k m : ℕ) : (quantum k m : ℂ) =
    (exp (Real.pi / (k + 3) * I) ^ m - (exp (Real.pi / (k + 3) * I) ^ m)⁻¹) /
      (exp (Real.pi / (k + 3) * I) - (exp (Real.pi / (k + 3) * I))⁻¹) := by
  have key (x : ℝ) : (Real.sin x : ℂ) = (exp (x * I) - (exp (x * I))⁻¹) * (-I / 2) := by
    rw [ofReal_sin, Complex.sin, ← Complex.exp_neg]
    ring_nf
  rw [quantum, ofReal_div, key, key, mul_div_mul_right _ _ (by simp [I_ne_zero]),
    ← Complex.exp_nat_mul]
  push_cast
  ring_nf

/-- The root of unity differs from its inverse. -/
theorem root_sub_inv_ne_zero (k : ℕ) :
    exp (Real.pi / (k + 3) * I) - (exp (Real.pi / (k + 3) * I))⁻¹ ≠ 0 := by
  intro h
  have := quantum_eq k 1
  rw [pow_one, h, div_zero, quantum_one] at this
  norm_num at this

/-- The recurrence `[m + 2] + [m] = [2] [m + 1]`. -/
theorem quantum_add_two (k m : ℕ) :
    quantum k (m + 2) + quantum k m = quantum k 2 * quantum k (m + 1) := by
  have h := root_sub_inv_ne_zero k
  have h0 := Complex.exp_ne_zero (Real.pi / (k + 3) * I)
  apply ofReal_injective
  push_cast
  simp only [quantum_eq]
  set q := exp (Real.pi / (k + 3) * I)
  generalize hD : q - q⁻¹ = D at *
  have : q ^ 2 - (q ^ 2)⁻¹ = D * (q + q⁻¹) := by rw [← hD]; field_simp; ring
  rw [this]
  field_simp
  ring

/-- The identity behind the second equation for an edge in the first or third direction. -/
theorem quantum_identity_one (k a b : ℕ) :
    quantum k (a + 2) * quantum k (b + 2) * quantum k (a + b + 2) +
      quantum k (a + 1) * quantum k b * quantum k (a + b + 3) =
    quantum k (b + 1) * (quantum k (a + 1) * quantum k (a + b + 2) +
      quantum k (a + 2) * quantum k (a + b + 3)) := by
  have h := root_sub_inv_ne_zero k
  have h0 := Complex.exp_ne_zero (Real.pi / (k + 3) * I)
  apply ofReal_injective
  push_cast
  simp only [quantum_eq]
  set q := exp (Real.pi / (k + 3) * I)
  generalize hD : q - q⁻¹ = D at *
  field_simp
  ring

/-- The identity behind the second equation for an edge in the second direction. -/
theorem quantum_identity_two (k a b : ℕ) :
    quantum k (a + 2) * quantum k (b + 2) * quantum k (a + b + 2) +
      quantum k (a + 1) * quantum k (b + 1) * quantum k (a + b + 4) =
    quantum k (a + b + 3) * (quantum k (a + 2) * quantum k (b + 1) +
      quantum k (a + 1) * quantum k (b + 2)) := by
  have h := root_sub_inv_ne_zero k
  have h0 := Complex.exp_ne_zero (Real.pi / (k + 3) * I)
  apply ofReal_injective
  push_cast
  simp only [quantum_eq]
  set q := exp (Real.pi / (k + 3) * I)
  generalize hD : q - q⁻¹ = D at *
  field_simp
  ring

/-- The vertices are the pairs of sum at most `k`. -/
theorem mem_vertices {v : ℕ × ℕ} : v ∈ vertices k ↔ v.1 + v.2 ≤ k := by
  simp only [vertices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

/-- The cell of a triangle does not depend on the vertex at which it begins. -/
theorem cell_rotate (k : ℕ) (u v w : ℕ × ℕ) : cell k u v w = cell k v w u := by
  have h1 : min u.1 (min v.1 w.1) = min v.1 (min w.1 u.1) := by omega
  have h2 : min u.2 (min v.2 w.2) = min v.2 (min w.2 u.2) := by omega
  have h3 : max (u.1 + u.2) (max (v.1 + v.2) (w.1 + w.2)) =
      max (v.1 + v.2) (max (w.1 + w.2) (u.1 + u.2)) := by omega
  have h4 : ((u ∈ vertices k ∧ v ∈ vertices k ∧ w ∈ vertices k) ∧
      IsEdge u v ∧ IsEdge v w ∧ IsEdge w u) ↔
      (v ∈ vertices k ∧ w ∈ vertices k ∧ u ∈ vertices k) ∧
        IsEdge v w ∧ IsEdge w u ∧ IsEdge u v := by
    tauto
  simp only [cell, h1, h2, h3, h4]

/-- The cell of the triangle with the vertices `(a, b)`, `(a + 1, b)`, `(a, b + 1)`. -/
theorem cell_up {a b : ℕ} (h : a + b + 1 ≤ k) : cell k (a, b) (a + 1, b) (a, b + 1) =
    √(quantum k (a + 1) * quantum k (a + 2) * quantum k (b + 1) * quantum k (b + 2) *
      quantum k (a + b + 2) * quantum k (a + b + 3)) / quantum k 2 := by
  have h1 : min a (min (a + 1) a) = a := by omega
  have h2 : min b (min b (b + 1)) = b := by omega
  have h3 : max (a + b) (max (a + 1 + b) (a + (b + 1))) = a + b + 1 := by omega
  rw [cell, if_pos ⟨by simp only [mem_vertices]; omega, by simp [IsEdge]⟩]
  simp only [h1, h2, h3]

/-- The cell of the triangle with the vertices `(a + 1, b)`, `(a, b + 1)`, `(a + 1, b + 1)`. If the
last one is no vertex of the graph, then both sides vanish. -/
theorem cell_down {a b : ℕ} (h : a + b + 1 ≤ k) : cell k (a + 1, b) (a, b + 1) (a + 1, b + 1) =
    √(quantum k (a + 1) * quantum k (a + 2) * quantum k (b + 1) * quantum k (b + 2) *
      quantum k (a + b + 3) * quantum k (a + b + 4)) / quantum k 2 := by
  have h1 : min (a + 1) (min a (a + 1)) = a := by omega
  have h2 : min b (min (b + 1) (b + 1)) = b := by omega
  have h3 : max (a + 1 + b) (max (a + (b + 1)) (a + 1 + (b + 1))) = a + b + 2 := by omega
  obtain h | h := h.eq_or_lt
  · rw [cell, if_neg fun h' => by have := mem_vertices.1 h'.1.2.2; simp only at this; omega,
      show a + b + 4 = k + 3 by omega, quantum_top, mul_zero, Real.sqrt_zero, zero_div]
  rw [cell, if_pos ⟨by simp only [mem_vertices]; omega, by simp [IsEdge]⟩]
  simp only [h1, h2, h3]

/-- The quantum integers `[0], …, [k + 3]` are not negative. -/
theorem quantum_nonneg {m : ℕ} (h : m ≤ k + 3) : 0 ≤ quantum k m := by
  obtain rfl | h0 := Nat.eq_zero_or_pos m
  · simp
  obtain rfl | h1 := h.eq_or_lt
  · simp [quantum_top]
  exact (quantum_pos h0 h1).le

/-- The square of the cell of the triangle with the vertices `(a, b)`, `(a + 1, b)`,
`(a, b + 1)`. -/
theorem cell_up_sq {a b : ℕ} (h : a + b + 1 ≤ k) : cell k (a, b) (a + 1, b) (a, b + 1) ^ 2 =
    quantum k (a + 1) * quantum k (a + 2) * quantum k (b + 1) * quantum k (b + 2) *
      quantum k (a + b + 2) * quantum k (a + b + 3) / quantum k 2 ^ 2 := by
  have h1 : 0 ≤ quantum k (a + 1) := quantum_nonneg (by omega)
  have h2 : 0 ≤ quantum k (a + 2) := quantum_nonneg (by omega)
  have h3 : 0 ≤ quantum k (b + 1) := quantum_nonneg (by omega)
  have h4 : 0 ≤ quantum k (b + 2) := quantum_nonneg (by omega)
  have h5 : 0 ≤ quantum k (a + b + 2) := quantum_nonneg (by omega)
  have h6 : 0 ≤ quantum k (a + b + 3) := quantum_nonneg (by omega)
  rw [cell_up h, div_pow, Real.sq_sqrt (by positivity)]

/-- The square of the cell of the triangle with the vertices `(a + 1, b)`, `(a, b + 1)`,
`(a + 1, b + 1)`. -/
theorem cell_down_sq {a b : ℕ} (h : a + b + 1 ≤ k) :
    cell k (a + 1, b) (a, b + 1) (a + 1, b + 1) ^ 2 =
    quantum k (a + 1) * quantum k (a + 2) * quantum k (b + 1) * quantum k (b + 2) *
      quantum k (a + b + 3) * quantum k (a + b + 4) / quantum k 2 ^ 2 := by
  have h1 : 0 ≤ quantum k (a + 1) := quantum_nonneg (by omega)
  have h2 : 0 ≤ quantum k (a + 2) := quantum_nonneg (by omega)
  have h3 : 0 ≤ quantum k (b + 1) := quantum_nonneg (by omega)
  have h4 : 0 ≤ quantum k (b + 2) := quantum_nonneg (by omega)
  have h5 : 0 ≤ quantum k (a + b + 3) := quantum_nonneg (by omega)
  have h6 : 0 ≤ quantum k (a + b + 4) := quantum_nonneg (by omega)
  rw [cell_down h, div_pow, Real.sq_sqrt (by positivity)]

/-- Three vertices that form no triangle have the value zero. -/
theorem cell_eq_zero {u v w : ℕ × ℕ} (h : ¬ (IsEdge u v ∧ IsEdge v w ∧ IsEdge w u)) :
    cell k u v w = 0 := if_neg fun h' => h h'.2

/-- The sum over the vertices that close a triangle with the edge `(a, b) → (a + 1, b)`. -/
theorem sum_one {a b : ℕ} {f : ℕ × ℕ → ℝ} (hk : a + b + 1 ≤ k)
    (hf : ∀ l, ¬ (IsEdge (a + 1, b) l ∧ IsEdge l (a, b)) → f l = 0) :
    ∑ l ∈ vertices k, f l = f (a, b + 1) + if b = 0 then 0 else f (a + 1, b - 1) := by
  have key (l : ℕ × ℕ) (h : l ≠ (a, b + 1)) (h' : b = 0 ∨ l ≠ (a + 1, b - 1)) : f l = 0 := by
    obtain ⟨x, y⟩ := l
    apply hf
    simp only [IsEdge, Prod.mk.injEq, ne_eq] at *
    omega
  split_ifs with h0
  · subst h0
    rw [add_zero]
    apply Finset.sum_eq_single_of_mem
    · rw [mem_vertices]; simp only; omega
    · exact fun l _ hl => key l hl (.inl rfl)
  · apply Finset.sum_eq_add_of_mem
    · rw [mem_vertices]; simp only; omega
    · rw [mem_vertices]; simp only; omega
    · simp
    · exact fun l _ hl => key l hl.1 (.inr hl.2)

/-- The sum over the vertices that close a triangle with the edge `(a + 1, b) → (a, b + 1)`. -/
theorem sum_two {a b : ℕ} {f : ℕ × ℕ → ℝ} (hk : a + b + 1 ≤ k)
    (hf : ∀ l, ¬ (IsEdge (a, b + 1) l ∧ IsEdge l (a + 1, b)) → f l = 0) :
    ∑ l ∈ vertices k, f l = f (a, b) + if a + b + 1 = k then 0 else f (a + 1, b + 1) := by
  have key (l : ℕ × ℕ) (h : l ≠ (a, b)) (h' : l ≠ (a + 1, b + 1)) : f l = 0 := by
    obtain ⟨x, y⟩ := l
    apply hf
    simp only [IsEdge, Prod.mk.injEq, ne_eq] at *
    omega
  split_ifs with h0
  · rw [add_zero]
    apply Finset.sum_eq_single_of_mem
    · rw [mem_vertices]; simp only; omega
    · refine fun l hm hl => key l hl ?_
      rintro rfl
      rw [mem_vertices] at hm
      simp only at hm
      omega
  · apply Finset.sum_eq_add_of_mem
    · rw [mem_vertices]; simp only; omega
    · rw [mem_vertices]; simp only; omega
    · simp
    · exact fun l _ hl => key l hl.1 hl.2

/-- The sum over the vertices that close a triangle with the edge `(a, b + 1) → (a, b)`. -/
theorem sum_three {a b : ℕ} {f : ℕ × ℕ → ℝ} (hk : a + b + 1 ≤ k)
    (hf : ∀ l, ¬ (IsEdge (a, b) l ∧ IsEdge l (a, b + 1)) → f l = 0) :
    ∑ l ∈ vertices k, f l = f (a + 1, b) + if a = 0 then 0 else f (a - 1, b + 1) := by
  have key (l : ℕ × ℕ) (h : l ≠ (a + 1, b)) (h' : a = 0 ∨ l ≠ (a - 1, b + 1)) : f l = 0 := by
    obtain ⟨x, y⟩ := l
    apply hf
    simp only [IsEdge, Prod.mk.injEq, ne_eq] at *
    omega
  split_ifs with h0
  · subst h0
    rw [add_zero]
    apply Finset.sum_eq_single_of_mem
    · rw [mem_vertices]; simp only; omega
    · exact fun l _ hl => key l hl (.inl rfl)
  · apply Finset.sum_eq_add_of_mem
    · rw [mem_vertices]; simp only; omega
    · rw [mem_vertices]; simp only; omega
    · simp
    · exact fun l _ hl => key l hl.1 (.inr hl.2)

/-- The sums of the squares and of the fourth powers of the cells on the triangles on an edge. The
first is Ocneanu's first equation. -/
theorem sum_cell {v w : ℕ × ℕ} (hv : v.1 + v.2 ≤ k) (hw : w.1 + w.2 ≤ k) (h : IsEdge v w) :
    ∑ l ∈ vertices k, cell k v w l ^ 2 = quantum k 2 * weight k v * weight k w ∧
    ∑ l ∈ vertices k, (cell k v w l ^ 2) ^ 2 / weight k l =
      weight k v * weight k w * (weight k v + weight k w) := by
  obtain ⟨a, b⟩ := v
  obtain ⟨x, y⟩ := w
  have hz (l : ℕ × ℕ) (hl : ¬ (IsEdge (x, y) l ∧ IsEdge l (a, b))) : cell k (a, b) (x, y) l = 0 :=
    cell_eq_zero fun h => hl h.2
  simp only [IsEdge, Prod.mk.injEq] at h hv hw
  have h2 : quantum k 2 ≠ 0 := (quantum_pos (by norm_num) (by omega)).ne'
  obtain ⟨rfl, rfl⟩ | ⟨h1, rfl⟩ | ⟨rfl, rfl⟩ := h
  · rw [sum_one (a := a) (b := y) (by omega) (fun l hl => by rw [hz l hl]; simp),
      sum_one (a := a) (b := y) (by omega) (fun l hl => by rw [hz l hl]; simp),
      cell_up_sq (by omega)]
    have p1 : quantum k (a + 1) ≠ 0 := (quantum_pos (by omega) (by omega)).ne'
    have p2 : quantum k (a + 2) ≠ 0 := (quantum_pos (by omega) (by omega)).ne'
    have p3 : quantum k (a + y + 3) ≠ 0 := (quantum_pos (by omega) (by omega)).ne'
    have p4 : quantum k (a + y + 2) ≠ 0 := (quantum_pos (by omega) (by omega)).ne'
    have p5 : quantum k (y + 2) ≠ 0 := (quantum_pos (by omega) (by omega)).ne'
    have p6 : quantum k (y + 1) ≠ 0 := (quantum_pos (by omega) (by omega)).ne'
    have e1 : (if y = 0 then 0 else cell k (a, y) (a + 1, y) (a + 1, y - 1) ^ 2) =
        quantum k (a + 1) * quantum k (a + 2) * quantum k y * quantum k (y + 1) *
          quantum k (a + y + 2) * quantum k (a + y + 3) / quantum k 2 ^ 2 := by
      obtain _ | b := y
      · simp
      · rw [if_neg (by omega), cell_rotate, cell_rotate, Nat.add_sub_cancel,
          cell_down_sq (by omega)]
        rfl
    have e2 : (if y = 0 then 0 else
        (cell k (a, y) (a + 1, y) (a + 1, y - 1) ^ 2) ^ 2 / weight k (a + 1, y - 1)) =
        quantum k (a + 1) ^ 2 * quantum k (a + 2) * quantum k y * quantum k (y + 1) ^ 2 *
          quantum k (a + y + 2) * quantum k (a + y + 3) ^ 2 / quantum k 2 ^ 3 := by
      obtain _ | b := y
      · simp
      · rw [if_neg (by omega)] at e1 ⊢
        rw [e1]
        have p7 : quantum k (a + 1 + b + 2) ≠ 0 := (quantum_pos (by omega) (by omega)).ne'
        have e3 : a + (b + 1) + 2 = a + 1 + b + 2 := by ring
        simp only [weight, Nat.add_sub_cancel, e3]
        field_simp
    rw [e1, e2]
    have e4 : a + 1 + y + 2 = a + y + 3 := by ring
    have e5 : a + (y + 1) + 2 = a + y + 3 := by ring
    have e6 : a + 1 + 1 = a + 2 := by ring
    have e7 : y + 1 + 1 = y + 2 := by ring
    simp only [weight, e4, e5, e6, e7]
    constructor
    · field_simp
      linear_combination quantum_add_two k y
    · field_simp
      linear_combination quantum_identity_one k a y
  · obtain rfl : a = x + 1 := h1.symm
    rw [sum_two (a := x) (b := b) (by omega) (fun l hl => by rw [hz l hl]; simp),
      sum_two (a := x) (b := b) (by omega) (fun l hl => by rw [hz l hl]; simp),
      cell_rotate k (x + 1, b) (x, b + 1) (x, b), cell_rotate k (x, b + 1) (x, b),
      cell_up_sq (by omega)]
    have p1 : quantum k (x + 1) ≠ 0 := (quantum_pos (by omega) (by omega)).ne'
    have p2 : quantum k (x + 2) ≠ 0 := (quantum_pos (by omega) (by omega)).ne'
    have p3 : quantum k (x + b + 3) ≠ 0 := (quantum_pos (by omega) (by omega)).ne'
    have p4 : quantum k (x + b + 2) ≠ 0 := (quantum_pos (by omega) (by omega)).ne'
    have p5 : quantum k (b + 2) ≠ 0 := (quantum_pos (by omega) (by omega)).ne'
    have p6 : quantum k (b + 1) ≠ 0 := (quantum_pos (by omega) (by omega)).ne'
    have e1 : (if x + b + 1 = k then 0 else cell k (x + 1, b) (x, b + 1) (x + 1, b + 1) ^ 2) =
        quantum k (x + 1) * quantum k (x + 2) * quantum k (b + 1) * quantum k (b + 2) *
          quantum k (x + b + 3) * quantum k (x + b + 4) / quantum k 2 ^ 2 := by
      split_ifs with h
      · rw [show x + b + 4 = k + 3 by omega, quantum_top]
        simp
      · rw [cell_down_sq (by omega)]
    have e2 : (if x + b + 1 = k then 0 else
        (cell k (x + 1, b) (x, b + 1) (x + 1, b + 1) ^ 2) ^ 2 / weight k (x + 1, b + 1)) =
        quantum k (x + 1) ^ 2 * quantum k (x + 2) * quantum k (b + 1) ^ 2 * quantum k (b + 2) *
          quantum k (x + b + 3) ^ 2 * quantum k (x + b + 4) / quantum k 2 ^ 3 := by
      split_ifs with h
      · rw [show x + b + 4 = k + 3 by omega, quantum_top]
        simp
      · rw [cell_down_sq (by omega)]
        have p7 : quantum k (x + b + 4) ≠ 0 := (quantum_pos (by omega) (by omega)).ne'
        have e3 : x + 1 + (b + 1) + 2 = x + b + 4 := by ring
        simp only [weight, e3]
        field_simp
    rw [e1, e2]
    have e4 : x + 1 + b + 2 = x + b + 3 := by ring
    have e5 : x + (b + 1) + 2 = x + b + 3 := by ring
    have e6 : x + 1 + 1 = x + 2 := by ring
    have e7 : b + 1 + 1 = b + 2 := by ring
    simp only [weight, e4, e5, e6, e7]
    constructor
    · field_simp
      linear_combination quantum_add_two k (x + b + 2)
    · field_simp
      linear_combination quantum_identity_two k x b
  · rw [sum_three (a := x) (b := y) (by omega) (fun l hl => by rw [hz l hl]; simp),
      sum_three (a := x) (b := y) (by omega) (fun l hl => by rw [hz l hl]; simp),
      cell_rotate k (x, y + 1) (x, y) (x + 1, y), cell_up_sq (by omega)]
    have p1 : quantum k (x + 1) ≠ 0 := (quantum_pos (by omega) (by omega)).ne'
    have p2 : quantum k (x + 2) ≠ 0 := (quantum_pos (by omega) (by omega)).ne'
    have p3 : quantum k (x + y + 3) ≠ 0 := (quantum_pos (by omega) (by omega)).ne'
    have p4 : quantum k (x + y + 2) ≠ 0 := (quantum_pos (by omega) (by omega)).ne'
    have p5 : quantum k (y + 2) ≠ 0 := (quantum_pos (by omega) (by omega)).ne'
    have p6 : quantum k (y + 1) ≠ 0 := (quantum_pos (by omega) (by omega)).ne'
    have e1 : (if x = 0 then 0 else cell k (x, y + 1) (x, y) (x - 1, y + 1) ^ 2) =
        quantum k x * quantum k (x + 1) * quantum k (y + 1) * quantum k (y + 2) *
          quantum k (x + y + 2) * quantum k (x + y + 3) / quantum k 2 ^ 2 := by
      obtain _ | a := x
      · simp
      · rw [if_neg (by omega), cell_rotate, Nat.add_sub_cancel, cell_down_sq (by omega),
          show a + 1 + y + 2 = a + y + 3 by ring, show a + 1 + y + 3 = a + y + 4 by ring]
    have e2 : (if x = 0 then 0 else
        (cell k (x, y + 1) (x, y) (x - 1, y + 1) ^ 2) ^ 2 / weight k (x - 1, y + 1)) =
        quantum k x * quantum k (x + 1) ^ 2 * quantum k (y + 1) ^ 2 * quantum k (y + 2) *
          quantum k (x + y + 2) * quantum k (x + y + 3) ^ 2 / quantum k 2 ^ 3 := by
      obtain _ | a := x
      · simp
      · rw [if_neg (by omega)] at e1 ⊢
        rw [e1]
        have e3 : a + (y + 1) + 2 = a + 1 + y + 2 := by ring
        simp only [weight, Nat.add_sub_cancel, e3]
        field_simp
    rw [e1, e2]
    have e4 : x + 1 + y + 2 = x + y + 3 := by ring
    have e5 : x + (y + 1) + 2 = x + y + 3 := by ring
    have e6 : x + 1 + 1 = x + 2 := by ring
    have e7 : y + 1 + 1 = y + 2 := by ring
    simp only [weight, e4, e5, e6, e7]
    constructor
    · field_simp
      linear_combination quantum_add_two k x
    · field_simp
      have := quantum_identity_one k y x
      rw [add_comm y x] at this
      linear_combination this

/-- The cells of the two triangles on an edge, multiplied with each other. -/
theorem cell_mul_cell {v w l m : ℕ × ℕ} (hvw : IsEdge v w) (hl : IsEdge w l ∧ IsEdge l v)
    (hm : IsEdge w m ∧ IsEdge m v) (hlm : l ≠ m) (h1 : l.1 + l.2 ≤ k) (h2 : m.1 + m.2 ≤ k) 
    (h3 : v.1 + v.2 ≤ k) (h4 : w.1 + w.2 ≤ k) :
    cell k v w l ^ 2 * cell k v w m ^ 2 = weight k v * weight k w * weight k l * weight k m := by
  wlog h : l.2 < m.2 generalizing l m
  · rw [mul_comm, this hm hl hlm.symm h2 h1 ?_]
    · ring
    obtain ⟨a, b⟩ := v
    obtain ⟨x, y⟩ := w
    obtain ⟨c, d⟩ := l
    obtain ⟨e, f⟩ := m
    simp only [IsEdge, Prod.mk.injEq, ne_eq] at *
    omega
  obtain ⟨a, b⟩ := v
  obtain ⟨x, y⟩ := w
  obtain ⟨c, d⟩ := l
  obtain ⟨e, f⟩ := m
  simp only [IsEdge, Prod.mk.injEq, ne_eq] at hvw hl hm hlm h h1 h2 h3 h4
  have p2 : quantum k 2 ≠ 0 := (quantum_pos (by omega) (by omega)).ne'
  obtain ⟨rfl, rfl⟩ | ⟨h1, rfl⟩ | ⟨rfl, rfl⟩ := hvw
  · obtain rfl : c = a + 1 := by omega
    obtain rfl : y = d + 1 := by omega
    obtain rfl : e = a := by omega
    obtain rfl : f = d + 2 := by omega
    rw [cell_up_sq (by omega), cell_rotate, cell_rotate, cell_down_sq (by omega)]
    simp only [weight]
    ring_nf
  · obtain rfl : a = x + 1 := h1.symm
    obtain rfl : c = x := by omega
    obtain rfl : d = b := by omega
    obtain rfl : e = c + 1 := by omega
    obtain rfl : f = d + 1 := by omega
    rw [cell_down_sq (by omega), cell_rotate, cell_rotate, cell_up_sq (by omega)]
    simp only [weight]
    ring_nf
  · obtain rfl : c = x + 1 := by omega
    obtain rfl : d = y := by omega
    obtain rfl : x = e + 1 := by omega
    obtain rfl : f = d + 1 := by omega
    rw [cell_rotate, cell_up_sq (by omega), cell_rotate, cell_down_sq (by omega)]
    simp only [weight]
    ring_nf

/-- The identity behind the Frobenius-Perron condition. -/
theorem quantum_identity_four (k a b : ℕ) :
    quantum k (a + 2) * quantum k (b + 1) * quantum k (a + b + 3) +
      quantum k a * quantum k (b + 2) * quantum k (a + b + 2) +
      quantum k (a + 1) * quantum k b * quantum k (a + b + 1) =
    quantum k 3 * (quantum k (a + 1) * quantum k (b + 1) * quantum k (a + b + 2)) := by
  have h := root_sub_inv_ne_zero k
  have h0 := Complex.exp_ne_zero (Real.pi / (k + 3) * I)
  apply ofReal_injective
  push_cast
  simp only [quantum_eq]
  set q := exp (Real.pi / (k + 3) * I)
  generalize hD : q - q⁻¹ = D at *
  have : q ^ 3 - (q ^ 3)⁻¹ = D * (q ^ 2 + 1 + (q ^ 2)⁻¹) := by rw [← hD]; field_simp; ring
  rw [this]
  field_simp
  ring

/-- The Frobenius-Perron condition for the edges that begin in a vertex. -/
theorem sum_weight_succ {v : ℕ × ℕ} (hv : v.1 + v.2 ≤ k) :
    ∑ w ∈ vertices k, (if IsEdge v w then weight k w else 0) = quantum k 3 * weight k v := by
  obtain ⟨a, b⟩ := v
  simp only at hv
  have e0 (w : ℕ × ℕ) : (if IsEdge (a, b) w then weight k w else 0) =
      (if w = (a + 1, b) then weight k w else 0) +
      (if (w.1 + 1, w.2) = (a, b + 1) then weight k w else 0) +
      (if (w.1, w.2 + 1) = (a, b) then weight k w else 0) := by
    obtain ⟨x, y⟩ := w
    simp only [IsEdge, Prod.mk.injEq]
    split_ifs <;> first | omega | simp
  have e1 : ∑ w ∈ vertices k, (if w = (a + 1, b) then weight k w else 0) =
      quantum k (a + 2) * quantum k (b + 1) * quantum k (a + b + 3) / quantum k 2 := by
    rw [Finset.sum_ite_eq', weight, show a + 1 + b + 2 = a + b + 3 by ring]
    split_ifs with h
    · rfl
    · rw [mem_vertices] at h
      simp only at h
      rw [show a + b + 3 = k + 3 by omega, quantum_top]
      simp
  have e2 : ∑ w ∈ vertices k, (if (w.1 + 1, w.2) = (a, b + 1) then weight k w else 0) =
      quantum k a * quantum k (b + 2) * quantum k (a + b + 2) / quantum k 2 := by
    obtain _ | a := a
    · simp
    · have (w : ℕ × ℕ) : (w.1 + 1, w.2) = (a + 1, b + 1) ↔ w = (a, b + 1) := by
        simp [Prod.ext_iff]
      simp only [this]
      rw [Finset.sum_ite_eq', if_pos (by rw [mem_vertices]; simp only; omega), weight,
        show a + (b + 1) + 2 = a + 1 + b + 2 by ring]
  have e3 : ∑ w ∈ vertices k, (if (w.1, w.2 + 1) = (a, b) then weight k w else 0) =
      quantum k (a + 1) * quantum k b * quantum k (a + b + 1) / quantum k 2 := by
    obtain _ | b := b
    · simp
    · have (w : ℕ × ℕ) : (w.1, w.2 + 1) = (a, b + 1) ↔ w = (a, b) := by
        simp [Prod.ext_iff]
      simp only [this]
      rw [Finset.sum_ite_eq', if_pos (by rw [mem_vertices]; simp only; omega), weight,
        show a + (b + 1) + 1 = a + b + 2 by ring]
  simp only [e0, Finset.sum_add_distrib, e1, e2, e3]
  rw [weight]
  linear_combination quantum_identity_four k a b / quantum k 2

/-- The Frobenius-Perron condition for the edges that end in a vertex. -/
theorem sum_weight_pred {v : ℕ × ℕ} (hv : v.1 + v.2 ≤ k) :
    ∑ w ∈ vertices k, (if IsEdge w v then weight k w else 0) = quantum k 3 * weight k v := by
  have hswap (x y : ℕ) : weight k (x, y) = weight k (y, x) := by
    simp only [weight, add_comm y x]
    ring
  have := sum_weight_succ (k := k) (v := (v.2, v.1)) (by simp only; omega)
  rw [show weight k v = weight k (v.2, v.1) from hswap _ _, ← this]
  refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ (by simp) (by simp) ?_
  · rintro ⟨x, y⟩ h
    simp only [mem_vertices, Prod.swap] at *
    omega
  · rintro ⟨x, y⟩ h
    simp only [mem_vertices, Prod.swap] at *
    omega
  · rintro ⟨x, y⟩ h
    have : IsEdge (x, y) v ↔ IsEdge (v.2, v.1) (Prod.swap (x, y)) := by
      obtain ⟨a, b⟩ := v
      simp only [IsEdge, Prod.swap, Prod.mk.injEq]
      omega
    simp only [this, Prod.swap]
    rw [hswap]

/-- The weights of the vertices are positive. -/
theorem weight_pos {v : ℕ × ℕ} (hv : v.1 + v.2 ≤ k) (hk : 0 < k) : 0 < weight k v := by
  have h1 : 0 < quantum k (v.1 + 1) := quantum_pos (by omega) (by omega)
  have h2 : 0 < quantum k (v.2 + 1) := quantum_pos (by omega) (by omega)
  have h3 : 0 < quantum k (v.1 + v.2 + 2) := quantum_pos (by omega) (by omega)
  have h4 : 0 < quantum k 2 := quantum_pos (by omega) (by omega)
  rw [weight]
  positivity

/-- Two edges that begin in one vertex are sides of two triangles with a common third vertex. -/
theorem exists_closing_succ {i j j' : ℕ × ℕ} (hi : i.1 + i.2 ≤ k) (hj : j.1 + j.2 ≤ k)
    (hj' : j'.1 + j'.2 ≤ k) (h1 : IsEdge i j) (h2 : IsEdge i j') (h : j ≠ j') :
    ∃ l : ℕ × ℕ, l.1 + l.2 ≤ k ∧ IsEdge j l ∧ IsEdge j' l ∧ IsEdge l i ∧
      ∀ m, IsEdge j m → IsEdge j' m → m = l := by
  refine ⟨(j.1 + j'.1 - i.1, j.2 + j'.2 - i.2), ?_⟩
  obtain ⟨a, b⟩ := i
  obtain ⟨x, y⟩ := j
  obtain ⟨z, w⟩ := j'
  simp only [IsEdge, Prod.forall, Prod.mk.injEq, ne_eq] at *
  obtain ⟨rfl, rfl⟩ | ⟨h1, rfl⟩ | ⟨rfl, h1⟩ := h1 <;>
  obtain ⟨rfl, h2⟩ | ⟨h2, rfl⟩ | ⟨rfl, h2⟩ := h2 <;>
  refine ⟨by omega, by omega, by omega, by omega, fun p q h3 h4 => by omega⟩

/-- Two edges that end in one vertex are sides of two triangles with a common third vertex. -/
theorem exists_closing_pred {i i' j : ℕ × ℕ} (hi : i.1 + i.2 ≤ k) (hi' : i'.1 + i'.2 ≤ k)
    (hj : j.1 + j.2 ≤ k) (h1 : IsEdge i j) (h2 : IsEdge i' j) (h : i ≠ i') :
    ∃ l : ℕ × ℕ, l.1 + l.2 ≤ k ∧ IsEdge l i ∧ IsEdge l i' ∧ IsEdge j l ∧
      ∀ m, IsEdge m i → IsEdge m i' → m = l := by
  refine ⟨(i.1 + i'.1 - j.1, i.2 + i'.2 - j.2), ?_⟩
  obtain ⟨a, b⟩ := i
  obtain ⟨x, y⟩ := j
  obtain ⟨z, w⟩ := i'
  simp only [IsEdge, Prod.forall, Prod.mk.injEq, ne_eq] at *
  obtain ⟨rfl, rfl⟩ | ⟨h1, rfl⟩ | ⟨rfl, rfl⟩ := h1 <;>
  obtain ⟨h2, rfl⟩ | ⟨h2, h3⟩ | ⟨rfl, h2⟩ := h2 <;>
  refine ⟨by omega, by omega, by omega, by omega, fun p q h3 h4 => by omega⟩

/-- Four edges between two vertices and two different ones begin in one vertex. -/
theorem eq_of_square {i i' j j' : ℕ × ℕ} (h1 : IsEdge i j) (h2 : IsEdge i j') (h3 : IsEdge i' j)
    (h4 : IsEdge i' j') (h : j ≠ j') : i = i' := by
  obtain ⟨a, b⟩ := i
  obtain ⟨x, y⟩ := j
  obtain ⟨z, w⟩ := j'
  obtain ⟨p, q⟩ := i'
  simp only [IsEdge, Prod.mk.injEq, ne_eq] at *
  obtain ⟨rfl, rfl⟩ | ⟨h1, rfl⟩ | ⟨rfl, h1⟩ := h1 <;>
  obtain ⟨rfl, h2⟩ | ⟨h2, rfl⟩ | ⟨rfl, h2⟩ := h2 <;>
  omega

/-- A graph with an edge has positive level. -/
theorem level_pos {v w : ℕ × ℕ} (h : IsEdge v w) (hv : v.1 + v.2 ≤ k) (hw : w.1 + w.2 ≤ k) :
    0 < k := by
  obtain ⟨a, b⟩ := v
  obtain ⟨x, y⟩ := w
  simp only [IsEdge, Prod.mk.injEq] at *
  omega

/-- Ocneanu's second equation: the sum over the vertices that close four triangles. -/
theorem sum_cell_four {i i' j j' : ℕ × ℕ} (hi : i.1 + i.2 ≤ k) (hi' : i'.1 + i'.2 ≤ k)
    (hj : j.1 + j.2 ≤ k) (hj' : j'.1 + j'.2 ≤ k) (h1 : IsEdge i j) (h2 : IsEdge i j')
    (h3 : IsEdge i' j) (h4 : IsEdge i' j') :
    ∑ l ∈ vertices k, cell k i j l * cell k i' j l * cell k i j' l * cell k i' j' l / weight k l =
      (if j = j' then weight k i * weight k i' * weight k j else 0) +
        if i = i' then weight k i * weight k j * weight k j' else 0 := by
  have hk := level_pos h1 hi hj
  by_cases hii : i = i'
  · subst hii
    by_cases hjj : j = j'
    · subst hjj
      rw [if_pos rfl, if_pos rfl]
      have := (sum_cell hi hj h1).2
      convert this using 1
      · exact Finset.sum_congr rfl fun l _ => by ring
      · ring
    · obtain ⟨l, hl, e1, e2, e3, hu⟩ := exists_closing_succ hi hj hj' h1 h2 hjj
      have hl' : l ∈ vertices k := mem_vertices.2 hl
      rw [if_neg hjj, if_pos rfl, zero_add, Finset.sum_eq_single_of_mem l hl']
      · have := cell_mul_cell e3 ⟨h1, e1⟩ ⟨h2, e2⟩ hjj hj hj' hl hi
        rw [cell_rotate k l i, cell_rotate k l i] at this
        rw [div_eq_iff (weight_pos hl hk).ne']
        linear_combination this
      · intro m _ hm
        by_cases hjm : IsEdge j m
        · rw [cell_eq_zero (u := i) (v := j') (w := m) fun h => hm (hu m hjm h.2.1)]
          ring
        · rw [cell_eq_zero (u := i) (v := j) (w := m) fun h => hjm h.2.1]
          ring
  · obtain rfl : j = j' := by
      by_contra h
      exact hii (eq_of_square h1 h2 h3 h4 h)
    obtain ⟨l, hl, e1, e2, e3, hu⟩ := exists_closing_pred hi hi' hj h1 h3 hii
    have hl' : l ∈ vertices k := mem_vertices.2 hl
    rw [if_pos rfl, if_neg hii, add_zero, Finset.sum_eq_single_of_mem l hl']
    · have := cell_mul_cell e3 ⟨e1, h1⟩ ⟨e2, h3⟩ hii hi hi' hj hl
      rw [← cell_rotate k i j l, ← cell_rotate k i' j l] at this
      rw [div_eq_iff (weight_pos hl hk).ne']
      linear_combination this
    · intro m _ hm
      by_cases hjm : IsEdge m i
      · rw [cell_eq_zero (u := i') (v := j) (w := m) fun h => hm (hu m hjm h.2.2)]
        ring
      · rw [cell_eq_zero (u := i) (v := j) (w := m) fun h => hjm h.2.2]
        ring

/-- The cells of the square are the pairs of paths of length two with the same ends. -/
theorem isCell_iff {u w v' v : vertices k} : (square k).IsCell u w v' v ↔
    IsEdge u.1 v'.1 ∧ IsEdge v'.1 w.1 ∧ IsEdge u.1 v.1 ∧ IsEdge v.1 w.1 := by
  simp only [Square.IsCell, square, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- The root of unity `e^{πi/(k+3)}` as a quotient of the two coefficients of the connection. -/
noncomputable def root (k : ℕ) : ℂ := exp (2 * Real.pi * I / (3 * (k + 3))) *
    conj (exp (-(Real.pi * I / (3 * (k + 3)))))

/-- The quotient of the two coefficients is `e^{πi/(k+3)}`. -/
theorem root_eq (k : ℕ) : root k = exp ((Real.pi / (k + 3) : ℝ) * I) := by
  have h3 : ((k : ℂ) + 3) ≠ 0 := by
    exact_mod_cast (by positivity : ((k : ℝ) + 3) ≠ 0)
  rw [root, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_neg, map_div₀, map_mul, conj_ofReal, conj_I, map_add, map_natCast, map_ofNat]
  push_cast
  field_simp
  ring

/-- The sum of the root of unity and its inverse is `[2]`. -/
theorem root_add (k : ℕ) : root k + conj (root k) = quantum k 2 := by
  rw [add_conj, root_eq, exp_ofReal_mul_I_re, quantum, Nat.cast_ofNat, Real.sin_two_mul,
    mul_right_comm, mul_div_cancel_right₀ _ (sin_angle_pos k).ne']

/-- The quantum integer `[3]` is `[2]² - 1`. -/
theorem quantum_three (k : ℕ) : quantum k 3 = quantum k 2 ^ 2 - 1 := by
  have := quantum_add_two k 1
  rw [quantum_one] at this
  linear_combination this

/-- The first coefficient of the connection has absolute value one. -/
theorem norm_one_left (k : ℕ) : exp (2 * Real.pi * I / (3 * (k + 3))) *
    conj (exp (2 * Real.pi * I / (3 * (k + 3)))) = 1 := by
  rw [mul_conj, normSq_eq_norm_sq]
  have : 2 * Real.pi * I / (3 * (k + 3)) = ((2 * Real.pi / (3 * (k + 3)) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [this, norm_exp_ofReal_mul_I]
  simp

/-- The second coefficient of the connection has absolute value one. -/
theorem norm_one_right (k : ℕ) : exp (-(Real.pi * I / (3 * (k + 3)))) *
    conj (exp (-(Real.pi * I / (3 * (k + 3))))) = 1 := by
  rw [mul_conj, normSq_eq_norm_sq]
  have : -(Real.pi * I / (3 * (k + 3))) = ((-(Real.pi / (3 * (k + 3))) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [this, norm_exp_ofReal_mul_I]
  simp

/-- The value of the connection on a cell. -/
theorem connection_apply {u w v' v : vertices k} (h : (square k).IsCell u w v' v) :
    connection k u w v' v = (if v = v' then exp (2 * Real.pi * I / (3 * (k + 3))) else 0) -
      exp (-(Real.pi * I / (3 * (k + 3)))) * boltzmann k u v v' w := if_pos h

/-- The connection is symmetric in the two paths. -/
theorem connection_comm (u w v' v : vertices k) :
    connection k u w v' v = connection k u w v v' := by
  have h : (square k).IsCell u w v' v ↔ (square k).IsCell u w v v' := by
    rw [isCell_iff, isCell_iff]
    tauto
  rw [connection, connection]
  simp only [h, boltzmann, eq_comm (a := v), mul_comm (cell k u v w)]

/-- Unitarity for fixed ends. -/
theorem sum_middle (u w v' v'' : vertices k) (h1 : IsEdge u.1 v'.1) (h2 : IsEdge v'.1 w.1)
    (h3 : IsEdge u.1 v''.1) (h4 : IsEdge v''.1 w.1) :
    ∑ v, connection k u w v' v * conj (connection k u w v'' v) = if v' = v'' then 1 else 0 := by
  have hu := mem_vertices.1 u.2
  have hw := mem_vertices.1 w.2
  have hk := level_pos h1 hu (mem_vertices.1 v'.2)
  have pu := weight_pos hu hk
  have pw := weight_pos hw hk
  have key (v : vertices k) : connection k u w v' v * conj (connection k u w v'' v) =
      (((if v = v' then if v' = v'' then (1 : ℂ) else 0 else 0) -
        (if v = v' then root k * ((boltzmann k u v'' v' w : ℝ) : ℂ) else 0) -
        (if v = v'' then conj (root k) * ((boltzmann k u v' v'' w : ℝ) : ℂ) else 0)) +
        ((cell k u v' w * cell k u v'' w / (weight k u * weight k w) ^ 2 *
          cell k u v w ^ 2 : ℝ) : ℂ)) := by
    by_cases h : IsEdge u.1 v.1 ∧ IsEdge v.1 w.1
    · rw [connection_apply (isCell_iff.2 ⟨h1, h2, h⟩), connection_apply (isCell_iff.2 ⟨h3, h4, h⟩)]
      have n1 := norm_one_left k
      have n2 := norm_one_right k
      simp only [boltzmann, root, map_sub, map_mul, conj_ofReal, conj_conj] at *
      generalize exp (2 * Real.pi * I / (3 * (k + 3))) = α at *
      generalize exp (-(Real.pi * I / (3 * (k + 3)))) = β at *
      push_cast
      by_cases e1 : v = v' <;> by_cases e2 : v = v''
      · subst e1
        subst e2
        simp only [if_true]
        linear_combination n1 + (cell k u v w * cell k u v w / (weight k u * weight k w)) ^ 2 * n2
      · subst e1
        simp only [if_true, if_neg e2, map_zero]
        linear_combination (cell k u v w * cell k u v w / (weight k u * weight k w)) *
          (cell k u v'' w * cell k u v w / (weight k u * weight k w)) * n2
      · subst e2
        simp only [if_true, if_neg e1]
        linear_combination (cell k u v' w * cell k u v w / (weight k u * weight k w)) *
          (cell k u v w * cell k u v w / (weight k u * weight k w)) * n2
      · simp only [if_neg e1, if_neg e2, map_zero]
        linear_combination (cell k u v' w * cell k u v w / (weight k u * weight k w)) *
          (cell k u v'' w * cell k u v w / (weight k u * weight k w)) * n2
    · have hc (t : vertices k) : connection k u w t v = 0 :=
        if_neg fun h' => h (isCell_iff.1 h').2.2
      rw [hc, hc, zero_mul, if_neg (by rintro rfl; exact h ⟨h1, h2⟩),
        if_neg (by rintro rfl; exact h ⟨h1, h2⟩), if_neg (by rintro rfl; exact h ⟨h3, h4⟩),
        cell_eq_zero (u := u) (v := v) (w := w) fun h' => h ⟨h'.1, h'.2.1⟩]
      simp
  have key' : (cell k u v' w * cell k u v'' w / (weight k u * weight k w) ^ 2 *
      ∑ v ∈ vertices k, cell k u v w ^ 2) = quantum k 2 * boltzmann k u v' v'' w := by
    by_cases h : IsEdge w.1 u.1
    · have s1 := (sum_cell hw hu h).1
      simp only [cell_rotate k w u] at s1
      rw [s1, boltzmann]
      field_simp
    · rw [boltzmann, cell_eq_zero (u := u) (v := v') (w := w) fun h' => h h'.2.2]
      simp
  simp only [key]
  rw [Finset.sum_add_distrib, ← ofReal_sum, ← Finset.mul_sum,
    Finset.sum_coe_sort (vertices k) (fun v => cell k u v w ^ 2), key']
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have e : boltzmann k u v'' v' w = boltzmann k u v' v'' w := by
    rw [boltzmann, boltzmann, mul_comm (cell k u v'' w)]
  rw [e]
  push_cast
  rw [← root_add]
  ring

/-- Unitarity for fixed middle vertices, after renormalisation. -/
theorem sum_end (v v' u u' : vertices k) (h1 : IsEdge u.1 v.1) (h2 : IsEdge u.1 v'.1)
    (h3 : IsEdge u'.1 v.1) (h4 : IsEdge u'.1 v'.1) :
    ∑ w : vertices k, (weight k w : ℂ) * (connection k u w v' v * conj (connection k u' w v' v)) =
      if u = u' then ((weight k v * weight k v' / weight k u : ℝ) : ℂ) else 0 := by
  have hv := mem_vertices.1 v.2
  have hv' := mem_vertices.1 v'.2
  have hu := mem_vertices.1 u.2
  have hu' := mem_vertices.1 u'.2
  have hk := level_pos h1 hu hv
  have pv := weight_pos hv hk
  have pv' := weight_pos hv' hk
  have pu := weight_pos hu hk
  have pu' := weight_pos hu' hk
  have key (w : vertices k) :
      (weight k w : ℂ) * (connection k u w v' v * conj (connection k u' w v' v)) =
      (if v = v' then (((if IsEdge v.1 w.1 then weight k w else 0 : ℝ) : ℂ) -
        root k * ((cell k u' v w * cell k u' v' w / weight k u' : ℝ) : ℂ) -
        conj (root k) * ((cell k u v w * cell k u v' w / weight k u : ℝ) : ℂ)) else 0) +
        ((cell k u v w * cell k u' v w * cell k u v' w * cell k u' v' w / weight k w /
          (weight k u * weight k u') : ℝ) : ℂ) := by
    have pw := weight_pos (mem_vertices.1 w.2) hk
    by_cases h : IsEdge v.1 w.1 ∧ IsEdge v'.1 w.1
    · rw [connection_apply (isCell_iff.2 ⟨h2, h.2, h1, h.1⟩),
        connection_apply (isCell_iff.2 ⟨h4, h.2, h3, h.1⟩), if_pos h.1]
      have n1 := norm_one_left k
      have n2 := norm_one_right k
      have cw : (weight k w : ℂ) ≠ 0 := by exact_mod_cast pw.ne'
      have cu : (weight k u : ℂ) ≠ 0 := by exact_mod_cast pu.ne'
      have cu' : (weight k u' : ℂ) ≠ 0 := by exact_mod_cast pu'.ne'
      simp only [boltzmann, root, map_sub, map_mul, conj_ofReal, conj_conj] at *
      generalize exp (2 * Real.pi * I / (3 * (k + 3))) = α at *
      generalize exp (-(Real.pi * I / (3 * (k + 3)))) = β at *
      push_cast
      split_ifs with hvv
      · have e (a b c d : ℂ) : (weight k w : ℂ) * ((α - β * (a * b / (weight k u * weight k w))) *
            (conj α - conj β * (c * d / (weight k u' * weight k w)))) =
            α * conj α * weight k w - α * conj β * (c * d / weight k u') -
            conj α * β * (a * b / weight k u) +
            β * conj β * (a * c * b * d / weight k w / (weight k u * weight k u')) := by
          field_simp
          ring
        rw [e, n1, n2]
        ring
      · have e (a b c d : ℂ) : (weight k w : ℂ) * ((0 - β * (a * b / (weight k u * weight k w))) *
            (0 - conj β * (c * d / (weight k u' * weight k w)))) =
            β * conj β * (a * c * b * d / weight k w / (weight k u * weight k u')) := by
          field_simp
          ring
        simp only [map_zero]
        rw [e, n2]
        ring
    · have hc (t : vertices k) : connection k t w v' v = 0 :=
        if_neg fun h' => h ⟨(isCell_iff.1 h').2.2.2, (isCell_iff.1 h').2.1⟩
      rw [hc, hc, zero_mul, mul_zero]
      by_cases hvw : IsEdge v.1 w.1
      · have e (t : ℕ × ℕ) : cell k t v' w = 0 := cell_eq_zero fun h' => h ⟨hvw, h'.2.1⟩
        rw [if_neg (by rintro rfl; exact h ⟨hvw, hvw⟩)]
        simp [e]
      · have e (t : ℕ × ℕ) : cell k t v w = 0 := cell_eq_zero fun h' => hvw h'.2.1
        simp [e, hvw]
  have four := sum_cell_four hu hu' hv hv' h1 h2 h3 h4
  simp only [key]
  rw [Finset.sum_add_distrib, ← ofReal_sum, ← Finset.sum_div,
    Finset.sum_coe_sort (vertices k) (fun w => cell k u v w * cell k u' v w * cell k u v' w *
      cell k u' v' w / weight k w), four]
  by_cases hvv : v = v'
  · subst hvv
    simp only [if_true, Finset.sum_sub_distrib, ← Finset.mul_sum, ← ofReal_sum, ← Finset.sum_div]
    have fp := sum_weight_succ hv
    have s1 := (sum_cell hu hv h1).1
    have s2 := (sum_cell hu' hv h3).1
    simp only [pow_two] at s1 s2
    rw [Finset.sum_coe_sort (vertices k) (fun w => if IsEdge v.1 w then weight k w else 0), fp,
      Finset.sum_coe_sort (vertices k) (fun w => cell k u v w * cell k u v w), s1,
      Finset.sum_coe_sort (vertices k) (fun w => cell k u' v w * cell k u' v w), s2]
    have e1 : quantum k 2 * weight k u * weight k v / weight k u = quantum k 2 * weight k v := by
      field_simp
    have e2 : quantum k 2 * weight k u' * weight k v / weight k u' = quantum k 2 * weight k v := by
      field_simp
    have e3 := root_add k
    rw [e1, e2, sub_sub, ← add_mul, e3, quantum_three]
    simp only [← ofReal_mul, ← ofReal_sub, ← ofReal_add]
    split_ifs with huu huu' huu'
    · subst huu'
      congr 1
      field_simp
      ring
    · exact absurd (Subtype.ext huu) huu'
    · exact absurd (congrArg _ huu') huu
    · rw [← ofReal_zero]
      congr 1
      field_simp
      ring
  · rw [if_neg fun h => hvv (Subtype.ext h)]
    simp only [if_neg hvv, Finset.sum_const_zero, zero_add]
    split_ifs with huu huu' huu'
    · subst huu'
      congr 1
      field_simp
    · exact absurd (Subtype.ext huu) huu'
    · exact absurd (congrArg _ huu') huu
    · simp

/-- Exchange of the coordinates reverses the edges. -/
theorem isEdge_swap {v w : ℕ × ℕ} : IsEdge v.swap w.swap ↔ IsEdge w v := by
  obtain ⟨a, b⟩ := v
  obtain ⟨x, y⟩ := w
  simp only [IsEdge, Prod.swap, Prod.mk.injEq]
  omega

/-- Exchange of the coordinates preserves the weights. -/
theorem weight_swap (k : ℕ) (v : ℕ × ℕ) : weight k v.swap = weight k v := by
  simp only [weight, Prod.fst_swap, Prod.snd_swap, add_comm v.2 v.1]
  ring

/-- Exchange of the coordinates preserves the cells. -/
theorem cell_swap (k : ℕ) (u v w : ℕ × ℕ) : cell k u.swap v.swap w.swap = cell k w v u := by
  have h1 : min u.1 (min v.1 w.1) = min w.1 (min v.1 u.1) := by omega
  have h2 : min u.2 (min v.2 w.2) = min w.2 (min v.2 u.2) := by omega
  have h3 : max (u.2 + u.1) (max (v.2 + v.1) (w.2 + w.1)) =
      max (w.1 + w.2) (max (v.1 + v.2) (u.1 + u.2)) := by omega
  have h4 : ((u.swap ∈ vertices k ∧ v.swap ∈ vertices k ∧ w.swap ∈ vertices k) ∧
      IsEdge u.swap v.swap ∧ IsEdge v.swap w.swap ∧ IsEdge w.swap u.swap) ↔
      (w ∈ vertices k ∧ v ∈ vertices k ∧ u ∈ vertices k) ∧
        IsEdge w v ∧ IsEdge v u ∧ IsEdge u w := by
    simp only [isEdge_swap, mem_vertices, Prod.fst_swap, Prod.snd_swap, add_comm]
    tauto
  rw [cell, cell]
  simp only [h4, Prod.fst_swap, Prod.snd_swap, h1, h2, h3]
  congr 3
  ring

/-- Exchange of the coordinates, which reverses the edges of the graph. -/
def swapEquiv (k : ℕ) : vertices k ≃ vertices k :=
  (Equiv.prodComm ℕ ℕ).subtypeEquiv fun v => by
    simp only [mem_vertices, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, add_comm]

/-- Exchange of the coordinates preserves the connection. -/
theorem connection_swap (u w v' v : vertices k) :
    connection k (swapEquiv k w) (swapEquiv k u) (swapEquiv k v') (swapEquiv k v) =
      connection k u w v' v := by
  have e (v : vertices k) : (swapEquiv k v).1 = v.1.swap := rfl
  have h : (square k).IsCell (swapEquiv k w) (swapEquiv k u) (swapEquiv k v') (swapEquiv k v) ↔
      (square k).IsCell u w v' v := by
    simp only [isCell_iff, e, isEdge_swap]
    tauto
  rw [connection, connection]
  simp only [h, boltzmann, e, weight_swap, cell_swap, EmbeddingLike.apply_eq_iff_eq,
    mul_comm (weight k w)]

/-- The connection is biunitary at every level. -/
theorem isBiunitary_connection (k : ℕ) : (square k).IsBiunitary (connection k) where
  eq_zero u w v' v h := if_neg h
  sum_Y u w v' v'' h1 h2 h3 h4 := by
    simp only [square, decide_eq_true_eq] at h1 h2 h3 h4
    exact sum_middle u w v' v'' h1 h2 h3 h4
  sum_Z u w v v'' h1 h2 h3 h4 := by
    simp only [square, decide_eq_true_eq] at h1 h2 h3 h4
    simp only [connection_comm u w _ v, connection_comm u w _ v'']
    exact sum_middle u w v v'' h1 h2 h3 h4
  sum_U v' v u u' h1 h2 h3 h4 := by
    simp only [square, decide_eq_true_eq] at h1 h2 h3 h4
    exact sum_end v v' u u' h2 h1 h4 h3
  sum_X v' v w w' h1 h2 h3 h4 := by
    simp only [square, decide_eq_true_eq] at h1 h2 h3 h4
    have := sum_end (k := k) (swapEquiv k v) (swapEquiv k v') (swapEquiv k w) (swapEquiv k w')
      (isEdge_swap.2 h2) (isEdge_swap.2 h1) (isEdge_swap.2 h4) (isEdge_swap.2 h3)
    rw [← Equiv.sum_comp (swapEquiv k)] at this
    have e (v : vertices k) : weight k (swapEquiv k v).1 = weight k v := weight_swap k v.1
    simp only [connection_swap, e, EmbeddingLike.apply_eq_iff_eq] at this
    exact this

end Published5.SuThree
