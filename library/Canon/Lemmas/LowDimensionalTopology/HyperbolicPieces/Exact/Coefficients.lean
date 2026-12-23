/-
Arithmetic of integer polynomials given by lists of coefficients.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Exact.Intervals
import Canon.Lemmas.NormalSurfaces.Conjugacy.WordProblem
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Polynomial.Content

/-!
# Lists of coefficients

Sums, multiples and products of polynomials given by lists of coefficients, computed by primitive
recursive functions, and the comparison of two lists as polynomials.  Every rational polynomial is
a multiple of a list.

## Main definitions

* `LowDimensionalTopology.Exact.toPoly`, `LowDimensionalTopology.Exact.polyAdd`, `LowDimensionalTopology.Exact.polyScale`,
  `LowDimensionalTopology.Exact.polyMul`, `LowDimensionalTopology.Exact.samePoly`.

## Main results

* `LowDimensionalTopology.Exact.polyVal_eq_aeval`, `LowDimensionalTopology.Exact.samePoly_iff`,
  `LowDimensionalTopology.Exact.exists_list_of_ratPoly`.
-/

open Polynomial

namespace LowDimensionalTopology.Exact

/-- The polynomial of a list of coefficients. -/
noncomputable def toPoly : List ℤ → ℤ[X]
  | [] => 0
  | c :: t => C c + X * toPoly t

/-- The sum of two lists of coefficients. -/
def polyAdd (p q : List ℤ) : List ℤ :=
  (List.range (p.length + q.length)).map fun j => p.getD j 0 + q.getD j 0

/-- A multiple of a list of coefficients. -/
def polyScale (m : ℤ) (p : List ℤ) : List ℤ :=
  p.map fun c => m * c

/-- The product of two lists of coefficients. -/
def polyMul (p q : List ℤ) : List ℤ :=
  p.foldr (fun c r => polyAdd (polyScale c q) (0 :: r)) []

/-- Two lists have the same coefficients. -/
def samePoly (p q : List ℤ) : Bool :=
  (List.range (p.length + q.length)).all fun j => decide (p.getD j 0 = q.getD j 0)

/-- The value of a list is that of its polynomial. -/
theorem polyVal_eq_aeval (p : List ℤ) (x : ℝ) : polyVal p x = aeval x (toPoly p) := by
  induction p with
  | nil => simp [polyVal, toPoly]
  | cons c t ih => simp [polyVal, toPoly, ih]

/-- The coefficients are those of the list. -/
theorem coeff_toPoly (p : List ℤ) (j : ℕ) : (toPoly p).coeff j = p.getD j 0 := by
  induction p generalizing j with
  | nil => simp [toPoly]
  | cons c t ih =>
    cases j with
    | zero => simp [toPoly, mul_coeff_zero]
    | succ k => rw [toPoly, coeff_add, coeff_C_succ, coeff_X_mul, ih, zero_add, List.getD_cons_succ]

/-- Beyond the length the coefficients vanish. -/
theorem getD_of_length_le {p : List ℤ} {j : ℕ} (h : p.length ≤ j) : p.getD j 0 = 0 :=
  List.getD_eq_default _ _ h

/-- The polynomial of a sum. -/
theorem toPoly_polyAdd (p q : List ℤ) : toPoly (polyAdd p q) = toPoly p + toPoly q := by
  refine Polynomial.ext fun j => ?_
  rw [coeff_add, coeff_toPoly, coeff_toPoly, coeff_toPoly]
  rcases lt_or_ge j (p.length + q.length) with h | h
  · rw [List.getD_eq_getElem _ _ (by simpa [polyAdd] using h)]
    simp [polyAdd]
  · rw [getD_of_length_le (p := polyAdd p q) (by simpa [polyAdd] using h),
      getD_of_length_le (p := p) (by omega), getD_of_length_le (p := q) (by omega), add_zero]

/-- The polynomial of a multiple. -/
theorem toPoly_polyScale (m : ℤ) (p : List ℤ) : toPoly (polyScale m p) = C m * toPoly p := by
  induction p with
  | nil => simp [polyScale, toPoly]
  | cons c t ih =>
    rw [show polyScale m (c :: t) = m * c :: polyScale m t from rfl, toPoly, toPoly, ih, map_mul]
    ring

/-- The polynomial of a product. -/
theorem toPoly_polyMul (p q : List ℤ) : toPoly (polyMul p q) = toPoly p * toPoly q := by
  induction p with
  | nil => simp [polyMul, toPoly]
  | cons c t ih =>
    rw [show polyMul (c :: t) q = polyAdd (polyScale c q) (0 :: polyMul t q) from rfl,
      toPoly_polyAdd, toPoly_polyScale, toPoly, toPoly, ih, map_zero, zero_add]
    ring

/-- The value of a sum. -/
theorem polyVal_polyAdd (p q : List ℤ) (x : ℝ) :
    polyVal (polyAdd p q) x = polyVal p x + polyVal q x := by
  simp [polyVal_eq_aeval, toPoly_polyAdd]

/-- The value of a multiple. -/
theorem polyVal_polyScale (m : ℤ) (p : List ℤ) (x : ℝ) :
    polyVal (polyScale m p) x = m * polyVal p x := by
  simp [polyVal_eq_aeval, toPoly_polyScale]

/-- The value of a product. -/
theorem polyVal_polyMul (p q : List ℤ) (x : ℝ) :
    polyVal (polyMul p q) x = polyVal p x * polyVal q x := by
  simp [polyVal_eq_aeval, toPoly_polyMul]

/-- **The comparison tells whether the polynomials are equal.** -/
theorem samePoly_iff {p q : List ℤ} : samePoly p q = true ↔ toPoly p = toPoly q := by
  simp only [samePoly, List.all_eq_true, List.mem_range, decide_eq_true_eq, Polynomial.ext_iff,
    coeff_toPoly]
  refine ⟨fun h j => ?_, fun h j _ => h j⟩
  rcases lt_or_ge j (p.length + q.length) with hj | hj
  · exact h j hj
  · rw [getD_of_length_le (p := p) (by omega), getD_of_length_le (p := q) (by omega)]

/-- Every polynomial is that of a list. -/
theorem exists_list_eq_toPoly (P : ℤ[X]) : ∃ p, toPoly p = P := by
  refine ⟨(List.range (P.natDegree + 1)).map P.coeff, Polynomial.ext fun j => ?_⟩
  rw [coeff_toPoly]
  rcases lt_or_ge j (P.natDegree + 1) with h | h
  · rw [List.getD_eq_getElem _ _ (by simpa using h)]
    simp
  · rw [getD_of_length_le (by simpa using h), coeff_eq_zero_of_natDegree_lt (by omega)]

/-- **Every rational polynomial is a multiple of a list of integers.** -/
theorem exists_list_of_ratPoly (P : ℚ[X]) :
    ∃ (m : ℕ) (p : List ℤ), 0 < m ∧ (toPoly p).map (Int.castRingHom ℚ) = C (m : ℚ) * P := by
  suffices h : ∃ (m : ℕ) (Q : ℤ[X]), 0 < m ∧ Q.map (Int.castRingHom ℚ) = C (m : ℚ) * P by
    obtain ⟨m, Q, hm, hQ⟩ := h
    obtain ⟨p, rfl⟩ := exists_list_eq_toPoly Q
    exact ⟨m, p, hm, hQ⟩
  induction P using Polynomial.induction_on' with
  | add P P' h h' =>
    obtain ⟨m, Q, hm, hQ⟩ := h
    obtain ⟨m', Q', hm', hQ'⟩ := h'
    refine ⟨m * m', C (m' : ℤ) * Q + C (m : ℤ) * Q', Nat.mul_pos hm hm', ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, hQ, hQ', Nat.cast_mul, map_mul,
      map_natCast, Polynomial.map_natCast]
    ring
  | monomial k a =>
    refine ⟨a.den, monomial k a.num, a.den_pos, ?_⟩
    rw [map_monomial, C_mul_monomial, eq_intCast, ← Rat.mul_den_eq_num, mul_comm]

section Computability

open Primrec

/-- Sums are primitive recursive. -/
theorem primrec_polyAdd : Primrec₂ polyAdd :=
  (list_map (list_range.comp (Primrec.nat_add.comp (list_length.comp fst) (list_length.comp snd)))
    (int_add.comp ((list_getD 0).comp (fst.comp fst) snd)
      ((list_getD 0).comp (snd.comp fst) snd)).to₂).to₂

/-- Multiples are primitive recursive. -/
theorem primrec_polyScale : Primrec₂ polyScale :=
  (list_map snd (StandardForms.JonesTail.primrec_int_mul.comp (fst.comp fst) snd).to₂).to₂

/-- Products are primitive recursive. -/
theorem primrec_polyMul : Primrec₂ polyMul :=
  (list_foldr fst (Primrec.const [])
    (primrec_polyAdd.comp (primrec_polyScale.comp (fst.comp snd) (snd.comp fst))
      (list_cons.comp (Primrec.const 0) (snd.comp snd))).to₂).to₂

/-- The comparison is primitive recursive. -/
theorem primrec_samePoly : Primrec₂ samePoly :=
  (NormalSurfaces.Conjugacy.primrec_all_range
    (Primrec.nat_add.comp (list_length.comp fst) (list_length.comp snd))
    (Primrec.eq.comp ((list_getD 0).comp (fst.comp fst) snd)
      ((list_getD 0).comp (snd.comp fst) snd)).decide.to₂).to₂

end Computability

end LowDimensionalTopology.Exact
