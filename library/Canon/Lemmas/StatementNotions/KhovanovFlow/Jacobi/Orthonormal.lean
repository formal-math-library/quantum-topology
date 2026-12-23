/-
The orthonormal polynomials of a finite measure, in Plücker coordinates: orthogonality.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.Jacobi.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Field

/-!
# Orthonormal polynomials from Plücker coordinates

For weights `v` and numbers `lam` on a finite set, the rows made from the Plücker coordinates are,
up to the weights, the orthonormal polynomials of the measure with the weights `v ^ 2` at the
points `lam`: Heine's formula. So they are orthonormal, and the diagonal matrix of the `lam` is
tridiagonal in this basis.

## Main results

* `StatementNotions.KhovanovFlow.sum_row_mul_row`: the rows are orthonormal.
* `StatementNotions.KhovanovFlow.jacobi_eq_zero`: the matrix is tridiagonal.
* `StatementNotions.KhovanovFlow.jacobi_succ`: its entries next to the diagonal.
-/

open Finset Polynomial

namespace StatementNotions.KhovanovFlow

variable {ι : Type*} [LinearOrder ι] {lam v : ι → ℝ} {S U : Finset ι} {c : ι} {i j : ℕ}

/-- The Plücker coordinate on a set with one more element. -/
theorem plucker_insert (hc : c ∉ U) : (-1) ^ {t ∈ U | c < t}.card * plucker lam v (insert c U) =
    v c * plucker lam v U * ∏ t ∈ U, (lam c - lam t) := by
  have h1 : ∏ t ∈ insert c U with t < c, (lam c - lam t) =
      ∏ t ∈ U with ¬ c < t, (lam c - lam t) := by
    rw [filter_insert, if_neg (lt_irrefl c)]
    refine prod_congr (filter_congr fun t ht => ?_) fun _ _ => rfl
    rw [not_lt, le_iff_lt_or_eq, or_iff_left]
    exact fun e => hc (e ▸ ht)
  have h2 : ∏ a ∈ U, ∏ t ∈ insert c U with t < a, (lam a - lam t) =
      (∏ a ∈ U with c < a, (lam a - lam c)) * ∏ a ∈ U, ∏ t ∈ U with t < a, (lam a - lam t) := by
    rw [prod_filter, ← prod_mul_distrib]
    refine prod_congr rfl fun a _ => ?_
    rw [filter_insert]
    split_ifs with h
    · rw [prod_insert fun h' => hc (mem_filter.1 h').1]
    · rw [one_mul]
  have h3 : (-1) ^ {t ∈ U | c < t}.card * ∏ a ∈ U with c < a, (lam a - lam c) =
      ∏ t ∈ U with c < t, (lam c - lam t) := by
    rw [← prod_const, ← prod_mul_distrib]
    exact prod_congr rfl fun t _ => by ring
  rw [plucker, prod_insert hc, prod_insert hc, h1, h2, plucker,
    ← prod_filter_mul_prod_filter_not U (c < ·) fun t => lam c - lam t, ← h3]
  ring

/-- The Plücker coordinates of the flag of positive weights are positive. -/
theorem plucker_pos (hlam : StrictMonoOn lam U) (hv : ∀ t ∈ U, 0 < v t) : 0 < plucker lam v U :=
  mul_pos (prod_pos hv) <| prod_pos fun _ hc => prod_pos fun _ ht =>
    sub_pos.2 (hlam (mem_filter.1 ht).1 hc (mem_filter.1 ht).2)

/-- The lengths of the Plücker coordinates of the flag of positive weights are positive. -/
theorem degreeNorm_pos (hlam : StrictMonoOn lam S) (hv : ∀ t ∈ S, 0 < v t) (hi : i ≤ S.card) :
    0 < degreeNorm (plucker lam v) S i :=
  Real.sqrt_pos.2 <| sum_pos (fun _ hU => pow_pos (plucker_pos
    (hlam.mono (mem_powersetCard.1 hU).1) fun _ ht => hv _ ((mem_powersetCard.1 hU).1 ht)) 2)
    (powersetCard_nonempty.2 hi)

omit [LinearOrder ι] in
/-- The square of the length of the coordinates in one degree. -/
theorem degreeNorm_sq (P : Finset ι → ℝ) :
    degreeNorm P S i ^ 2 = ∑ U ∈ S.powersetCard i, P U ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

/-- A sum over the pairs of an element of `S` and a subset with `i` further elements, by the union
of the two. -/
theorem sum_powersetCard_erase (g : ι → Finset ι → ℝ) :
    ∑ c ∈ S, ∑ U ∈ (S.erase c).powersetCard i, g c U =
      ∑ V ∈ S.powersetCard (i + 1), ∑ c ∈ V, g c (V.erase c) := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun x _ => ⟨insert x.1 x.2, x.1⟩) (fun y _ => ⟨y.2, y.1.erase y.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨c, U⟩ h
    simp only [mem_sigma, mem_powersetCard, subset_erase] at h ⊢
    exact ⟨⟨insert_subset h.1 h.2.1.1, by rw [card_insert_of_notMem h.2.1.2, h.2.2]⟩,
      mem_insert_self _ _⟩
  · rintro ⟨V, c⟩ h
    simp only [mem_sigma, mem_powersetCard] at h ⊢
    exact ⟨h.1.1 h.2, erase_subset_erase _ h.1.1, by rw [card_erase_of_mem h.2, h.1.2]; rfl⟩
  · rintro ⟨c, U⟩ h
    simp only [mem_sigma, mem_powersetCard, subset_erase] at h
    simp [erase_insert h.2.1.2]
  · rintro ⟨V, c⟩ h
    simp only [mem_sigma, mem_powersetCard] at h
    simp [insert_erase h.2]
  · rintro ⟨c, U⟩ h
    simp only [mem_sigma, mem_powersetCard, subset_erase] at h
    simp [erase_insert h.2.1.2]

/-- Heine's formula: the orthogonal polynomial of degree `i` of the measure with the weights
`v ^ 2` at the points `lam`, up to a factor. -/
noncomputable def heine (lam v : ι → ℝ) (S : Finset ι) (i : ℕ) : ℝ[X] :=
  ∑ U ∈ S.powersetCard i, C (plucker lam v U ^ 2) * Lagrange.nodal U lam

/-- The value of the polynomial at a point of the measure. -/
theorem eval_heine : (heine lam v S i).eval (lam c) =
    ∑ U ∈ (S.erase c).powersetCard i, plucker lam v U ^ 2 * ∏ t ∈ U, (lam c - lam t) := by
  simp only [heine, eval_finsetSum, eval_mul, eval_C, Lagrange.eval_nodal]
  refine (sum_subset (powersetCard_mono (erase_subset _ _)) fun U hU hU' => ?_).symm
  have hcU : c ∈ U := by
    by_contra h
    exact hU' (mem_powersetCard.2 ⟨subset_erase.2 ⟨(mem_powersetCard.1 hU).1, h⟩,
      (mem_powersetCard.1 hU).2⟩)
  rw [prod_eq_zero hcU (sub_self _), mul_zero]

/-- The polynomial has degree at most `i`. -/
theorem degree_heine_le : (heine lam v S i).degree ≤ i := by
  refine (degree_sum_le _ _).trans (Finset.sup_le fun U hU => ?_)
  rw [← smul_eq_C_mul]
  refine (degree_smul_le _ _).trans ?_
  rw [Lagrange.degree_nodal, (mem_powersetCard.1 hU).2]

/-- The leading coefficient of the polynomial. -/
theorem coeff_heine : (heine lam v S i).coeff i = degreeNorm (plucker lam v) S i ^ 2 := by
  rw [heine, finsetSum_coeff, degreeNorm_sq]
  refine sum_congr rfl fun U hU => ?_
  have h := (Lagrange.nodal_monic (s := U) (v := lam)).coeff_natDegree
  rw [Lagrange.natDegree_nodal, (mem_powersetCard.1 hU).2] at h
  rw [coeff_C_mul, h, mul_one]

/-- The polynomial of degree `i` is orthogonal to the polynomials of smaller degree. -/
theorem sum_heine_mul (hlam : StrictMonoOn lam S) {f : ℝ[X]} (hf : f.degree ≤ i) :
    ∑ c ∈ S, v c ^ 2 * (heine lam v S i).eval (lam c) * f.eval (lam c) =
      degreeNorm (plucker lam v) S (i + 1) ^ 2 * f.coeff i := by
  have h (c) (hc : c ∈ S) : v c ^ 2 * (heine lam v S i).eval (lam c) * f.eval (lam c) =
      ∑ U ∈ (S.erase c).powersetCard i,
        plucker lam v (insert c U) ^ 2 * (f.eval (lam c) / ∏ t ∈ U, (lam c - lam t)) := by
    rw [eval_heine, mul_sum, sum_mul]
    refine sum_congr rfl fun U hU => ?_
    have hU' := subset_erase.1 (mem_powersetCard.1 hU).1
    have h0 : ∏ t ∈ U, (lam c - lam t) ≠ 0 := prod_ne_zero_iff.2 fun t ht => sub_ne_zero.2
      fun e => hU'.2 (hlam.injOn hc (hU'.1 ht) e ▸ ht)
    have h1 : plucker lam v (insert c U) ^ 2 =
        (v c * plucker lam v U * ∏ t ∈ U, (lam c - lam t)) ^ 2 := by
      rw [← plucker_insert hU'.2, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow,
        one_mul]
    rw [h1]
    field
  rw [sum_congr rfl h, sum_powersetCard_erase fun c U =>
    plucker lam v (insert c U) ^ 2 * (f.eval (lam c) / ∏ t ∈ U, (lam c - lam t)),
    degreeNorm_sq, sum_mul]
  refine sum_congr rfl fun V hV => ?_
  obtain ⟨hVS, hVi⟩ := mem_powersetCard.1 hV
  have := Lagrange.coeff_eq_sum (hlam.injOn.mono hVS) (P := f)
    (hf.trans_lt (by rw [hVi]; exact_mod_cast Nat.lt_succ_self i))
  rw [hVi, Nat.add_sub_cancel] at this
  rw [this, mul_sum]
  exact sum_congr rfl fun c hc => by rw [insert_erase hc]

/-- The rows are the orthogonal polynomials, multiplied by the weights and normalised. -/
theorem row_eq_heine : row (normalized (plucker lam v) S) S i c =
    v c * (heine lam v S i).eval (lam c) /
      (degreeNorm (plucker lam v) S i * degreeNorm (plucker lam v) S (i + 1)) := by
  rw [row, eval_heine, mul_sum, sum_div]
  refine sum_congr rfl fun U hU => ?_
  obtain ⟨hUS, hUi⟩ := mem_powersetCard.1 hU
  have hc := (subset_erase.1 hUS).2
  rw [normalized, normalized, card_insert_of_notMem hc, hUi, div_mul_div_comm, mul_div_assoc',
    mul_left_comm, plucker_insert hc]
  ring

/-- The matrix of `lam` in the basis of the rows is symmetric. -/
theorem jacobi_comm (m : Finset ι → ℝ) : jacobi lam m S i j = jacobi lam m S j i :=
  sum_congr rfl fun _ _ => by rw [mul_comm (row m S i _)]

variable (hlam : StrictMonoOn lam S) (hv : ∀ c ∈ S, 0 < v c)
include hlam hv

/-- A row is orthogonal to the polynomials of smaller degree, multiplied by the weights. -/
theorem sum_row_mul_eval (hi : i < S.card) {f : ℝ[X]} (hf : f.degree ≤ i) :
    ∑ c ∈ S, row (normalized (plucker lam v) S) S i c * (v c * f.eval (lam c)) =
      degreeNorm (plucker lam v) S (i + 1) / degreeNorm (plucker lam v) S i * f.coeff i := by
  have h0 := (degreeNorm_pos hlam hv hi.le).ne'
  have h1 := (degreeNorm_pos hlam hv (i := i + 1) hi).ne'
  have h := sum_heine_mul (v := v) hlam hf
  rw [show degreeNorm (plucker lam v) S (i + 1) / degreeNorm (plucker lam v) S i * f.coeff i =
    degreeNorm (plucker lam v) S (i + 1) ^ 2 * f.coeff i / (degreeNorm (plucker lam v) S i *
      degreeNorm (plucker lam v) S (i + 1)) by field, ← h, sum_div]
  refine sum_congr rfl fun c _ => ?_
  rw [row_eq_heine]
  ring

/-- **The rows are orthonormal.** -/
theorem sum_row_mul_row (hi : i < S.card) (hj : j < S.card) :
    ∑ c ∈ S, row (normalized (plucker lam v) S) S i c * row (normalized (plucker lam v) S) S j c =
      if i = j then 1 else 0 := by
  wlog hij : i ≤ j generalizing i j
  · simpa only [mul_comm, eq_comm] using this hj hi (le_of_not_ge hij)
  have h := sum_row_mul_eval hlam hv hj (f := heine lam v S i)
    (degree_heine_le.trans (by exact_mod_cast hij))
  have h0 := (degreeNorm_pos hlam hv hi.le).ne'
  have h1 := (degreeNorm_pos hlam hv (i := i + 1) hi).ne'
  have h2 : ∑ c ∈ S, row (normalized (plucker lam v) S) S i c *
      row (normalized (plucker lam v) S) S j c =
        (∑ c ∈ S, row (normalized (plucker lam v) S) S j c *
          (v c * (heine lam v S i).eval (lam c))) / (degreeNorm (plucker lam v) S i *
            degreeNorm (plucker lam v) S (i + 1)) := by
    rw [sum_div]
    refine sum_congr rfl fun c _ => ?_
    rw [row_eq_heine (i := i)]
    ring
  rw [h2, h]
  split_ifs with e
  · subst e
    rw [coeff_heine]
    field
  · rw [coeff_eq_zero_of_degree_lt (degree_heine_le.trans_lt
      (by exact_mod_cast lt_of_le_of_ne hij e)), mul_zero, zero_div]

/-- The entries above the diagonal. -/
theorem jacobi_of_lt (hj : j < S.card) (hij : i < j) :
    jacobi lam (normalized (plucker lam v) S) S i j = if j = i + 1 then
      degreeNorm (plucker lam v) S i * degreeNorm (plucker lam v) S (i + 2) /
        degreeNorm (plucker lam v) S (i + 1) ^ 2 else 0 := by
  have hdeg : (X * heine lam v S i).degree ≤ ((i + 1 : ℕ) : WithBot ℕ) := by
    rw [degree_mul, degree_X, Nat.cast_add, Nat.cast_one, add_comm]
    exact add_le_add_left degree_heine_le 1
  have h := sum_row_mul_eval hlam hv hj (hdeg.trans (Nat.cast_le.2 hij))
  have h0 := (degreeNorm_pos hlam hv (hij.trans hj).le).ne'
  have h1 := (degreeNorm_pos hlam hv (i := i + 1) (hij.trans hj)).ne'
  have h2 : jacobi lam (normalized (plucker lam v) S) S i j =
      (∑ c ∈ S, row (normalized (plucker lam v) S) S j c *
        (v c * (X * heine lam v S i).eval (lam c))) / (degreeNorm (plucker lam v) S i *
          degreeNorm (plucker lam v) S (i + 1)) := by
    rw [jacobi, sum_div]
    refine sum_congr rfl fun c _ => ?_
    rw [row_eq_heine (i := i), eval_mul, eval_X]
    ring
  rw [h2, h]
  split_ifs with e
  · subst e
    rw [coeff_X_mul, coeff_heine]
    field
  · rw [coeff_eq_zero_of_degree_lt (hdeg.trans_lt (Nat.cast_lt.2 (lt_of_le_of_ne hij (Ne.symm e)))),
      mul_zero, zero_div]

/-- The entries next to the diagonal. -/
theorem jacobi_succ (hi : i + 1 < S.card) : jacobi lam (normalized (plucker lam v) S) S i (i + 1) =
    degreeNorm (plucker lam v) S i * degreeNorm (plucker lam v) S (i + 2) /
      degreeNorm (plucker lam v) S (i + 1) ^ 2 := by
  rw [jacobi_of_lt hlam hv hi (Nat.lt_succ_self i), if_pos rfl]

/-- The entries further from the diagonal are zero. -/
theorem jacobi_eq_zero (hj : j < S.card) (hij : i + 2 ≤ j) :
    jacobi lam (normalized (plucker lam v) S) S i j = 0 := by
  rw [jacobi_of_lt hlam hv hj (by omega), if_neg (by omega)]

end StatementNotions.KhovanovFlow
