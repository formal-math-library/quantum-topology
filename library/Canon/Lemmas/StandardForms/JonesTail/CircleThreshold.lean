/-
The expansion of the sum over the multiplicities of one circle, with an explicit type.
-/
import Canon.Lemmas.ColoredJones.Tail.CentredStability

/-!
# The sum over the multiplicities of one circle, explicitly

The sum over the multiplicities of a circle with at most `m` ends, whose values and side values
are at most `R`, has an expansion of type `(M + 2 R + 1, 2 m R² + m R + 1)`, `M` being the least
multiplicity.

## Main results

* `StandardForms.JonesTail.hasExpansion_circle`.
-/

open Finset ColoredJones.Tail

open scoped LaurentSeries

namespace StandardForms.JonesTail

/-- A product of polynomials whose coefficients have no exponent below `-e i` has coefficients
without exponent below minus the sum of the `e i`. -/
theorem vanishBelow_coeff_prod {α : Type*} (s : Finset α) {P : α → Polynomial (LaurentSeries ℤ)}
    {e : α → ℤ} (h : ∀ i ∈ s, ∀ j, VanishBelow (-e i) ((P i).coeff j)) (j : ℕ) :
    VanishBelow (-∑ i ∈ s, e i) ((∏ i ∈ s, P i).coeff j) := by
  classical
  induction s using Finset.induction generalizing j with
  | empty =>
    rw [Finset.prod_empty, Polynomial.coeff_one]
    split
    · simpa using vanishBelow_one le_rfl
    · exact vanishBelow_zero _
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Polynomial.coeff_mul, neg_add]
    exact vanishBelow_sum fun x _ =>
      (h i (Finset.mem_insert_self i s) x.1).mul
        (ih (fun l hl => h l (Finset.mem_insert_of_mem hl)) x.2)

/-- The quotient `(q)_{N - a} / (q)_{N - a - d}` as a polynomial in `q ^ (N + 1)` with a bound on
the exponents in its coefficients. -/
theorem exists_bounded_qp_ratio (a d : ℕ) :
    ∃ P : Polynomial (LaurentSeries ℤ), P.natDegree ≤ d ∧
      (∀ j, VanishBelow (-((d * (a + d) : ℕ) : ℤ)) (P.coeff j)) ∧ ∀ N : ℕ, a + d ≤ N →
        qp (N - a) * qpInv (N - (a + d)) = P.eval (qPow ((N : ℤ) + 1)) := by
  refine ⟨∏ l ∈ range d, (1 - Polynomial.C (qPow (-((a : ℤ) + l + 1))) * Polynomial.X),
    ?_, fun j => ?_, fun N hN => ?_⟩
  · refine (Polynomial.natDegree_prod_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ 1 fun l _ => ?_).trans (by simp)
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
  · refine (vanishBelow_coeff_prod (range d) (e := fun _ => ((a + d : ℕ) : ℤ))
      (fun l hl j => ?_) j).mono (by simp)
    have hld : l < d := Finset.mem_range.1 hl
    rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul_X]
    refine VanishBelow.sub ?_ ?_
    · split
      · exact vanishBelow_one (by omega)
      · exact vanishBelow_zero _
    · split
      · exact vanishBelow_qPow (by omega)
      · exact vanishBelow_zero _
  · induction d with
    | zero => simpa using qp_mul_qpInv (N - a)
    | succ d ih =>
      obtain ⟨b, rfl⟩ : ∃ b, N = a + d + 1 + b := ⟨N - (a + d + 1), by omega⟩
      rw [Finset.prod_range_succ, Polynomial.eval_mul, ← ih (by omega),
        show a + d + 1 + b - (a + d) = b + 1 by omega,
        show a + d + 1 + b - (a + (d + 1)) = b by omega]
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      rw [← qPow_add, show -((a : ℤ) + d + 1) + (((a + d + 1 + b : ℕ) : ℤ) + 1) = (b : ℤ) + 1 by
        push_cast; ring]
      linear_combination qp (a + d + 1 + b - a) * qpInv_succ_sub b * (-1)

/-- **The sum over the multiplicities of one circle has an expansion of an explicit type.** -/
theorem hasExpansion_circle {ι : Type*} (s : Finset ι) (a d : ι → ℕ) (k M : ℕ) {R m : ℕ}
    (hm : s.card ≤ m) (hR : ∀ i ∈ s, a i ≤ R ∧ d i ≤ R) :
    HasExpansion k ((M + 2 * R + 1 : ℕ) : ℤ) ((2 * m * R ^ 2 + m * R + 1 : ℕ) : ℤ) fun n =>
      ∑ l ∈ Finset.Ico M (n + 1 - s.sup fun i => a i + d i),
        qPow ((l : ℤ) * ((∑ i ∈ s, d i + 1 : ℕ) : ℤ)) *
          ∏ i ∈ s, qp (n - (a i + l)) * qpInv (a i + l) * qpInv (n - (a i + d i + l)) := by
  choose P hdeg hcoeff hP using fun i => exists_bounded_qp_ratio (a i) (d i)
  set top := s.sup fun i => a i + d i
  set D := ∑ i ∈ s, d i
  have htop : top ≤ 2 * R := Finset.sup_le fun i hi => by have := hR i hi; omega
  have hD : D ≤ m * R := (Finset.sum_le_card_nsmul s d R fun i hi => (hR i hi).2).trans
    (by rw [smul_eq_mul]; exact Nat.mul_le_mul_right R hm)
  set Q : Polynomial (LaurentSeries ℤ) := ∏ i ∈ s, P i
  have hQ : Q.natDegree < D + 1 :=
    Nat.lt_succ_of_le ((Polynomial.natDegree_prod_le _ _).trans
      (Finset.sum_le_sum fun i _ => hdeg i))
  have hE : ∑ i ∈ s, d i * (a i + d i) ≤ 2 * m * R ^ 2 :=
    (Finset.sum_le_card_nsmul s _ (R * (2 * R)) fun i hi =>
      Nat.mul_le_mul (hR i hi).2 (by have := hR i hi; omega)).trans
      (by rw [smul_eq_mul]; exact (Nat.mul_le_mul_right _ hm).trans (le_of_eq (by ring)))
  have hb : ∀ j, VanishBelow (-((2 * m * R ^ 2 : ℕ) : ℤ)) (Q.coeff j) := fun j =>
    (vanishBelow_coeff_prod s (fun i _ => hcoeff i) j).mono (by
      have : ((∑ i ∈ s, d i * (a i + d i) : ℕ) : ℤ) ≤ ((2 * m * R ^ 2 : ℕ) : ℤ) := by
        exact_mod_cast hE
      push_cast at this ⊢
      linarith)
  set g : ℕ → LaurentSeries ℤ := fun l => ∏ i ∈ s, qpInv (a i + l)
  have hg : HasExpansion k 0 0 g := by
    have h := hasExpansion_prod (k := k) (t := 0) s (c := fun _ => 0)
      (F := fun i l => qpInv (l + a i)) fun i _ => (hasExpansion_qpInv k).shift_add (a i)
    simpa [g, add_comm] using h
  set U : ℕ → ℕ → LaurentSeries ℤ := fun c N => ∑ l ∈ range N, qPow (c * (l : ℤ)) * g l
  set T : ℤ := ((M + 2 * R + 1 : ℕ) : ℤ) with hTdef
  refine HasExpansion.congr (f := fun n => ∑ j ∈ range (D + 1),
    qPow (j * (n + 1)) * Q.coeff j * (U (D + 1 - j) (n - top + 1) + -U (D + 1 - j) M))
    (hasExpansion_sum _ fun j hj => ?_) fun n hn => ?_
  · have hjD := Finset.mem_range.1 hj
    have hU := hasExpansion_partialSum (c := D + 1 - j) (by omega) hg
    have h1 : HasExpansion k T 0 fun n => qPow (j * (n + 1)) := by
      simpa using hasExpansion_monomial (k := k) (t := T) (C := 0) j
        (b := 1) (vanishBelow_one (by
          have : (0 : ℤ) ≤ T * j := by positivity
          omega))
    have h2 : HasExpansion k T ((2 * m * R ^ 2 : ℕ) : ℤ) fun _ => Q.coeff j :=
      hasExpansion_const (hb j)
    have h3 : HasExpansion k T (0 + ((D + 1 - j : ℕ) : ℤ)) fun n => U (D + 1 - j) (n - top + 1) :=
      ((hU.shift_add 1).shift_sub le_rfl top).mono le_rfl (by omega) le_rfl
    have h4 : HasExpansion k T (0 + ((D + 1 - j : ℕ) : ℤ)) fun _ => -U (D + 1 - j) M :=
      hasExpansion_const ((hU.vanishBelow (n := M) (by omega)).neg)
    refine ((h1.mul h2).mul (h3.add h4)).mono le_rfl le_rfl ?_
    push_cast
    omega
  · have hMn : M ≤ n - top + 1 := by omega
    rw [show n + 1 - top = n - top + 1 by omega]
    have hUd : ∀ c, U c (n - top + 1) + -U c M =
        ∑ l ∈ Finset.Ico M (n - top + 1), qPow (c * (l : ℤ)) * g l := fun c => by
      rw [Finset.sum_Ico_eq_sub _ hMn, sub_eq_add_neg]
    simp only [hUd, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := Finset.mem_Ico.1 hl
    have hprod : ∏ i ∈ s, qp (n - (a i + l)) * qpInv (a i + l) * qpInv (n - (a i + d i + l)) =
        Q.eval (qPow (((n - l : ℕ) : ℤ) + 1)) * g l := by
      rw [Polynomial.eval_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i hi => ?_
      have : a i + d i ≤ top := Finset.le_sup (f := fun i => a i + d i) hi
      rw [← hP i (n - l) (by omega), show n - (a i + l) = n - l - a i by omega,
        show n - (a i + d i + l) = n - l - (a i + d i) by omega]
      ring
    rw [hprod, Polynomial.eval_eq_sum_range' hQ, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjD := Finset.mem_range.1 hj
    rw [qPow_pow]
    have e : qPow ((l : ℤ) * ((D + 1 : ℕ) : ℤ)) * qPow ((j : ℤ) * (((n - l : ℕ) : ℤ) + 1)) =
        qPow ((j : ℤ) * ((n : ℤ) + 1)) * qPow (((D + 1 - j : ℕ) : ℤ) * (l : ℤ)) := by
      rw [← qPow_add, ← qPow_add]
      congr 1
      push_cast [show j ≤ D + 1 by omega, show l ≤ n by omega]
      ring
    linear_combination (Q.coeff j * g l) * e

end StandardForms.JonesTail
