/-
The diagrams in the product of two Schur functions.
-/
import Canon.Lemmas.TopologicalVertex.LittlewoodRichardson
import Canon.Lemmas.SymmetricFunction.SchurBasis
import Mathlib.Algebra.Order.Rearrangement

/-!
# The diagrams in the product of two Schur functions

In the order of dominance the diagrams of a product `s_μ s_ν` lie below `μ + ν`, which occurs
once: the degree in the first `k` variables of an alternant is the sum of its first `k` exponents
and the degree of a product is the sum of the degrees.

## Main results

* `SkeinStructure.PlaneCurve.sum_rowLen_le_of_repr_schur_mul_ne_zero`
* `SkeinStructure.PlaneCurve.repr_schur_mul_eq_one`
-/

noncomputable section

open Finset MvPolynomial TopologicalVertex
open SymmetricFunction (schur schurBasis)

namespace SkeinStructure.PlaneCurve

variable {n : ℕ}

/-- The sum of the first `k` exponents. -/
def headSum (k : ℕ) (e : Fin n → ℕ) : ℕ := ∑ i : Fin n, (if (i : ℕ) < k then 1 else 0) * e i

/-- A polynomial with the degree in the first `k` variables marked by a new variable. -/
def markHead (k : ℕ) : MvPolynomial (Fin n) ℤ →+* Polynomial (MvPolynomial (Fin n) ℤ) :=
  eval₂Hom (Polynomial.C.comp C) fun i =>
    Polynomial.X ^ (if (i : ℕ) < k then 1 else 0) * Polynomial.C (X i)

/-- A marked monomial. -/
theorem markHead_monomial (k : ℕ) (e : Fin n →₀ ℕ) (r : ℤ) :
    markHead k (monomial e r) = Polynomial.C (monomial e r) * Polynomial.X ^ headSum k e := by
  rw [markHead, eval₂Hom_monomial, monomial_eq, map_mul,
    Finsupp.prod_fintype _ _ fun i => pow_zero _, Finsupp.prod_fintype _ _ fun i => pow_zero _,
    map_prod]
  simp only [mul_pow, ← pow_mul, prod_mul_distrib, ← map_pow, prod_pow_eq_pow_sum, headSum,
    RingHom.coe_comp, Function.comp_apply]
  ring

/-- The coefficients of a marked polynomial. -/
theorem coeff_coeff_markHead (k : ℕ) (f : MvPolynomial (Fin n) ℤ) (e : Fin n →₀ ℕ) (m : ℕ) :
    coeff e ((markHead k f).coeff m) = if headSum k e = m then coeff e f else 0 := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial d r =>
    rw [markHead_monomial, Polynomial.coeff_C_mul_X_pow, apply_ite (coeff e), coeff_monomial,
      coeff_zero]
    by_cases h : d = e
    · subst h
      simp [eq_comm]
    · simp [h]
  | add p q hp hq =>
    simp only [map_add, Polynomial.coeff_add, coeff_add, hp, hq]
    split_ifs <;> simp

/-- The first `k` exponents of a monomial present are bounded by the marked degree. -/
theorem headSum_le_natDegree {k : ℕ} {f : MvPolynomial (Fin n) ℤ} {e : Fin n →₀ ℕ}
    (h : coeff e f ≠ 0) : headSum k e ≤ (markHead k f).natDegree := by
  refine Polynomial.le_natDegree_of_ne_zero fun h0 => h ?_
  simpa [h0] using (coeff_coeff_markHead k f e (headSum k e)).symm

/-- Marking keeps a polynomial non-zero. -/
theorem markHead_ne_zero {k : ℕ} {f : MvPolynomial (Fin n) ℤ} (hf : f ≠ 0) :
    markHead k f ≠ 0 := by
  obtain ⟨e, he⟩ := MvPolynomial.ne_zero_iff.1 hf
  intro h0
  refine he ?_
  simpa [h0] using (coeff_coeff_markHead k f e (headSum k e)).symm

/-- The sums of the first `k` exponents add up. -/
theorem headSum_add (k : ℕ) (a b : Fin n → ℕ) :
    headSum k (a + b) = headSum k a + headSum k b := by
  simp [headSum, mul_add, sum_add_distrib]

/-- The exponents of an alternant are the sequence plus the staircase. -/
theorem betaSeq_eq_add (b : Fin n → ℕ) : betaSeq b = b + betaSeq fun _ => 0 := by
  funext i
  simp [betaSeq]

/-- A decreasing sequence has the largest sum of its first `k` terms. -/
theorem headSum_comp_le {k : ℕ} {f : Fin n → ℕ} (hf : Antitone f) (σ : Equiv.Perm (Fin n)) :
    headSum k (f ∘ σ) ≤ headSum k f := by
  refine Monovary.sum_mul_comp_perm_le_sum_mul (Antitone.monovary (fun i j hij => ?_) hf)
  have : (i : ℕ) ≤ j := hij
  split_ifs <;> omega

/-- The marked degree of an alternant. -/
theorem natDegree_markHead_alternantPoly (k : ℕ) {b : Fin n → ℕ} (hb : Antitone b) :
    (markHead k (alternantPoly ℤ b)).natDegree = headSum k (betaSeq b) := by
  refine le_antisymm ?_ ?_
  · rw [alternantPoly_eq_sum, map_sum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
    rw [C_mul_monomial, markHead_monomial]
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
      (headSum_comp_le (strictAnti_betaSeq hb).antitone σ)
  · refine headSum_le_natDegree (e := Finsupp.equivFunOnFinite.symm (betaSeq b)) ?_
    rw [coeff_alternantPoly_betaSeq hb hb, if_pos rfl]
    exact one_ne_zero

/-- The Schur polynomials of decreasing sequences are not zero. -/
theorem schurPoly_ne_zero {b : Fin n → ℕ} (hb : Antitone b) : schurPoly ℤ b ≠ 0 := by
  intro h0
  have h := schurPoly_mul_alternantPoly (C := ℤ) b
  rw [h0, zero_mul] at h
  have h1 := coeff_alternantPoly_betaSeq (C := ℤ) hb hb
  rw [← h, if_pos rfl, coeff_zero] at h1
  exact zero_ne_one h1

/-- The marked degree of a Schur polynomial. -/
theorem natDegree_markHead_schurPoly (k : ℕ) {b : Fin n → ℕ} (hb : Antitone b) :
    (markHead k (schurPoly ℤ b)).natDegree = headSum k b := by
  have h := congrArg (fun p => (markHead k p).natDegree) (schurPoly_mul_alternantPoly (C := ℤ) b)
  simp only [map_mul, natDegree_markHead_alternantPoly k hb] at h
  rw [Polynomial.natDegree_mul (markHead_ne_zero (schurPoly_ne_zero hb))
      (markHead_ne_zero alternantPoly_zero_ne_zero),
    natDegree_markHead_alternantPoly k antitone_const, betaSeq_eq_add b, headSum_add] at h
  exact Nat.add_right_cancel h

/-- The sums of the first `k` exponents determine the exponents. -/
theorem eq_of_forall_headSum_eq {a b : Fin n → ℕ} (h : ∀ k, headSum k a = headSum k b) :
    a = b := by
  funext i
  have hstep : ∀ c : Fin n → ℕ, headSum ((i : ℕ) + 1) c = headSum i c + c i := fun c => by
    simp only [headSum]
    rw [← Fintype.sum_ite_eq i c, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : i = j
    · subst hj
      simp
    · have : (j : ℕ) ≠ i := fun e => hj (Fin.ext e.symm)
      simp only [if_neg hj, add_zero]
      split_ifs <;> omega
  have h1 := h ((i : ℕ) + 1)
  rw [hstep, hstep, h i] at h1
  omega

/-- The coefficient of an alternant times a Schur polynomial at the sum of their leading
exponents. -/
theorem coeff_alternantPoly_mul_schurPoly {a b : Fin n → ℕ} (ha : Antitone a) (hb : Antitone b) :
    coeff (Finsupp.equivFunOnFinite.symm (betaSeq (a + b))) (alternantPoly ℤ a * schurPoly ℤ b) =
      coeff (Finsupp.equivFunOnFinite.symm b) (schurPoly ℤ b) := by
  classical
  have hsplit : betaSeq (a + b) = betaSeq a + b := by
    funext i
    simp only [betaSeq, Pi.add_apply]
    omega
  rw [alternantPoly_eq_sum, sum_mul, coeff_sum, Fintype.sum_eq_single 1]
  · rw [mul_assoc, coeff_C_mul, coeff_monomial_mul', if_pos, one_mul]
    · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul]
      refine congrArg (fun e => coeff e _) (Finsupp.ext fun i => ?_)
      simp [hsplit]
    · intro i
      simp [hsplit]
  · intro σ hσ
    rw [mul_assoc, coeff_C_mul, coeff_monomial_mul']
    split_ifs with hle
    · refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (of_not_not fun hne => hσ ?_))
      have key : betaSeq a ∘ σ = betaSeq a := eq_of_forall_headSum_eq fun k => by
        refine le_antisymm (headSum_comp_le (strictAnti_betaSeq ha).antitone σ) ?_
        have h := headSum_le_natDegree (k := k) hne
        rw [natDegree_markHead_schurPoly k hb] at h
        have e : betaSeq (a + b) = betaSeq a ∘ σ +
            ⇑(Finsupp.equivFunOnFinite.symm (betaSeq (a + b)) -
              Finsupp.equivFunOnFinite.symm (betaSeq a ∘ σ)) := by
          funext i
          have hi := hle i
          simp only [Finsupp.coe_equivFunOnFinite_symm] at hi
          simp only [Pi.add_apply, Finsupp.coe_tsub, Pi.sub_apply,
            Finsupp.coe_equivFunOnFinite_symm]
          omega
        rw [hsplit] at e h
        have e' := congrArg (headSum k) e
        rw [headSum_add, headSum_add] at e'
        omega
      exact Equiv.ext fun i => (strictAnti_betaSeq ha).injective (congrFun key i)
    · rw [mul_zero]

/-- A Schur polynomial has the coefficient `1` at its own exponents. -/
theorem coeff_schurPoly {b : Fin n → ℕ} (hb : Antitone b) :
    coeff (Finsupp.equivFunOnFinite.symm b) (schurPoly ℤ b) = 1 := by
  rw [← coeff_alternantPoly_mul_schurPoly antitone_const hb, mul_comm,
    schurPoly_mul_alternantPoly]
  have e : (fun _ : Fin n => 0) + b = b := zero_add b
  rw [e, coeff_alternantPoly_betaSeq hb hb, if_pos rfl]

/-- A structure constant as a coefficient in `n` variables. -/
theorem repr_schur_mul_eq_coeff {μ ν ρ : YoungDiagram} (hμ : μ.colLen 0 ≤ n)
    (hν : ν.colLen 0 ≤ n) (hρ : ρ.colLen 0 ≤ n) :
    (schurBasis ℤ).repr (schur ℤ μ * schur ℤ ν) ρ =
      coeff (Finsupp.equivFunOnFinite.symm (betaSeq fun i : Fin n => ρ.rowLen i))
        (alternantPoly ℤ (fun i : Fin n => μ.rowLen i) *
          schurPoly ℤ fun i : Fin n => ν.rowLen i) := by
  have hc : schur ℤ μ * schur ℤ ν =
      ((schurBasis ℤ).repr (schur ℤ μ * schur ℤ ν)).sum fun l r => r • schur ℤ l := by
    simpa [Finsupp.linearCombination_apply] using
      ((schurBasis ℤ).linearCombination_repr (schur ℤ μ * schur ℤ ν)).symm
  rw [coeff_eq_of_schur_mul ρ μ ν hρ hμ _ hc, toVariables_schur ν hν]

/-- The first `k` rows of a diagram. -/
theorem headSum_rowLen (μ : YoungDiagram) {k : ℕ} (hk : k ≤ n) :
    headSum k (fun i : Fin n => μ.rowLen i) = ∑ i ∈ range k, μ.rowLen i := by
  rw [headSum, Fin.sum_univ_eq_sum_range (fun i => (if i < k then 1 else 0) * μ.rowLen i),
    ← sum_range_add_sum_Ico _ hk,
    sum_eq_zero (s := Ico k n) fun i hi => by simp [not_lt.2 (mem_Ico.1 hi).1]]
  simpa using sum_congr rfl fun i hi => by simp [mem_range.1 hi]

/-- The diagrams of `s_μ s_ν` are below `μ + ν` in dominance. -/
theorem sum_rowLen_le_of_repr_schur_mul_ne_zero {μ ν ρ : YoungDiagram}
    (h : (schurBasis ℤ).repr (schur ℤ μ * schur ℤ ν) ρ ≠ 0) (k : ℕ) :
    ∑ i ∈ range k, ρ.rowLen i ≤ ∑ i ∈ range k, (μ.rowLen i + ν.rowLen i) := by
  set n := max (max (μ.colLen 0) (ν.colLen 0)) (max (ρ.colLen 0) k) with hn
  rw [repr_schur_mul_eq_coeff (n := n) (by omega) (by omega) (by omega)] at h
  have hanti : ∀ l : YoungDiagram, Antitone fun i : Fin n => l.rowLen i :=
    fun l i j hij => l.rowLen_anti _ _ hij
  have hle := headSum_le_natDegree (k := k) h
  rw [map_mul, Polynomial.natDegree_mul
      (markHead_ne_zero fun h0 => h (by rw [h0, zero_mul, coeff_zero]))
      (markHead_ne_zero (schurPoly_ne_zero (hanti ν))),
    natDegree_markHead_alternantPoly k (hanti μ), natDegree_markHead_schurPoly k (hanti ν),
    Finsupp.coe_equivFunOnFinite_symm, betaSeq_eq_add (fun i : Fin n => ρ.rowLen i), headSum_add,
    betaSeq_eq_add (fun i : Fin n => μ.rowLen i), headSum_add,
    headSum_rowLen _ (by omega), headSum_rowLen _ (by omega), headSum_rowLen _ (by omega)] at hle
  rw [sum_add_distrib]
  omega

/-- The diagram `μ + ν` occurs once in `s_μ s_ν`. -/
theorem repr_schur_mul_eq_one {μ ν ρ : YoungDiagram}
    (h : ∀ i, ρ.rowLen i = μ.rowLen i + ν.rowLen i) :
    (schurBasis ℤ).repr (schur ℤ μ * schur ℤ ν) ρ = 1 := by
  set n := max (max (μ.colLen 0) (ν.colLen 0)) (ρ.colLen 0) with hn
  rw [repr_schur_mul_eq_coeff (n := n) (by omega) (by omega) (by omega)]
  have e : (fun i : Fin n => ρ.rowLen i) =
      (fun i : Fin n => μ.rowLen i) + fun i : Fin n => ν.rowLen i := funext fun i => h i
  rw [e, coeff_alternantPoly_mul_schurPoly (fun i j hij => μ.rowLen_anti _ _ hij)
    (fun i j hij => ν.rowLen_anti _ _ hij), coeff_schurPoly fun i j hij => ν.rowLen_anti _ _ hij]

end SkeinStructure.PlaneCurve
