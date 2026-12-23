import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.BottSamelson.Basic

/-!
# The weight grading of the Bott–Samelson modules

The Bott–Samelson modules are graded by the colours of the coordinates.

## Main results

* `Canon.BottSamelson.weightedHomogeneousComponent_mem_bottSamelson`: weight components stay in.
-/

noncomputable section

open Finset MvPolynomial

namespace Canon.BottSamelson

variable {I : Type*} {n : ℕ}

lemma weight_cons_tail (w : Fin (n + 1) → I) (m : Fin (n + 1) →₀ ℕ) :
    Finsupp.weight (letterWeight w) m =
      m 0 • Finsupp.single (w 0) 1 + Finsupp.weight (letterWeight (Fin.tail w)) m.tail := by
  simp only [Finsupp.weight_apply, Finsupp.sum_fintype, zero_smul, implies_true,
    Fin.sum_univ_succ]
  rfl

variable {R : Type*} [CommRing R]

lemma coeff_component_coeffFirst (w : Fin (n + 1) → I) (ν : I →₀ ℕ) (a : ℕ)
    (P : MvPolynomial (Fin (n + 1)) R) (ν' : I →₀ ℕ) (h : a • Finsupp.single (w 0) 1 + ν' = ν) :
    coeffFirst a (weightedHomogeneousComponent (letterWeight w) ν P) =
      weightedHomogeneousComponent (letterWeight (Fin.tail w)) ν' (coeffFirst a P) := by
  classical
  ext m
  simp only [coeff_weightedHomogeneousComponent, coeff_coeffFirst, weight_cons_tail,
    Finsupp.cons_zero, Finsupp.tail_cons, ← h, add_right_inj]

lemma coeffFirst_component_eq_zero (w : Fin (n + 1) → I) (ν : I →₀ ℕ) (a : ℕ)
    (P : MvPolynomial (Fin (n + 1)) R)
    (h : ∀ ν', a • Finsupp.single (w 0) 1 + ν' ≠ ν) :
    coeffFirst a (weightedHomogeneousComponent (letterWeight w) ν P) = 0 := by
  classical
  ext m
  rw [coeff_coeffFirst, coeff_weightedHomogeneousComponent, weight_cons_tail, Finsupp.cons_zero,
    Finsupp.tail_cons, if_neg (h _), coeff_zero]

lemma coeff_neg_one_pow_mul (k : ℕ) (m : Fin n →₀ ℕ) (Q : MvPolynomial (Fin n) R) :
    coeff m ((-1) ^ k * Q) = (-1) ^ k * coeff m Q := by
  have : ((-1) ^ k : MvPolynomial (Fin n) R) = MvPolynomial.C ((-1) ^ k) := by simp
  rw [this, coeff_C_mul]

variable (C : GeneralizedCartanMatrix I) [DecidableEq I] (l : I → ℤ)

lemma coeff_dividedE_eq_component (w : Fin n → I) (j : I) (q : ℕ) (P : MvPolynomial (Fin n) R)
    (m : Fin n →₀ ℕ) (ν : I →₀ ℕ)
    (h : Finsupp.weight (letterWeight w) m = ν + q • Finsupp.single j 1) :
    coeff m (dividedE C w l j q P) =
      coeff m (dividedE C w l j q (weightedHomogeneousComponent (letterWeight w) ν P)) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add P P' hP hP' => simp only [map_add, coeff_add, hP, hP']
  | monomial m' c =>
    have hm' := isWeightedHomogeneous_monomial (letterWeight w) m' c rfl
    by_cases hν : Finsupp.weight (letterWeight w) m' = ν
    · rw [IsWeightedHomogeneous.weightedHomogeneousComponent_same (hν ▸ hm')]
    · rw [IsWeightedHomogeneous.weightedHomogeneousComponent_ne ν hm' (Ne.symm hν),
        map_zero, coeff_zero]
      by_contra hne
      have := isWeightedHomogeneous_dividedE C l (j := j) (p := q) hm' hne
      exact hν (add_right_cancel (this.symm.trans h))

lemma exists_weight_of_coeff_dividedE_ne_zero (w : Fin n → I) (j : I) (q : ℕ)
    (P : MvPolynomial (Fin n) R) {m : Fin n →₀ ℕ}
    (h : coeff m (dividedE C w l j q P) ≠ 0) :
    ∃ ν, Finsupp.weight (letterWeight w) m = ν + q • Finsupp.single j 1 := by
  induction P using MvPolynomial.induction_on' with
  | add P P' hP hP' =>
    rw [map_add, coeff_add] at h
    by_cases h1 : coeff m (dividedE C w l j q P) = 0
    · exact hP' (by simpa [h1] using h)
    · exact hP h1
  | monomial m' c =>
    exact ⟨_, isWeightedHomogeneous_dividedE C l (j := j) (p := q)
      (isWeightedHomogeneous_monomial (letterWeight w) m' c rfl) h⟩

lemma weight_shift_iff {ν ν' μ : I →₀ ℕ} {i : I} {a : ℕ} {d : ℤ} (hda : 0 ≤ d + a)
    (hwt : μ = ν' + (d + a).toNat • Finsupp.single i 1) :
    (∀ k, (μ k : ℤ) = ν k + d * Finsupp.single i (1 : ℤ) k) ↔
      a • Finsupp.single i 1 + ν' = ν := by
  subst hwt
  rw [Finsupp.ext_iff]
  refine forall_congr' fun k => ?_
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  split_ifs <;> omega

open scoped Classical in
/-- A term of the second chart of a weight component: that of the polynomial or zero. -/
lemma coeff_dividedE_component_eq (w : Fin (n + 1) → I) (ν : I →₀ ℕ)
    (P : MvPolynomial (Fin (n + 1)) R) (m : Fin n →₀ ℕ) {d : ℤ} {a : ℕ} (hda : 0 ≤ d + a) :
    coeff m (dividedE C (Fin.tail w) l (w 0) (d + a).toNat
        (coeffFirst a (weightedHomogeneousComponent (letterWeight w) ν P))) =
      if ∀ k, (Finsupp.weight (letterWeight (Fin.tail w)) m k : ℤ) =
          ν k + d * Finsupp.single (w 0) (1 : ℤ) k
      then coeff m (dividedE C (Fin.tail w) l (w 0) (d + a).toNat (coeffFirst a P)) else 0 := by
  split_ifs with hc
  · by_cases h : ∃ ν', Finsupp.weight (letterWeight (Fin.tail w)) m =
        ν' + (d + a).toNat • Finsupp.single (w 0) 1
    · obtain ⟨ν', hν'⟩ := h
      rw [coeff_component_coeffFirst w ν a P ν' ((weight_shift_iff hda hν').1 hc),
        ← coeff_dividedE_eq_component C l _ _ _ _ _ ν' hν']
    · have := fun Q : MvPolynomial (Fin n) R => not_imp_comm.1
        (exists_weight_of_coeff_dividedE_ne_zero C l (Fin.tail w) (w 0) (d + a).toNat Q) h
      rw [this, this]
  · by_contra hne
    by_cases h : ∃ ν', a • Finsupp.single (w 0) 1 + ν' = ν
    · obtain ⟨ν', hν'⟩ := h
      rw [coeff_component_coeffFirst w ν a P ν' hν'] at hne
      exact hc ((weight_shift_iff hda (isWeightedHomogeneous_dividedE C l
        (weightedHomogeneousComponent_isWeightedHomogeneous ν' _) hne)).2 hν')
    · rw [coeffFirst_component_eq_zero w ν a P (not_exists.1 h), map_zero, coeff_zero] at hne
      exact hne rfl

/-- Weight components stay in the Bott–Samelson module. -/
lemma weightedHomogeneousComponent_mem_bottSamelson : ∀ {n : ℕ} (w : Fin n → I)
    {P : MvPolynomial (Fin n) R}, P ∈ bottSamelson C l w → ∀ ν : I →₀ ℕ,
      weightedHomogeneousComponent (letterWeight w) ν P ∈ bottSamelson C l w
  | 0, _, _, _, _ => by simp
  | n + 1, w, P, hP, ν => by
    classical
    rw [mem_bottSamelson_succ] at hP ⊢
    refine ⟨fun a => ?_, ?_⟩
    · by_cases h : ∃ ν', a • Finsupp.single (w 0) 1 + ν' = ν
      · obtain ⟨ν', hν'⟩ := h
        rw [coeff_component_coeffFirst w ν a P ν' hν']
        exact weightedHomogeneousComponent_mem_bottSamelson _ (hP.1 a) ν'
      · rw [coeffFirst_component_eq_zero w ν a P (not_exists.1 h)]
        exact zero_mem _
    · rw [cech_eq_zero_iff]
      intro m d hd
      set P' := weightedHomogeneousComponent (letterWeight w) ν P with hP'
      set N := (finSuccEquiv R n P).natDegree + (finSuccEquiv R n P').natDegree + 1
      have hPd := (cech_eq_zero_iff C _ l).1 hP.2 m d hd
      rw [coeff_chart C _ l (N := N) (by omega), coeff_sum] at hPd ⊢
      have hterm := fun (a : ℕ) (hda : 0 ≤ d + (a : ℤ)) =>
        coeff_dividedE_component_eq C l w ν P m hda
      by_cases hc : ∀ k, (Finsupp.weight (letterWeight (Fin.tail w)) m k : ℤ) =
          ν k + d * Finsupp.single (w 0) (1 : ℤ) k
      · rw [← hPd]
        refine sum_congr rfl fun a _ => ?_
        by_cases hda : 0 ≤ d + (a : ℤ)
        · rw [if_pos hda, if_pos hda, coeff_neg_one_pow_mul, coeff_neg_one_pow_mul, hterm a hda,
            if_pos hc]
        · rw [if_neg hda, if_neg hda]
      · refine sum_eq_zero fun a _ => ?_
        by_cases hda : 0 ≤ d + (a : ℤ)
        · rw [if_pos hda, coeff_neg_one_pow_mul, hterm a hda, if_neg hc, mul_zero]
        · rw [if_neg hda, coeff_zero]

end Canon.BottSamelson

end
