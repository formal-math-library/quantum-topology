import Canon.Lemmas.QuantumAffine.Node
import Canon.QuantumGroup.QuantumAffineScreening

/-!
# The kernel of a screening operator

The screening operator `S_i` is a derivation, it kills monomials free of node `i` and the binomials
`Y_{i,a} (1 + A_{i,a q_i}⁻¹)`, hence every monomial with nonnegative exponents at `i` times the
matching product of the factors `1 + A_{i,a q_i}⁻¹`.

## Main statements

* `QuantumGroup.QuantumAffine.screeningOperator_mul`.
* `QuantumGroup.QuantumAffine.screeningOperator_binomials`.
-/

open AddMonoidAlgebra

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ) (i : I)

/-- The sum `∑ n_a S_{i,a}` of the symbols with the exponents of a rank-one monomial. -/
noncomputable def screeningSum : (Unit × ℂˣ →₀ ℤ) →+ ScreeningModule C q i :=
  Finsupp.liftAddHom fun x => zmultiplesHom _ (Submodule.Quotient.mk (Finsupp.single x.2 1))

/-- The value of `screeningSum` on one point. -/
theorem screeningSum_single (x : Unit × ℂˣ) (n : ℤ) :
    screeningSum C q i (Finsupp.single x n) =
      n • Submodule.Quotient.mk (Finsupp.single x.2 1) := by
  rw [screeningSum, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply]

/-- The value of the screening operator on a monomial. -/
theorem screeningOperator_single (m : I × ℂˣ →₀ ℤ) (c : ℤ) :
    screeningOperator C q i (single m c) =
      c • ((single m 1 : QCharacterRing I) • screeningSum C q i (nodeExponent i m)) := by
  rw [screeningOperator, LinearMap.comp_apply]
  change Finsupp.linearCombination ℤ _ (Finsupp.single m c) = _
  rw [Finsupp.linearCombination_single, screeningValue]
  congr 1
  suffices h : ∀ r : I × ℂˣ →₀ ℤ,
      (Submodule.Quotient.mk (r.sum fun x n =>
        if x.1 = i then Finsupp.single x.2 (single m n : QCharacterRing I) else 0) :
          ScreeningModule C q i) =
        (single m 1 : QCharacterRing I) • screeningSum C q i (nodeExponent i r) from h m
  intro r
  induction r using Finsupp.induction_linear with
  | zero => simp
  | add r s hr hs =>
    rw [Finsupp.sum_add_index' (fun x => by split_ifs <;> simp)
      (fun x a b => by split_ifs <;> simp [Finsupp.single_add]),
      Submodule.Quotient.mk_add, hr, hs, map_add, map_add, smul_add]
  | single x n =>
    rw [Finsupp.sum_single_index (by split_ifs <;> simp), nodeExponent_single]
    split_ifs with h
    · rw [screeningSum_single, smul_comm, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
        Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, mul_one]
      simp
    · simp

/-- The screening operator is a derivation. -/
theorem screeningOperator_mul (P Q : QCharacterRing I) :
    screeningOperator C q i (P * Q) =
      P • screeningOperator C q i Q + Q • screeningOperator C q i P := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add P P' hP hP' =>
    simp only [add_mul, map_add, hP, hP', add_smul, smul_add]
    abel
  | single m a =>
    induction Q using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add Q Q' hQ hQ' =>
      simp only [mul_add, map_add, hQ, hQ', add_smul, smul_add]
      abel
    | single m' b =>
      have hc : ∀ (r : I × ℂˣ →₀ ℤ) (c : ℤ) (X : ScreeningModule C q i),
          c • ((single r 1 : QCharacterRing I) • X) = (single r c : QCharacterRing I) • X :=
        fun r c X => by rw [← smul_assoc, smul_single, smul_eq_mul, mul_one]
      rw [single_mul_single, screeningOperator_single, screeningOperator_single,
        screeningOperator_single, map_add, map_add, hc, hc, hc, ← mul_smul, ← mul_smul,
        single_mul_single, single_mul_single, smul_add, add_comm, add_comm m' m, mul_comm b a]

/-- The exponent of `A_{i,c}` has the points `c q_i^{±1}` at node `i`. -/
theorem screeningSum_aExponent (a : ℂˣ) :
    screeningSum C q i (nodeExponent i (aExponent C q i (a * qPow C q i))) =
      Submodule.Quotient.mk (Finsupp.single a 1) +
        Submodule.Quotient.mk (Finsupp.single (a * qPow C q i ^ 2) 1) := by
  rw [aExponent, nodeExponent_rootExponent, rootExponent,
    show (Finset.univ : Finset Unit).erase () = ∅ from rfl, Finset.sum_empty, sub_zero, map_add,
    screeningSum_single, screeningSum_single, one_smul, one_smul, pow_one]
  simp [qPow, pow_two, mul_assoc]

/-- The screening operator kills `Y_{i,a} (1 + A_{i,a q_i}⁻¹)`. -/
theorem screeningOperator_binomial (a : ℂˣ) :
    screeningOperator C q i (single (Finsupp.single (i, a) 1) 1 *
      (1 + single (-aExponent C q i (a * qPow C q i)) 1)) = 0 := by
  have hrel : (Submodule.Quotient.mk (Finsupp.single (a * qPow C q i ^ 2) 1) :
      ScreeningModule C q i) = (single (aExponent C q i (a * qPow C q i)) 1 : QCharacterRing I) •
        Submodule.Quotient.mk (Finsupp.single a 1) := by
    rw [← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul, mul_one,
      Submodule.Quotient.eq]
    exact Submodule.subset_span ⟨a, rfl⟩
  rw [mul_add, mul_one, single_mul_single, map_add, screeningOperator_single,
    screeningOperator_single, map_add, map_add, map_neg, map_neg, screeningSum_aExponent, hrel,
    nodeExponent_single, if_pos rfl, screeningSum_single, one_smul, one_smul, one_mul, one_smul,
    neg_add, ← add_assoc, add_neg_cancel, zero_add, smul_neg, ← mul_smul, single_mul_single,
    one_mul, neg_add_cancel_right, add_neg_cancel]

/-- The screening operator kills a monomial with exponent `∑ single (i, a r) 1` at node `i` times
the product of the factors `1 + A_{i, a r q_i}⁻¹`. -/
theorem screeningOperator_binomials {ι : Type*} (s : Finset ι) (a : ι → ℂˣ) (m : I × ℂˣ →₀ ℤ)
    (hm : nodeExponent i m = ∑ r ∈ s, Finsupp.single ((), a r) 1) :
    screeningOperator C q i
      (single m 1 * ∏ r ∈ s, (1 + single (-aExponent C q i (a r * qPow C q i)) 1)) = 0 := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty =>
    rw [Finset.prod_empty, mul_one, screeningOperator_single, hm, Finset.sum_empty, map_zero,
      smul_zero, smul_zero]
  | insert r s hr ih =>
    rw [Finset.prod_insert hr,
      show (single m 1 : QCharacterRing I) =
        single (m - Finsupp.single (i, a r) 1) 1 * single (Finsupp.single (i, a r) 1) 1 by
        rw [single_mul_single, sub_add_cancel, one_mul],
      ← mul_assoc, mul_assoc (single (m - _) 1), mul_right_comm, screeningOperator_mul, ih,
      screeningOperator_binomial]
    · simp
    · rw [map_sub, hm, Finset.sum_insert hr, nodeExponent_single, if_pos rfl, add_sub_cancel_left]

end QuantumGroup.QuantumAffine
