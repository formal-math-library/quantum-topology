import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.BottSamelson.Cons
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.BottSamelson.Derivation

/-!
# The product rule of the divided powers on Bott–Samelson coordinates

The first-order operator times `e ^ (p)` is `(p + 1) e ^ (p + 1)`, by induction on the word with the
rules of `Cons`. The product rule follows over `ℤ`, and so over every ring.

## Main results

* `Canon.BottSamelson.dividedE_one_dividedE`, `Canon.BottSamelson.dividedE_mul_dividedE`.
-/

noncomputable section

open Finset MvPolynomial

namespace Canon.BottSamelson

variable {I : Type*} (C : GeneralizedCartanMatrix I) [DecidableEq I]
  {R : Type*} [CommRing R] {n : ℕ} (w : Fin n → I) (l : I → ℤ)

/-- On a monomial in the image of `e_j ^ (q)` the pairing with `i` has dropped by `q a i j`. -/
lemma pairing_of_mem_support_dividedE {i j : I} {q : ℕ} {Q : MvPolynomial (Fin n) R}
    {ν : I →₀ ℕ} (hQ : IsWeightedHomogeneous (letterWeight w) Q ν) {m : Fin n →₀ ℕ}
    (hm : m ∈ (dividedE C w l j q Q).support) :
    pairing C w l i m = DividedPresentation.stringWeight C l i ν - q * C.a i j := by
  rw [DividedPresentation.pairing_eq_stringWeight,
    isWeightedHomogeneous_dividedE C l hQ (mem_support_iff.1 hm),
    DividedPresentation.stringWeight, DividedPresentation.stringWeight,
    Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring),
    Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum_single_index (by simp)]
  ring

/-- The first-order operator of the first colour. -/
lemma dividedE_one_cons_self (i : I) (r : ℕ) {Q : MvPolynomial (Fin n) R} {z : ℤ}
    (hz : ∀ m ∈ Q.support, pairing C w l i m = z) :
    dividedE C (Fin.cons i w : Fin (n + 1) → I) l i 1 (X 0 ^ r * rename Fin.succ Q) =
      (z - r) • (X 0 ^ (r + 1) * rename Fin.succ Q) +
        X 0 ^ r * rename Fin.succ (dividedE C w l i 1 Q) := by
  rw [dividedE_cons_self C w l i 1 r hz, sum_range_succ, sum_range_one]
  simp

lemma dividedE_of_length_zero (w : Fin 0 → I) (j : I) (p : ℕ) :
    dividedE C w l j (p + 1) = (0 : Module.End R (MvPolynomial (Fin 0) R)) := by
  refine LinearMap.ext fun P => ?_
  obtain ⟨r, rfl⟩ := MvPolynomial.C_surjective (Fin 0) P
  simp [dividedE_apply, expAct_apply, expSubst, zpow_pivot_eq_rescale, precedingSum,
    PowerSeries.algebraMap_apply]

lemma choose_step (N : ℤ) (K q : ℕ) :
    Ring.choose N K * (N - K - q) + q * Ring.choose (N + 1) (K + 1) =
      (K + q + 1) * Ring.choose N (K + 1) := by
  have h : (N - K) * Ring.choose N K = (K + 1) * Ring.choose N (K + 1) := by
    have := Ring.choose_smul_choose N (n := K + 1) (k := K) (Nat.le_succ K)
    rw [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
      nsmul_eq_mul] at this
    push_cast at this
    linear_combination -this
  rw [Ring.choose_succ_succ]
  linear_combination h

/-- The first-order operator times `e ^ (p)`. -/
theorem dividedE_one_dividedE : ∀ {n : ℕ} (w : Fin n → I) (j : I) (p : ℕ)
    (P : MvPolynomial (Fin n) R),
    dividedE C w l j 1 (dividedE C w l j p P) = (p + 1) • dividedE C w l j (p + 1) P
  | 0, w, j, p, P => by simp [dividedE_of_length_zero]
  | n + 1, w, j, p, P => by
    obtain ⟨i, u, rfl⟩ : ∃ i u, Fin.cons i u = w := ⟨_, _, Fin.cons_self_tail w⟩
    have ih := dividedE_one_dividedE u j
    induction P using MvPolynomial.induction_on' with
    | add P P' hP hP' => simp only [map_add, hP, hP', smul_add]
    | monomial m c =>
      rw [← m.cons_tail, monomial_cons]
      set Q := monomial m.tail c with hQ
      by_cases hj : i = j
      · subst hj
        have hQν : IsWeightedHomogeneous (letterWeight u) Q
            (Finsupp.weight (letterWeight u) m.tail) :=
          isWeightedHomogeneous_monomial _ _ _ rfl
        have hz : ∀ m' ∈ Q.support, pairing C u l i m' = pairing C u l i m.tail := fun m' hm' => by
          rw [Finset.mem_singleton.1 (support_monomial_subset hm')]
        set z := pairing C u l i m.tail
        have hq : ∀ q, ∀ m' ∈ (dividedE C u l i q Q).support,
            pairing C u l i m' = z - 2 * q := fun q m' hm' => by
          rw [pairing_of_mem_support_dividedE C u l hQν hm', C.a_self,
            ← DividedPresentation.pairing_eq_stringWeight]
          ring
        rw [dividedE_cons_self C u l i p _ hz, dividedE_cons_self C u l i (p + 1) _ hz, map_sum,
          smul_sum]
        simp only [map_zsmul, dividedE_one_cons_self C u l i _ (hq _), ih, smul_add,
          mul_smul_comm, sum_add_distrib, ← natCast_zsmul, smul_smul]
        conv_rhs => rw [sum_range_succ']
        rw [sum_range_succ' (fun q => (Ring.choose (z - ↑(m 0) - ↑q) (p - q) *
          (z - 2 * ↑q - ↑(m 0 + (p - q)))) • (X 0 ^ (m 0 + (p - q) + 1) *
            rename Fin.succ (dividedE C u l i q Q))), add_right_comm]
        congr 1
        · conv_rhs => rw [sum_range_succ]
          conv_lhs => arg 2; rw [sum_range_succ]
          rw [← add_assoc, ← sum_add_distrib]
          congr 1
          · refine sum_congr rfl fun q hq => ?_
            have hq' := mem_range.1 hq
            obtain ⟨K, rfl⟩ : ∃ K, p = q + 1 + K := ⟨p - (q + 1), by omega⟩
            rw [show q + 1 + K - (q + 1) = K by omega, show q + 1 + K - q = K + 1 by omega,
              show q + 1 + K + 1 - (q + 1) = K + 1 by omega,
              show m 0 + K + 1 = m 0 + (K + 1) by omega, ← add_smul]
            congr 1
            have := choose_step (z - m 0 - (q + 1)) K (q + 1)
            rw [show z - (m 0 : ℤ) - (q + 1) + 1 = z - m 0 - q by ring] at this
            push_cast at this ⊢
            linear_combination this
          · simp
        · rw [Nat.sub_zero, Nat.sub_zero, Nat.cast_zero, mul_zero, sub_zero, sub_zero,
            show m 0 + p + 1 = m 0 + (p + 1) by omega]
          congr 1
          have := choose_step (z - m 0) p 0
          push_cast at this ⊢
          linear_combination this
      · rw [dividedE_cons_of_ne C u l i hj, dividedE_cons_of_ne C u l i hj,
          dividedE_cons_of_ne C u l i hj, ih, map_nsmul, mul_smul_comm]

/-- A linear identity between expressions in the divided powers that holds over `ℤ` holds over
every ring. -/
lemma linearMap_ext_int {f g : Module.End R (MvPolynomial (Fin n) R)}
    (h : ∀ m : Fin n →₀ ℕ, f (MvPolynomial.map (Int.castRingHom R) (monomial m 1)) =
      g (MvPolynomial.map (Int.castRingHom R) (monomial m 1))) : f = g := by
  refine (MvPolynomial.basisMonomials (Fin n) R).ext fun m => ?_
  simpa using h m

/-- The product rule of the divided powers. -/
theorem dividedE_mul_dividedE (j : I) (a b : ℕ) :
    dividedE (R := R) C w l j a * dividedE C w l j b =
      (a + b).choose a • dividedE C w l j (a + b) := by
  have key : ∀ P : MvPolynomial (Fin n) ℤ, dividedE C w l j a (dividedE C w l j b P) =
      (a + b).choose a • dividedE C w l j (a + b) P := by
    induction a with
    | zero => simp
    | succ a ih =>
      intro P
      refine smul_right_injective (MvPolynomial (Fin n) ℤ) (Nat.succ_ne_zero a) ?_
      simp only [Nat.succ_eq_add_one]
      rw [← dividedE_one_dividedE, ih, map_nsmul, dividedE_one_dividedE, smul_smul, smul_smul]
      congr 1
      · rw [mul_comm (a + 1), add_right_comm a 1 b, mul_comm _ (a + b + 1)]
        exact Nat.add_one_mul_choose_eq _ _
      · rw [add_right_comm]
  refine linearMap_ext_int fun m => ?_
  rw [Module.End.mul_apply, ← map_dividedE, ← map_dividedE, key, map_nsmul, LinearMap.smul_apply,
    ← map_dividedE]

end Canon.BottSamelson

end
