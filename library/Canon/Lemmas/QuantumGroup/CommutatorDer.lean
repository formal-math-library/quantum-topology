/-
The commutator of a monomial in the generators with an opposite generator.
-/
import Canon.Lemmas.QuantumGroup.RaiseAction

/-!
# Commutators of monomials: the twisted derivations of `f`

In a quantum group, the commutator of `E_i` with a monomial in the `F_j` (or of a monomial in
the `E_j` with `F_i`) is computed by the twisted derivations `r_i` and `_i r` of Lusztig's
algebra.  This file proves the statement in an abstract algebra: for elements `G_j`, `X`, `K`,
`K'` with `G_j X - X G_j = δ_ij (K - K') / (q_i - q_i⁻¹)`, `K G_j = q^(i·j) G_j K` and
`G_j K' = q^(i·j) K' G_j`, every noncommutative polynomial `P` in the `G_j` satisfies
`P X - X P = ((bar r_i bar) (P) K - K' (bar _i r bar) (P)) / (q_i - q_i⁻¹)`
(`QuantumGroup.LusztigFree.lift_mul_sub_mul_lift`).  On a monomial of weight `ν` the conjugates
by the bar involution are `q^(i·ν - i·i)` times `_i r` and `r_i`
(`derRightBar_word`, `derBar_word`).
-/

open FreeAlgebra

namespace QuantumGroup

namespace LusztigFree

variable {I : Type*} (C : CartanDatum I)

/-- `bar ∘ r_i ∘ bar` kills the unit. -/
theorem derRightBar_one (i : I) : derRightBar C i 1 = 0 := by
  rw [derRightBar_apply, map_one, derRight_one, map_zero]

/-- `bar ∘ _i r ∘ bar` kills the unit. -/
theorem derBar_one (i : I) : derBar C i 1 = 0 := by
  rw [derBar_apply, map_one, der_one, map_zero]

/-- On a monomial `w`, `bar ∘ r_i ∘ bar` is `q^(i·|w| - i·i)` times `_i r`. -/
theorem derRightBar_word (i : I) (w : List I) :
    derRightBar C i (word w) =
      ((RatFunc.X : RatFunc ℚ) ^
          (((weight w).sum fun l k => (k : ℤ) * C.pairing i l) - C.pairing i i)) •
        der C i (word w) := by
  classical
  induction w with
  | nil => rw [word_nil, derRightBar_one, der_one, smul_zero]
  | cons j w ih =>
    rw [derRightBar_word_cons, ih, word_cons, der_ι_mul, smul_add, smul_smul, mul_smul_comm,
      ← zpow_add₀ RatFunc.X_ne_zero, LusztigAlgebraB.sum_weight_cons]
    congr 1
    · by_cases hj : j = i
      · subst hj
        rw [if_pos rfl, if_pos rfl, add_sub_cancel_left]
      · rw [if_neg hj, if_neg hj, smul_zero]
    · congr 2
      ring

/-- On a monomial `w`, `bar ∘ _i r ∘ bar` is `q^(i·|w| - i·i)` times `r_i`. -/
theorem derBar_word (i : I) (w : List I) :
    derBar C i (word w) =
      ((RatFunc.X : RatFunc ℚ) ^
          (((weight w).sum fun l k => (k : ℤ) * C.pairing i l) - C.pairing i i)) •
        derRight C i (word w) := by
  classical
  induction w with
  | nil => rw [word_nil, derBar_one, derRight_one, smul_zero]
  | cons j w ih =>
    rw [derBar_word_cons, ih, word_cons, derRight_ι_mul, smul_add, mul_smul_comm, smul_smul,
      ← zpow_add₀ RatFunc.X_ne_zero, LusztigAlgebraB.sum_weight_cons]
    congr 1
    · by_cases hj : j = i
      · subst hj
        rw [if_pos rfl, if_pos rfl, twist_word, smul_smul, ← zpow_add₀ RatFunc.X_ne_zero]
        have h0 : C.pairing j j + ((weight w).sum fun l k => (k : ℤ) * C.pairing j l) -
            C.pairing j j + -((weight w).sum fun l k => (k : ℤ) * C.pairing j l) = 0 := by ring
        rw [h0, zpow_zero, one_smul]
      · rw [if_neg hj, if_neg hj, smul_zero]
    · congr 2
      ring

section Commutator

variable {A : Type*} [Ring A] [Algebra (RatFunc ℚ) A]

/-- If `K G_j = q^(i·j) G_j K` for all `j`, then `K` passes a monomial `w` in the `G_j` with
the factor `q^(i·|w|)`. -/
theorem mul_lift_word (G : I → A) (K : A) (i : I)
    (h2 : ∀ j, K * G j = ((RatFunc.X : RatFunc ℚ) ^ C.pairing i j) • (G j * K)) (w : List I) :
    K * FreeAlgebra.lift (RatFunc ℚ) G (word w) =
      ((RatFunc.X : RatFunc ℚ) ^ ((weight w).sum fun l k => (k : ℤ) * C.pairing i l)) •
        (FreeAlgebra.lift (RatFunc ℚ) G (word w) * K) := by
  induction w with
  | nil => simp [word_nil, weight_nil]
  | cons j w ih =>
    rw [word_cons, map_mul, lift_ι_apply, ← mul_assoc, h2, smul_mul_assoc, mul_assoc, ih,
      mul_smul_comm, smul_smul, ← mul_assoc, LusztigAlgebraB.sum_weight_cons,
      zpow_add₀ RatFunc.X_ne_zero]

/-- If `G_j K' = q^(i·j) K' G_j` for all `j`, then a monomial `w` in the `G_j` passes `K'` with
the factor `q^(i·|w|)`. -/
theorem lift_word_mul (G : I → A) (K' : A) (i : I)
    (h3 : ∀ j, G j * K' = ((RatFunc.X : RatFunc ℚ) ^ C.pairing i j) • (K' * G j)) (w : List I) :
    FreeAlgebra.lift (RatFunc ℚ) G (word w) * K' =
      ((RatFunc.X : RatFunc ℚ) ^ ((weight w).sum fun l k => (k : ℤ) * C.pairing i l)) •
        (K' * FreeAlgebra.lift (RatFunc ℚ) G (word w)) := by
  induction w with
  | nil => simp [word_nil, weight_nil]
  | cons j w ih =>
    rw [word_cons, map_mul, lift_ι_apply, mul_assoc, ih, mul_smul_comm, ← mul_assoc, h3,
      smul_mul_assoc, smul_smul, mul_assoc, LusztigAlgebraB.sum_weight_cons,
      zpow_add₀ RatFunc.X_ne_zero, mul_comm]

open Classical in
/-- The commutator of a noncommutative polynomial `P` in elements `G_j` with an element `X`
such that `G_j X - X G_j = δ_ij (K - K') / (q_i - q_i⁻¹)`, `K G_j = q^(i·j) G_j K` and
`G_j K' = q^(i·j) K' G_j`:
`P X - X P = ((bar r_i bar) (P) K - K' (bar _i r bar) (P)) / (q_i - q_i⁻¹)`. -/
theorem lift_mul_sub_mul_lift (G : I → A) (X K K' : A) (i : I)
    (h1 : ∀ j, G j * X - X * G j =
      if j = i then
        ((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ • (K - K')
      else 0)
    (h2 : ∀ j, K * G j = ((RatFunc.X : RatFunc ℚ) ^ C.pairing i j) • (G j * K))
    (h3 : ∀ j, G j * K' = ((RatFunc.X : RatFunc ℚ) ^ C.pairing i j) • (K' * G j))
    (P : FreeAlgebra (RatFunc ℚ) I) :
    FreeAlgebra.lift (RatFunc ℚ) G P * X - X * FreeAlgebra.lift (RatFunc ℚ) G P =
      ((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ •
        (FreeAlgebra.lift (RatFunc ℚ) G (derRightBar C i P) * K -
          K' * FreeAlgebra.lift (RatFunc ℚ) G (derBar C i P)) := by
  induction P using induction_word with
  | hw w =>
    induction w with
    | nil =>
      rw [word_nil, derRightBar_one, derBar_one, map_one, map_zero, one_mul, mul_one, sub_self,
        zero_mul, mul_zero, sub_self, smul_zero]
    | cons j w ih =>
      have hcomm : FreeAlgebra.lift (RatFunc ℚ) G (word (j :: w)) * X -
          X * FreeAlgebra.lift (RatFunc ℚ) G (word (j :: w)) =
          G j * (FreeAlgebra.lift (RatFunc ℚ) G (word w) * X -
            X * FreeAlgebra.lift (RatFunc ℚ) G (word w)) +
          (G j * X - X * G j) * FreeAlgebra.lift (RatFunc ℚ) G (word w) := by
        rw [word_cons, map_mul, lift_ι_apply]
        noncomm_ring
      rw [hcomm, ih, h1, derRightBar_word_cons, derBar_word_cons]
      simp only [map_add, map_smul, map_mul, lift_ι_apply]
      have h3' : ∀ Z : A, G j * (K' * Z) =
          ((RatFunc.X : RatFunc ℚ) ^ C.pairing i j) • (K' * (G j * Z)) := by
        intro Z
        rw [← mul_assoc, h3, smul_mul_assoc, mul_assoc]
      by_cases hj : j = i
      · subst hj
        rw [if_pos rfl, if_pos rfl, if_pos rfl, mul_smul_comm, smul_mul_assoc, ← smul_add]
        congr 1
        rw [sub_mul, mul_lift_word C G K j h2 w, mul_sub, add_mul, mul_add, h3', map_smul,
          smul_mul_assoc, mul_smul_comm, mul_assoc (G j)]
        abel
      · rw [if_neg hj, if_neg hj, if_neg hj, zero_mul, add_zero, map_zero, zero_add, zero_add,
          mul_smul_comm]
        congr 1
        rw [mul_sub, mul_smul_comm, h3', mul_assoc]
  | hadd x y hx hy =>
    rw [map_add, add_mul, mul_add, map_add, map_add, map_add, map_add, add_mul, mul_add,
      add_sub_add_comm, hx, hy, ← smul_add]
    congr 1
    abel
  | hsmul a x hx =>
    rw [map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub, hx, map_smul, map_smul, map_smul,
      map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_comm]

end Commutator

end LusztigFree

end QuantumGroup
