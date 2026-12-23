import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.BottSamelson.Basic
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# The action on a word with one more letter in front

For the word `i w` with first coordinate `t`, the divided powers of another colour act
coefficientwise in `t`, and on a monomial of weight pairing `μ` the one of colour `i` is
`e ^ (p) (t ^ r Q) = ∑ choose (μ - r - m) (p - m) t ^ (r + p - m) e ^ (m) Q`.

## Main results

* `Canon.BottSamelson.dividedE_cons_of_ne`, `Canon.BottSamelson.dividedE_cons_self`: these rules.
* `Canon.BottSamelson.dropFirst_dividedE`: forgetting the first letter commutes with the action.
-/

noncomputable section

open Finset MvPolynomial

namespace Canon.BottSamelson

variable {I : Type*} (C : GeneralizedCartanMatrix I) [DecidableEq I]
  {R : Type*} [CommRing R] {n : ℕ} (w : Fin n → I) (l : I → ℤ) (i : I)

lemma precedingSum_cons_succ (j : I) (k : ℕ) :
    precedingSum (R := R) (Fin.cons i w : Fin (n + 1) → I) j (k + 1) =
      precedingSum (Fin.cons i w : Fin (n + 1) → I) j 1 +
        rename Fin.succ (precedingSum w j k) := by
  simp only [precedingSum, sum_filter, Fin.sum_univ_succ, map_sum, Fin.cons_zero, Fin.cons_succ,
    Fin.val_zero, Fin.val_succ, Nat.succ_pos', Nat.add_lt_add_iff_right, true_and]
  simp [apply_ite (rename (R := R) Fin.succ)]

lemma precedingSum_cons_one (j : I) :
    precedingSum (R := R) (Fin.cons i w : Fin (n + 1) → I) j 1 = if i = j then X 0 else 0 := by
  simpa using precedingSum_succ (R := R) (Fin.cons i w : Fin (n + 1) → I) j 0

/-- The coefficient of a power of the pivot is a binomial coefficient. -/
lemma zpow_pivot_eq_rescale {n : ℕ} (w : Fin n → I) (j : I) (k : ℕ) (z : ℤ) :
    (↑(pivot (R := R) w j k ^ z) : PowerSeries (MvPolynomial (Fin n) R)) =
      PowerSeries.rescale (precedingSum w j k)
        (PowerSeries.binomialSeries (MvPolynomial (Fin n) R) z) := by
  have h1 : PowerSeries.binomialSeries (MvPolynomial (Fin n) R) (1 : ℤ) = 1 + PowerSeries.X := by
    simpa using PowerSeries.binomialSeries_nat (R := ℤ) (A := MvPolynomial (Fin n) R) 1
  have hp : PowerSeries.rescale (precedingSum (R := R) w j k)
      (PowerSeries.binomialSeries (MvPolynomial (Fin n) R) (1 : ℤ)) =
        ↑(pivot (R := R) w j k) := by
    rw [h1, map_add, map_one, PowerSeries.rescale_X, mul_comm]
    rfl
  induction z with
  | zero => simp
  | succ z ih =>
    rw [zpow_add_one, Units.val_mul, ih, PowerSeries.binomialSeries_add, map_mul, hp]
  | pred z ih =>
    rw [← (pivot (R := R) w j k).isUnit.mul_left_inj]
    rw [← Units.val_mul, ← zpow_add_one, sub_add_cancel, ih, ← hp, ← map_mul,
      ← PowerSeries.binomialSeries_add, sub_add_cancel]

lemma coeff_zpow_pivot {n : ℕ} (w : Fin n → I) (j : I) (k : ℕ) (z : ℤ) (q : ℕ) :
    PowerSeries.coeff q (↑(pivot (R := R) w j k ^ z) : PowerSeries (MvPolynomial (Fin n) R)) =
      Ring.choose z q • precedingSum w j k ^ q := by
  simp [zpow_pivot_eq_rescale, mul_comm]

/-- A power of the pivot that `exp (c e_j)` acquires on passing the first coordinate. -/
def headPow (j : I) (z : ℤ) : PowerSeries (MvPolynomial (Fin (n + 1)) R) :=
  ((pivot (R := R) (Fin.cons i w : Fin (n + 1) → I) j 1 ^ z :
    (PowerSeries (MvPolynomial (Fin (n + 1)) R))ˣ) : PowerSeries (MvPolynomial (Fin (n + 1)) R))

lemma headPow_add (j : I) (a b : ℤ) :
    headPow (R := R) w i j (a + b) = headPow w i j a * headPow w i j b := by
  simp [headPow, zpow_add]

lemma coeff_headPow (j : I) (z : ℤ) (q : ℕ) :
    PowerSeries.coeff q (headPow (R := R) w i j z) =
      Ring.choose z q • (if i = j then X 0 else 0 : MvPolynomial (Fin (n + 1)) R) ^ q := by
  rw [headPow, coeff_zpow_pivot, precedingSum_cons_one]

/-- The variable `c` after `exp (c e_j)` has passed the first coordinate: `c / Z`. -/
def pushVar (j : I) : PowerSeries (MvPolynomial (Fin (n + 1)) R) :=
  PowerSeries.X * headPow w i j (-1)

lemma hasSubst_pushVar (j : I) : PowerSeries.HasSubst (pushVar (R := R) w i j) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [pushVar])

/-- A series in the inner coordinates read in the coordinates with the first letter, at `c / Z`. -/
def push (j : I) : PowerSeries (MvPolynomial (Fin n) R) →+*
    PowerSeries (MvPolynomial (Fin (n + 1)) R) :=
  (PowerSeries.substAlgHom (R := MvPolynomial (Fin (n + 1)) R)
    (hasSubst_pushVar w i j)).toRingHom.comp
   
    (PowerSeries.map (rename Fin.succ).toRingHom)

lemma push_apply (j : I) (f : PowerSeries (MvPolynomial (Fin n) R)) :
    push w i j f = (PowerSeries.map (rename Fin.succ).toRingHom f).subst (pushVar w i j) := by
  simp [push, PowerSeries.coe_substAlgHom]

lemma push_C (j : I) (P : MvPolynomial (Fin n) R) :
    push w i j (PowerSeries.C P) = PowerSeries.C (rename Fin.succ P) := by
  rw [push_apply, PowerSeries.map_C, PowerSeries.subst_C]
  rfl

lemma pivot_cons_succ (j : I) (k : ℕ) :
    pivot (R := R) (Fin.cons i w : Fin (n + 1) → I) j (k + 1) =
      pivot (Fin.cons i w : Fin (n + 1) → I) j 1 *
        Units.map (push w i j).toMonoidHom (pivot (R := R) w j k) := by
  refine Units.ext ?_
  have hX : push w i j (PowerSeries.X : PowerSeries (MvPolynomial (Fin n) R)) =
      pushVar w i j := by
    rw [push_apply, PowerSeries.map_X, PowerSeries.subst_X (hasSubst_pushVar w i j)]
  set u := pivot (R := R) (Fin.cons i w : Fin (n + 1) → I) j 1 with hu
  have : (u : PowerSeries (MvPolynomial (Fin (n + 1)) R)) * push w i j
      (1 + PowerSeries.X * PowerSeries.C (precedingSum w j k)) =
      1 + PowerSeries.X * PowerSeries.C
        (precedingSum (Fin.cons i w : Fin (n + 1) → I) j (k + 1)) := by
    have hv : headPow (R := R) w i j (-1) = ↑u⁻¹ := by rw [headPow, zpow_neg_one]
    rw [map_add, map_one, map_mul, hX, push_C, pushVar, hv, mul_add, mul_one,
      precedingSum_cons_succ, map_add, mul_add, mul_assoc, mul_left_comm _ PowerSeries.X,
      Units.mul_inv_cancel_left, ← add_assoc]
    rfl
  exact this.symm

lemma scale_cons_succ (j : I) (k : Fin n) :
    scale (R := R) C (Fin.cons i w : Fin (n + 1) → I) j k.succ =
      pivot (Fin.cons i w : Fin (n + 1) → I) j 1 ^ (-C.a j (w k)) *
        Units.map (push w i j).toMonoidHom (scale (R := R) C w j k) := by
  rw [scale, scale, Fin.val_succ, Fin.cons_succ, pivot_cons_succ w i j k,
    pivot_cons_succ w i j ((k : ℕ) + 1), map_mul, map_zpow, mul_zpow, mul_assoc]
  congr 2
  split_ifs
  · rw [map_mul, map_inv, ← div_eq_mul_inv, ← div_eq_mul_inv, mul_div_mul_left_eq_div]
  · simp

lemma scale_cons_zero (j : I) :
    ((scale (R := R) C (Fin.cons i w : Fin (n + 1) → I) j 0 :
      (PowerSeries (MvPolynomial (Fin (n + 1)) R))ˣ) :
        PowerSeries (MvPolynomial (Fin (n + 1)) R)) = headPow w i j (-1) := by
  have h0 : pivot (R := R) (Fin.cons i w : Fin (n + 1) → I) j 0 = 1 :=
    Units.ext (by simp [pivot])
  simp only [scale, Fin.val_zero, h0, one_zpow, one_mul, Fin.cons_zero, zero_add]
  split_ifs with h
  · simp [headPow]
  · rw [headPow, zpow_pivot_eq_rescale, precedingSum_cons_one, if_neg h]
    simp

lemma expSubst_cons_monomial (j : I) (m : Fin n →₀ ℕ) :
    expSubst C (Fin.cons i w : Fin (n + 1) → I) j (rename Fin.succ (monomial m (1 : R))) =
      headPow w i j (pairing C w 0 j m) *
        push w i j (expSubst C w j (monomial m (1 : R))) := by
  induction m using Finsupp.induction with
  | zero => simp [headPow]
  | single_add k e m hkm he ih =>
    have hk : expSubst C (Fin.cons i w : Fin (n + 1) → I) j (X k.succ : MvPolynomial _ R) =
        headPow w i j (-C.a j (w k)) *
          push w i j (expSubst C w j (X k : MvPolynomial (Fin n) R)) := by
      simp only [expSubst, aeval_X, scale_cons_succ, Units.val_mul, map_mul, push_C, rename_X,
        Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, headPow]
      ring
    have hp : pairing C w 0 j (Finsupp.single k e + m) =
        -C.a j (w k) * e + pairing C w 0 j m := by
      have := pairing_add C w 0 0 j (Finsupp.single k e) m
      rw [add_zero] at this
      rw [this]
      congr 1
      simp [pairing, Finsupp.single_apply, mul_comm]
    have he : headPow (R := R) w i j (-C.a j (w k) * e) = headPow w i j (-C.a j (w k)) ^ e := by
      simp [headPow, zpow_mul]
    rw [monomial_single_add, map_mul, map_mul, map_pow, rename_X, map_pow, hk, ih, hp,
      headPow_add, he, map_mul, map_mul, map_pow, map_pow]
    ring

/-- The action of `exp (c e_j)` on a monomial of a word with one more letter in front. -/
lemma expAct_cons_monomial (j : I) (r : ℕ) (m : Fin n →₀ ℕ) :
    expAct C (Fin.cons i w : Fin (n + 1) → I) l j
        (X 0 ^ r * rename Fin.succ (monomial m (1 : R))) =
      PowerSeries.C (X 0 ^ r) *
        (headPow w i j (pairing C w l j m - r) *
          push w i j (expAct C w l j (monomial m (1 : R)))) := by
  have hm : pairing C w l j m - r = l j + (-1 : ℤ) * r + pairing C w 0 j m := by
    simp [pairing]; ring
  have hr : headPow (R := R) w i j ((-1 : ℤ) * r) = headPow w i j (-1) ^ r := by
    rw [headPow, headPow, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
  rw [expAct_apply, expAct_apply, map_mul, map_pow, expSubst_cons_monomial, hm, headPow_add,
    headPow_add, hr, pivot_cons_succ, mul_zpow, map_mul, map_pow, ← map_zpow, Units.val_mul,
    Units.coe_map]
  simp only [expSubst, aeval_X, scale_cons_zero, mul_pow, headPow, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_coe]
  ring

lemma coeff_headPow_mul_push (j : I) (z : ℤ) (f : PowerSeries (MvPolynomial (Fin n) R))
    (p : ℕ) : PowerSeries.coeff p (headPow w i j z * push w i j f) =
      ∑ q ∈ range (p + 1), rename Fin.succ (PowerSeries.coeff q f) *
        Ring.choose (z - q) (p - q) •
          (if i = j then X 0 else 0 : MvPolynomial (Fin (n + 1)) R) ^ (p - q) := by
  have hb : ∀ s ≤ p, PowerSeries.coeff s (push w i j f) = ∑ q ∈ range (p + 1),
      rename Fin.succ (PowerSeries.coeff q f) * PowerSeries.coeff s (pushVar w i j ^ q) := by
    intro s hs
    rw [push_apply, PowerSeries.coeff_subst' (hasSubst_pushVar w i j)]
    rw [finsum_eq_sum_of_support_subset _ (s := range (p + 1))]
    · simp
    · intro q hq
      simp only [Function.mem_support] at hq
      rw [coe_range, Set.mem_Iio]
      by_contra h
      refine hq ?_
      rw [pushVar, mul_pow, PowerSeries.coeff_X_pow_mul', if_neg (by omega), smul_zero]
  rw [PowerSeries.coeff_mul, sum_congr rfl fun ab hab => by
    rw [hb ab.2 (by have := mem_antidiagonal.1 hab; omega), mul_sum], sum_comm]
  refine sum_congr rfl fun q hq => ?_
  simp only [mul_left_comm _ (rename Fin.succ (PowerSeries.coeff q f)), ← mul_sum,
    ← PowerSeries.coeff_mul]
  congr 1
  have hpow : headPow (R := R) w i j (-1) ^ q = headPow w i j (-(q : ℤ)) := by
    rw [headPow, headPow, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, neg_one_mul]
  rw [pushVar, mul_pow, hpow, mul_left_comm, ← headPow_add, PowerSeries.coeff_X_pow_mul',
    if_pos (by have := mem_range.1 hq; omega), coeff_headPow, ← sub_eq_add_neg]

/-- The divided powers of a colour other than the first act coefficientwise. -/
lemma dividedE_cons_of_ne {j : I} (h : i ≠ j) (p r : ℕ) (Q : MvPolynomial (Fin n) R) :
    dividedE C (Fin.cons i w : Fin (n + 1) → I) l j p (X 0 ^ r * rename Fin.succ Q) =
      X 0 ^ r * rename Fin.succ (dividedE C w l j p Q) := by
  induction Q using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [show monomial m c = c • monomial m (1 : R) by rw [smul_monomial, smul_eq_mul, mul_one]]
    simp only [map_smul, mul_smul_comm]
    congr 1
    rw [dividedE_apply, expAct_cons_monomial, PowerSeries.coeff_C_mul, coeff_headPow_mul_push,
      sum_eq_single p]
    · simp [dividedE_apply]
    · intro q hq hqp
      have : p - q ≠ 0 := by have := mem_range.1 hq; omega
      simp [h, zero_pow this]
    · simp
  | add P P' hP hP' => simp only [map_add, mul_add, hP, hP']

/-- The divided powers of the first colour, on inner polynomials of weight pairing `z`. -/
lemma dividedE_cons_self (p r : ℕ) {Q : MvPolynomial (Fin n) R} {z : ℤ}
    (hz : ∀ m ∈ Q.support, pairing C w l i m = z) :
    dividedE C (Fin.cons i w : Fin (n + 1) → I) l i p (X 0 ^ r * rename Fin.succ Q) =
      ∑ q ∈ range (p + 1), Ring.choose (z - r - q) (p - q) •
        (X 0 ^ (r + (p - q)) * rename Fin.succ (dividedE C w l i q Q)) := by
  rw [Q.as_sum]
  simp only [map_sum, mul_sum, smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  rw [show monomial m (coeff m Q) = coeff m Q • monomial m (1 : R) by
    rw [smul_monomial, smul_eq_mul, mul_one]]
  simp only [map_smul, mul_smul_comm, smul_comm _ (coeff m Q), ← smul_sum]
  congr 1
  rw [dividedE_apply, expAct_cons_monomial, PowerSeries.coeff_C_mul, coeff_headPow_mul_push,
    mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [hz m hm, if_pos rfl, dividedE_apply, pow_add]
  simp only [mul_smul_comm]
  congr 1
  ring

lemma dropFirst_X_zero_pow_mul (r : ℕ) (Q : MvPolynomial (Fin n) R) :
    dropFirst (X 0 ^ r * rename Fin.succ Q) = if r = 0 then Q else 0 := by
  have h : dropFirst (rename Fin.succ Q) = Q := by
    rw [dropFirst, aeval_rename]
    exact aeval_X_left_apply Q
  rw [map_mul, map_pow, h]
  split_ifs with hr <;> simp [dropFirst, hr]

lemma monomial_cons (r : ℕ) (m : Fin n →₀ ℕ) (c : R) :
    monomial (m.cons r) c = X 0 ^ r * rename Fin.succ (monomial m c) := by
  refine coeffFirst_ext fun a => ?_
  rw [coeffFirst_apply, coeffFirst_apply, map_mul, map_pow, finSuccEquiv_X_zero]
  have h : finSuccEquiv R n (rename Fin.succ (monomial m c)) = Polynomial.C (monomial m c) :=
    congrArg (fun f : MvPolynomial (Fin n) R →ₐ[R] Polynomial (MvPolynomial (Fin n) R) =>
      f (monomial m c)) (algHom_ext (f := (finSuccEquiv R n).toAlgHom.comp (rename Fin.succ))
        (g := Polynomial.CAlgHom) fun k => by simp [finSuccEquiv_X_succ])
  rw [h, mul_comm, Polynomial.coeff_C_mul_X_pow]
  ext m'
  rw [finSuccEquiv_coeff_coeff, coeff_monomial]
  split_ifs with h1 h2 h2
  · have := congrArg Finsupp.tail h1
    simp only [Finsupp.tail_cons] at this
    simp [this]
  · exact absurd (congrArg (fun f => f 0) h1).symm (by simpa using h2)
  · subst h2
    rw [coeff_monomial, if_neg (fun h3 => h1 (by rw [h3]))]
  · simp

/-- Forgetting the first letter commutes with the action. -/
lemma dropFirst_dividedE (j : I) (p : ℕ) (P : MvPolynomial (Fin (n + 1)) R) :
    dropFirst (dividedE C (Fin.cons i w : Fin (n + 1) → I) l j p P) =
      dividedE C w l j p (dropFirst P) := by
  induction P using MvPolynomial.induction_on' with
  | add P P' hP hP' => simp only [map_add, hP, hP']
  | monomial m c =>
    rw [← Finsupp.cons_tail m, monomial_cons, dropFirst_X_zero_pow_mul]
    by_cases hj : i = j
    · subst hj
      rw [dividedE_cons_self C w l i p _ (z := pairing C w l i m.tail) fun m' hm' => by
        rw [Finset.mem_singleton.1 (support_monomial_subset hm')]]
      simp only [map_sum, map_zsmul, dropFirst_X_zero_pow_mul]
      rw [sum_eq_single p]
      · split_ifs <;> simp_all
      · intro q hq hqp
        rw [if_neg (by have := mem_range.1 hq; omega), smul_zero]
      · simp
    · rw [dividedE_cons_of_ne C w l i hj, dropFirst_X_zero_pow_mul]
      split_ifs <;> simp

end Canon.BottSamelson

end
