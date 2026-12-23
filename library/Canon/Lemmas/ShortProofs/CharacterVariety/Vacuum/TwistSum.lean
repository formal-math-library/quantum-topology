/-
A q-binomial sum behind the Drinfeld element of U_q(sl₂) at a root of unity.
-/
import Canon.Lemmas.Tilting.RankOneWeights
import Canon.QuantumGroup.LusztigRepQuasiR

/-!
# A q-binomial sum

Let `z` be a unit and `P t = ∏ i < t, (z q^(2i) - 1)`.  If `P (N + 1) = 0` then
`z ^ x = ∑ t ≤ N, [x choose t] q^(t(1 - x)) P t` for every integer `x`.  With it the two series
`∑ A n (x) E^(n) F^(n)` and `∑ A m (-x) F^(m) E^(m)` of the Drinfeld element, whose coefficient is
`A n (x) = {n} q^(n(n + 1 - x) - n(n-1)/2)`, differ on weight `x` by the factor `q^(2x)` when `q`
has finite order.

* `ShortProofs.CharacterVariety.Vacuum.sum_drinfeldCoeff_smul`: the comparison.
-/

open QuantumGroup Finset

noncomputable section

namespace ShortProofs.CharacterVariety.Vacuum

variable {R : Type*} [CommRing R] (q : Rˣ)

theorem val_zpow_mul (a b : ℤ) :
    ((q ^ a : Rˣ) : R) * ((q ^ b : Rˣ) : R) = ((q ^ (a + b) : Rˣ) : R) := by
  rw [← Units.val_mul, ← zpow_add]

/-- The coefficient `{n} q^(n(n + 1 - x) - n(n-1)/2)` of the Drinfeld element on weight `x`. -/
def drinfeldCoeff (x : ℤ) (n : ℕ) : R :=
  curlyQFactorial q n * ((q ^ ((n : ℤ) * (n + 1 - x) - n.choose 2) : Rˣ) : R)

theorem drinfeldCoeff_succ (x : ℤ) (n : ℕ) :
    drinfeldCoeff q x (n + 1) = drinfeldCoeff q x n *
      (((q ^ (2 * (n : ℤ) + 3 - x) : Rˣ) : R) - ((q ^ (1 - x) : Rˣ) : R)) := by
  rw [drinfeldCoeff, drinfeldCoeff, curlyQFactorial, prod_range_succ, curlyQFactorial,
    Nat.choose_succ_succ', Nat.choose_one_right, ← zpow_natCast, ← zpow_neg, mul_assoc, mul_assoc]
  congr 1
  rw [sub_mul (α := R), mul_sub (α := R), val_zpow_mul, val_zpow_mul, val_zpow_mul, val_zpow_mul]
  congr 1 <;> congr 2 <;> push_cast <;> ring

theorem drinfeldCoeff_neg (x : ℤ) (n : ℕ) :
    drinfeldCoeff q (-x) n = drinfeldCoeff q x n * ((q ^ (2 * (n : ℤ) * x) : Rˣ) : R) := by
  rw [drinfeldCoeff, drinfeldCoeff, mul_assoc, val_zpow_mul]
  congr 3
  ring

theorem drinfeldCoeff_add (x : ℤ) (m t : ℕ) :
    drinfeldCoeff q x (m + t) = drinfeldCoeff q x m * ((q ^ ((t : ℤ) * (1 - x)) : Rˣ) : R) *
      ∏ i ∈ range t, (((q ^ (2 * (m : ℤ) + 2) : Rˣ) : R) * ((q ^ (2 * (i : ℤ)) : Rˣ) : R) - 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 : ((q ^ (((t + 1 : ℕ) : ℤ) * (1 - x)) : Rˣ) : R) =
        ((q ^ ((t : ℤ) * (1 - x)) : Rˣ) : R) * ((q ^ (1 - x) : Rˣ) : R) := by
      rw [val_zpow_mul]; congr 2; push_cast; ring
    have h2 : ((q ^ (2 * ((m + t : ℕ) : ℤ) + 3 - x) : Rˣ) : R) =
        ((q ^ (2 * (m : ℤ) + 2) : Rˣ) : R) * ((q ^ (2 * (t : ℤ)) : Rˣ) : R) *
          ((q ^ (1 - x) : Rˣ) : R) := by
      rw [val_zpow_mul, val_zpow_mul]; congr 2; push_cast; ring
    rw [← add_assoc, drinfeldCoeff_succ, ih, prod_range_succ, h1, h2]
    ring

/-- `z ^ x = ∑ t, [x choose t] q^(t(1 - x)) P t` when the last product vanishes. -/
theorem sum_qBinomialInt_mul_prod (z : Rˣ) (N : ℕ)
    (hN : ∏ i ∈ range (N + 1), ((z : R) * ((q ^ (2 * (i : ℤ)) : Rˣ) : R) - 1) = 0) (x : ℤ) :
    ∑ t ∈ range (N + 1), qBinomialInt q x t * ((q ^ ((t : ℤ) * (1 - x)) : Rˣ) : R) *
      ∏ i ∈ range t, ((z : R) * ((q ^ (2 * (i : ℤ)) : Rˣ) : R) - 1) = ((z ^ x : Rˣ) : R) := by
  set P : ℕ → R := fun t => ∏ i ∈ range t, ((z : R) * ((q ^ (2 * (i : ℤ)) : Rˣ) : R) - 1)
  set f : ℤ → R := fun x => ∑ t ∈ range (N + 1),
    qBinomialInt q x t * ((q ^ ((t : ℤ) * (1 - x)) : Rˣ) : R) * P t
  suffices h : f x = ((z ^ x : Rˣ) : R) from h
  have hstep : ∀ x, f (x + 1) = (z : R) * f x := fun x => by
    set a : ℕ → R := fun t => qBinomialInt q x t * ((q ^ (-(t : ℤ) * (1 + x)) : Rˣ) : R)
    have hP : ∀ t, (z : R) * (qBinomialInt q x t * ((q ^ ((t : ℤ) * (1 - x)) : Rˣ) : R) * P t) =
        a t * P (t + 1) + a t * P t := fun t => by
      have : ((q ^ ((t : ℤ) * (1 - x)) : Rˣ) : R) = ((q ^ (-(t : ℤ) * (1 + x)) : Rˣ) : R) *
          ((q ^ (2 * (t : ℤ)) : Rˣ) : R) := by
        rw [val_zpow_mul]; congr 2; ring
      simp only [a, P, prod_range_succ, this]
      ring
    have hH : ∀ t : ℕ, qBinomialInt q (x + 1) (t + 1) *
        ((q ^ (((t + 1 : ℕ) : ℤ) * (1 - (x + 1))) : Rˣ) : R) = a (t + 1) + a t := fun t => by
      simp only [a]
      rw [qBinomialInt_succ_succ, add_mul, mul_comm _ (qBinomialInt q x (t + 1)),
        mul_comm _ (qBinomialInt q x t), mul_assoc, mul_assoc, val_zpow_mul, val_zpow_mul]
      congr 2 <;> congr 2 <;> push_cast <;> ring
    simp only [f, mul_sum, hP]
    rw [sum_add_distrib, sum_range_succ (fun t => a t * P (t + 1)), show P (N + 1) = 0 from hN,
      mul_zero, add_zero, sum_range_succ' _ N, sum_range_succ' _ N]
    simp only [hH, add_mul, sum_add_distrib, qBinomialInt_zero_right, a, CharP.cast_eq_zero,
      zero_mul, neg_zero, zpow_zero, Units.val_one, one_mul]
    ring
  induction x using Int.induction_on with
  | zero =>
    simp only [f, sum_range_succ' _ N, ← Nat.cast_zero (R := ℤ), qBinomialInt_natCast]
    simp [P, qBinomial_zero_succ]
  | succ i ih => rw [hstep, ih, zpow_add_one, Units.val_mul, mul_comm]
  | pred i ih =>
    have h := hstep (-(i : ℤ) - 1)
    rw [sub_add_cancel, ih] at h
    rw [zpow_sub_one, Units.val_mul, h, mul_comm (z : R), mul_assoc, Units.mul_inv, mul_one]

variable {ℓ : ℕ} (hq : q ^ ℓ = 1)
include hq

theorem curlyQFactorial_eq_zero (hℓ : 0 < ℓ) {n : ℕ} (hn : ℓ ≤ n) : curlyQFactorial q n = 0 := by
  refine prod_eq_zero (i := ℓ - 1) (mem_range.2 (by omega)) ?_
  rw [Nat.sub_add_cancel hℓ, hq, inv_one, sub_self]

/-- The coefficient of `F^(m) E^(m)` in the series `∑ A n (x) E^(n) F^(n)` at weight `x`. -/
theorem sum_drinfeldCoeff_mul (x : ℤ) {m : ℕ} (hm : m < ℓ) :
    ∑ t ∈ range (ℓ - m), drinfeldCoeff q x (m + t) * qBinomialInt q x t =
      ((q ^ (2 * x) : Rˣ) : R) * drinfeldCoeff q (-x) m := by
  obtain ⟨N, hN⟩ : ∃ N, ℓ - m = N + 1 := ⟨ℓ - m - 1, by omega⟩
  have h := sum_qBinomialInt_mul_prod q (q ^ (2 * (m : ℤ) + 2)) N
    (prod_eq_zero (self_mem_range_succ N) (by
      rw [val_zpow_mul, show 2 * (m : ℤ) + 2 + 2 * (N : ℤ) = ((ℓ * 2 : ℕ) : ℤ) by omega,
        zpow_natCast, pow_mul, hq, one_pow, Units.val_one, sub_self])) x
  rw [hN, drinfeldCoeff_neg, ← mul_assoc, mul_comm _ (drinfeldCoeff q x m), mul_assoc,
    val_zpow_mul, show 2 * x + 2 * (m : ℤ) * x = (2 * (m : ℤ) + 2) * x by ring, zpow_mul,
    ← h, mul_sum]
  exact sum_congr rfl fun t _ => by rw [drinfeldCoeff_add]; ring

/-- The comparison of the two series, in any module. -/
theorem sum_drinfeldCoeff_smul {M : Type*} [AddCommGroup M] [Module R M] (x : ℤ) (Φ : ℕ → M) :
    ∑ n ∈ range ℓ, drinfeldCoeff q x n •
        ∑ t ∈ range (n + 1), qBinomialInt q x t • Φ (n - t) =
      ((q ^ (2 * x) : Rˣ) : R) • ∑ m ∈ range ℓ, drinfeldCoeff q (-x) m • Φ m := by
  have h := Finset.sum_range_diag_flip ℓ
    fun m t => (drinfeldCoeff q x (m + t) * qBinomialInt q x t) • Φ m
  rw [smul_sum]
  refine Eq.trans (sum_congr rfl fun n _ => ?_) (h.trans (sum_congr rfl fun m hm => ?_))
  · rw [smul_sum, ← sum_range_reflect]
    refine sum_congr rfl fun t ht => ?_
    have := mem_range.1 ht
    rw [smul_smul, show n + 1 - 1 - t = n - t by omega, show n - (n - t) = t by omega,
      show t + (n - t) = n by omega]
  · rw [← sum_smul, smul_smul, sum_drinfeldCoeff_mul q hq x (mem_range.1 hm)]

end ShortProofs.CharacterVariety.Vacuum

end
