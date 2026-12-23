import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.GrowthBase
import Canon.Other.Proofs.Lemmas.QuantumGroup.QBinomial
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.ChebyshevQuantumInteger

/-!
# Small q-growth of quantum factorials

Sequences are continued by zero to the negative integers. For a unit `u` that is a power of `t`,
neither being a root of unity, the quantum factorials at `u` and their inverses, continued so, are
functions of small q-growth, as are geometric sequences.

## Main results

* `Canon.QHolonomicity.isQBounded_cutOff_qFactorial`
* `Canon.QHolonomicity.isQBounded_cutOff_inv_qFactorial`
-/

noncomputable section

namespace Canon.QHolonomicity

section CutOff

variable {K : Type*} [Field K]

/-- A sequence continued by zero to the negative integers. -/
def cutOff (f : ℕ → K) (x : ℤ) : K := if 0 ≤ x then f x.toNat else 0

@[simp] theorem cutOff_natCast (f : ℕ → K) (n : ℕ) : cutOff f n = f n := by simp [cutOff]

theorem cutOff_of_neg (f : ℕ → K) {x : ℤ} (h : x < 0) : cutOff f x = 0 := if_neg h.not_ge

theorem nonneg_of_cutOff_ne_zero {f : ℕ → K} {x : ℤ} (h : cutOff f x ≠ 0) : 0 ≤ x :=
  not_lt.1 fun h' => h (cutOff_of_neg f h')

variable {A : Kˣ}

/-- A sequence with constant ratio, cut off at zero, has small growth. -/
theorem isQBounded_cutOff_pow (c : K) :
    IsQBounded A fun x : Fin 1 → ℤ => cutOff (fun n => c ^ n) (x 0) :=
  isQBounded_of_step _ (fun x hx => cutOff_of_neg _ hx) c 0 0 0 fun x hx => by
    lift x to ℕ using hx
    rw [← Nat.cast_succ, cutOff_natCast, cutOff_natCast]
    simp [pow_succ']

theorem isQBounded_cutOff_one : IsQBounded A fun x : Fin 1 → ℤ => cutOff (1 : ℕ → K) (x 0) := by
  simpa [Pi.one_def] using isQBounded_cutOff_pow (A := A) (1 : K)

end CutOff

variable {K : Type*} [Field K] {t u : Kˣ} {d : ℤ}

/-- The quantum integer of a successor at a power of `t`, as a combination of two powers of `t`. -/
theorem qNat_succ_eq_of_zpow (hu : u = t ^ d) (h : (u : K) - ((u⁻¹ : Kˣ) : K) ≠ 0) (n : ℕ) :
    qNat u (n + 1) =
      ((u : K) - ((u⁻¹ : Kˣ) : K))⁻¹ * (u : K) * ((t ^ (d * (n : ℤ)) : Kˣ) : K) +
        -(((u : K) - ((u⁻¹ : Kˣ) : K))⁻¹ * ((u⁻¹ : Kˣ) : K)) *
          ((t ^ (-d * (n : ℤ)) : Kˣ) : K) := by
  have e₁ : t ^ (d * (n : ℤ)) = u ^ (n : ℤ) := by rw [hu, ← zpow_mul]
  have e₂ : t ^ (-d * (n : ℤ)) = u ^ (-(n : ℤ)) := by rw [hu, ← zpow_mul, neg_mul_comm]
  rw [e₁, e₂]
  refine mul_left_cancel₀ h ?_
  rw [sub_inv_mul_qNat, Nat.cast_succ, zpow_add, neg_add, zpow_add, zpow_one, zpow_neg_one,
    Units.val_mul, Units.val_mul, mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h, one_mul,
    ← mul_assoc, mul_neg, ← mul_assoc, mul_inv_cancel₀ h, one_mul, neg_mul]
  ring

variable (ht : ∀ k : ℤ, t ^ k = 1 → k = 0) (hu : u = t ^ d) (hd : d ≠ 0)
include ht hu hd

/-- A power of a unit that is no root of unity is none either. -/
theorem zpow_eq_one_of_eq_zpow : ∀ k : ℤ, u ^ k = 1 → k = 0 := fun k hk => by
  rcases mul_eq_zero.1 (ht (d * k) (by rwa [zpow_mul, ← hu])) with h | h
  · exact absurd h hd
  · exact h

/-- The gap `u - u⁻¹` of a unit that is no root of unity. -/
theorem sub_inv_ne_zero_of_eq_zpow : (u : K) - ((u⁻¹ : Kˣ) : K) ≠ 0 := by
  rw [sub_ne_zero]
  intro h
  have h2 : u ^ (2 : ℤ) = 1 := by
    rw [show (2 : ℤ) = 1 + 1 by norm_num, zpow_add, zpow_one]
    nth_rw 2 [Units.ext h]
    exact mul_inv_cancel u
  exact two_ne_zero (zpow_eq_one_of_eq_zpow ht hu hd 2 h2)

/-- The quantum factorials at a power of `t` do not vanish. -/
theorem qFactorial_ne_zero_of_eq_zpow (n : ℕ) : qFactorial u n ≠ 0 := by
  induction n with
  | zero => simp [qFactorial_zero]
  | succ n ih =>
    rw [qFactorial_succ]
    refine mul_ne_zero ih fun h0 => ?_
    have h := sub_inv_mul_qNat u (n + 1)
    rw [h0, mul_zero, eq_comm, sub_eq_zero] at h
    have := zpow_eq_one_of_eq_zpow ht hu hd (((n + 1 : ℕ) : ℤ) + ((n + 1 : ℕ) : ℤ)) (by
      rw [zpow_add]
      nth_rw 1 [Units.ext h]
      rw [← zpow_add, neg_add_cancel, zpow_zero])
    omega

/-- The quantum factorials at a power of `t`, cut off at zero, have small growth. -/
theorem isQBounded_cutOff_qFactorial :
    IsQBounded t fun x : Fin 1 → ℤ => cutOff (qFactorial u) (x 0) :=
  isQBounded_of_step _ (fun x hx => cutOff_of_neg _ hx) _ _ _ _ fun x hx => by
    lift x to ℕ using hx
    rw [← Nat.cast_succ, cutOff_natCast, cutOff_natCast, qFactorial_succ,
      qNat_succ_eq_of_zpow hu (sub_inv_ne_zero_of_eq_zpow ht hu hd), mul_comm]

/-- The inverse quantum factorials at a power of `t`, cut off at zero, have small growth. -/
theorem isQBounded_cutOff_inv_qFactorial :
    IsQBounded t fun x : Fin 1 → ℤ => cutOff (fun n => (qFactorial u n)⁻¹) (x 0) :=
  isQBounded_of_step_back _ (fun x hx => cutOff_of_neg _ hx) _ _ _ _ fun x hx => by
    lift x to ℕ using hx
    have h := qFactorial_ne_zero_of_eq_zpow ht hu hd (x + 1)
    rw [← Nat.cast_succ, cutOff_natCast, cutOff_natCast,
      ← qNat_succ_eq_of_zpow hu (sub_inv_ne_zero_of_eq_zpow ht hu hd)]
    rw [qFactorial_succ] at h ⊢
    field_simp [left_ne_zero_of_mul h, right_ne_zero_of_mul h]

end Canon.QHolonomicity

end
