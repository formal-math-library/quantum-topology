/-
Divided powers and binomial elements of the restricted quantum group at a root of unity of odd
order.
-/
import Canon.Lemmas.QuantumGroup.QNumberRootOfUnity
import Canon.Lemmas.QuantumGroup.RestrictedCommutation

/-!
# Divided powers at a root of unity of odd order

Let `v` be a primitive root of unity of odd order `ℓ > 1`.  The Gaussian binomial coefficients
satisfy `[x + ℓ choose t] = [x choose t] + [x choose t - ℓ]`; in particular
`[ℓ a choose t] = 0` for `0 < t < ℓ` and `[ℓ a choose ℓ] = a`.  So in the restricted quantum
group the divided powers of a generator are products of powers of `E_i` and `E_i^(ℓ)`, and the
binomial elements `[K_i; 0 choose t]` are determined by those with `t ≤ ℓ`.

* `QuantumGroup.qBinomialInt_add_order`: the periodicity of the binomial coefficients.
* `QuantumGroup.qBinomial_mul_qBinomialInt`: `[a + b choose a] [m choose a + b] =
  [m choose a] [m - a choose b]`.
* `QuantumGroup.RestrictedUq.kBinomial_mul_kBinomial`: the same for the binomial elements.
-/

noncomputable section

namespace QuantumGroup

section Root

variable {k : Type*} [Field k] {v : kˣ} {ℓ : ℕ}

/-- The Gaussian binomial coefficients `[ℓ choose t]`, `0 < t < ℓ`, vanish at a root of order
`ℓ`. -/
theorem qBinomial_order_eq_zero (hv : IsPrimitiveRoot v ℓ) (hl : 1 < ℓ) (hodd : Odd ℓ) {t : ℕ}
    (h0 : 0 < t) (ht : t < ℓ) : qBinomial v ℓ t = 0 := by
  have h := qBinomial_mul_qFactorial v ht.le
  rw [qFactorial_eq_zero_of_pow_eq_one v ℓ (by omega) hv.pow_eq_one
    (sq_ne_one_of_isPrimitiveRoot v hl hodd hv)] at h
  simpa [qFactorial_ne_zero_of_isPrimitiveRoot v hodd hv ht,
    qFactorial_ne_zero_of_isPrimitiveRoot v hodd hv (show ℓ - t < ℓ by omega)] using h

/-- `[x + ℓ choose t] = [x choose t] + [x choose t - ℓ]`, the last term present for `t ≥ ℓ`. -/
theorem qBinomialInt_add_order (hv : IsPrimitiveRoot v ℓ) (hl : 1 < ℓ) (hodd : Odd ℓ) (x : ℤ)
    (t : ℕ) :
    qBinomialInt v (x + ℓ) t =
      qBinomialInt v x t + if ℓ ≤ t then qBinomialInt v x (t - ℓ) else 0 := by
  classical
  have hb : ∀ j : ℕ, qBinomialInt v (ℓ : ℤ) j = if j = 0 ∨ j = ℓ then 1 else 0 := by
    intro j
    rw [qBinomialInt, if_pos (Int.natCast_nonneg ℓ), Int.toNat_natCast]
    by_cases h0 : j = 0
    · rw [h0, if_pos (Or.inl rfl), qBinomial_zero_right]
    · by_cases h1 : j = ℓ
      · rw [h1, if_pos (Or.inr rfl), qBinomial_self]
      · rw [if_neg (by tauto)]
        rcases Nat.lt_or_ge j ℓ with h | h
        · exact qBinomial_order_eq_zero hv hl hodd (Nat.pos_of_ne_zero h0) h
        · exact qBinomial_eq_zero_of_lt v (by omega)
  have hone : (((v ^ (ℓ : ℤ))⁻¹ : kˣ) : k) = 1 := by
    rw [zpow_natCast, hv.pow_eq_one, inv_one, Units.val_one]
  have hpow : ((v ^ x : kˣ) : k) ^ ℓ = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      hv.pow_eq_one, one_zpow, Units.val_one]
  rw [qBinomialInt_add]
  simp only [hone, one_pow, one_mul, hb]
  by_cases h : ℓ ≤ t
  · rw [if_pos h, Finset.sum_eq_add (0 : ℕ) ℓ (by omega)]
    · rw [if_pos (Or.inl rfl), if_pos (Or.inr rfl), pow_zero, one_mul, Nat.sub_zero, mul_one,
        mul_one, hpow, one_mul]
    · intro j _ hj
      rw [if_neg (by tauto), mul_zero]
    · intro h'
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos t)) h'
    · intro h'
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le h)) h'
  · rw [if_neg h, add_zero, Finset.sum_eq_single 0]
    · rw [if_pos (Or.inl rfl), pow_zero, one_mul, Nat.sub_zero, mul_one]
    · intro j hj hj0
      rw [Finset.mem_range] at hj
      rw [if_neg (by omega), mul_zero]
    · intro h'
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos t)) h'

/-- `[ℓ a choose t] = 0` for an integer `a` and `0 < t < ℓ`. -/
theorem qBinomialInt_mul_order (hv : IsPrimitiveRoot v ℓ) (hl : 1 < ℓ) (hodd : Odd ℓ) (a : ℤ)
    {t : ℕ} (h0 : 0 < t) (ht : t < ℓ) : qBinomialInt v ((ℓ : ℤ) * a) t = 0 := by
  have hstep : ∀ b : ℤ, qBinomialInt v ((ℓ : ℤ) * (b + 1)) t = qBinomialInt v ((ℓ : ℤ) * b) t := by
    intro b
    rw [mul_add, mul_one, qBinomialInt_add_order hv hl hodd, if_neg (by omega), add_zero]
  induction a using Int.induction_on with
  | zero =>
    rw [mul_zero, qBinomialInt, if_pos le_rfl, Int.toNat_zero]
    exact qBinomial_eq_zero_of_lt v h0
  | succ n ih => rw [hstep, ih]
  | pred n ih =>
    have := hstep (-(n : ℤ) - 1)
    rw [sub_add_cancel, ih] at this
    exact this.symm

/-- `[ℓ a choose ℓ] = a` for an integer `a`. -/
theorem qBinomialInt_mul_order_self (hv : IsPrimitiveRoot v ℓ) (hl : 1 < ℓ) (hodd : Odd ℓ)
    (a : ℤ) : qBinomialInt v ((ℓ : ℤ) * a) ℓ = (a : k) := by
  have hstep : ∀ b : ℤ,
      qBinomialInt v ((ℓ : ℤ) * (b + 1)) ℓ = qBinomialInt v ((ℓ : ℤ) * b) ℓ + 1 := by
    intro b
    rw [mul_add, mul_one, qBinomialInt_add_order hv hl hodd, if_pos le_rfl, Nat.sub_self,
      qBinomialInt_zero_right]
  induction a using Int.induction_on with
  | zero =>
    rw [mul_zero, qBinomialInt, if_pos le_rfl, Int.toNat_zero, Int.cast_zero]
    exact qBinomial_eq_zero_of_lt v (by omega)
  | succ n ih => rw [hstep, ih]; push_cast; ring
  | pred n ih =>
    have := hstep (-(n : ℤ) - 1)
    rw [sub_add_cancel, ih] at this
    push_cast at this ⊢
    linear_combination -this

/-- `[ℓ m + r choose r] = 1` for `r < ℓ`. -/
theorem qBinomial_mul_order_add_self (hv : IsPrimitiveRoot v ℓ) (hl : 1 < ℓ) (hodd : Odd ℓ)
    (m : ℕ) {r : ℕ} (hr : r < ℓ) : qBinomial v (ℓ * m + r) r = 1 := by
  have hnat : ∀ n t : ℕ, qBinomialInt v (n : ℤ) t = qBinomial v n t := fun n t => by
    rw [qBinomialInt, if_pos (Int.natCast_nonneg n), Int.toNat_natCast]
  induction m with
  | zero => rw [mul_zero, zero_add, qBinomial_self]
  | succ m ih =>
    have h := qBinomialInt_add_order hv hl hodd ((ℓ * m + r : ℕ) : ℤ) r
    rw [show ((ℓ * m + r : ℕ) : ℤ) + (ℓ : ℤ) = ((ℓ * (m + 1) + r : ℕ) : ℤ) by push_cast; ring,
      hnat, hnat, if_neg (by omega), add_zero] at h
    rw [h, ih]

/-- `[ℓ m + r choose ℓ] = m` for `r < ℓ`. -/
theorem qBinomial_mul_order_add (hv : IsPrimitiveRoot v ℓ) (hl : 1 < ℓ) (hodd : Odd ℓ)
    (m : ℕ) {r : ℕ} (hr : r < ℓ) : qBinomial v (ℓ * m + r) ℓ = (m : k) := by
  have hnat : ∀ n t : ℕ, qBinomialInt v (n : ℤ) t = qBinomial v n t := fun n t => by
    rw [qBinomialInt, if_pos (Int.natCast_nonneg n), Int.toNat_natCast]
  induction m with
  | zero => rw [mul_zero, zero_add, qBinomial_eq_zero_of_lt v hr, Nat.cast_zero]
  | succ m ih =>
    have h := qBinomialInt_add_order hv hl hodd ((ℓ * m + r : ℕ) : ℤ) ℓ
    rw [show ((ℓ * m + r : ℕ) : ℤ) + (ℓ : ℤ) = ((ℓ * (m + 1) + r : ℕ) : ℤ) by push_cast; ring,
      hnat, hnat, if_pos le_rfl, Nat.sub_self,
      qBinomialInt_zero_right] at h
    rw [h, ih, Nat.cast_succ]

end Root

section Product

variable {k U : Type*} [Field k] [Ring U] [Algebra k U] {v : kˣ}

/-- `[a + b choose a] [K; c choose a + b] = [K; c choose a] [K; c - a choose b]`. -/
theorem KBinomial.qBinomial_smul_kBinom (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) (K K' : U) (c : ℤ)
    (a b : ℕ) :
    qBinomial v (a + b) a • kBinom v K K' c (a + b) =
      kBinom v K K' c a * kBinom v K K' (c - a) b := by
  induction b with
  | zero => rw [Nat.add_zero, qBinomial_self, one_smul, kBinom, mul_one]
  | succ b ih =>
    have h1 : qInt v ((b : ℤ) + 1) ≠ 0 := qInt_ne_zero hv (by omega)
    have h2 : qInt v (((a + b : ℕ) : ℤ) + 1) ≠ 0 := qInt_ne_zero hv (by omega)
    have hne : ∀ n : ℕ, qFactorial v n ≠ 0 := fun n => Finset.prod_ne_zero_iff.mpr
      fun j _ => qInt_ne_zero hv (by omega)
    have e : c - (a : ℤ) - b = c - ((a + b : ℕ) : ℤ) := by push_cast; ring
    rw [← Nat.add_assoc, kBinom, kBinom, ← mul_assoc, ← ih, e]
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
    congr 1
    rw [qBinomial_eq_div v (show a ≤ a + b + 1 by omega) (mul_ne_zero (hne _) (hne _)),
      qBinomial_eq_div v (Nat.le_add_right a b) (mul_ne_zero (hne _) (hne _)),
      Nat.add_sub_cancel_left, show a + b + 1 - a = b + 1 by omega, qFactorial_succ v (a + b),
      qFactorial_succ v b]
    field_simp

/-- In a field, with `K = v ^ m`, the binomial element `[K; c choose t]` is the Gaussian binomial
coefficient `[m + c choose t]`. -/
theorem KBinomial.kBinom_zpow_add (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) (m c : ℤ) (t : ℕ) :
    kBinom v ((v ^ m : kˣ) : k) (((v ^ m)⁻¹ : kˣ) : k) c t = qBinomialInt v (m + c) t := by
  have h := KBinomial.kBinom_smul_eq (K := ((v ^ m : kˣ) : k)) (K' := (((v ^ m)⁻¹ : kˣ) : k)) hv
    (x := (1 : k)) m (by rw [Units.val_zpow_eq_zpow_val])
    (by rw [← zpow_neg, Units.val_zpow_eq_zpow_val]) c t
  rw [smul_eq_mul, mul_one, smul_eq_mul, mul_one, KBinomial.prod_qInt_eq_ite hv] at h
  exact h

end Product

/-- `[a + b choose a] [m choose a + b] = [m choose a] [m - a choose b]` for Gaussian binomial
coefficients at a unit of a commutative ring. -/
theorem qBinomial_mul_qBinomialInt {B : Type*} [CommRing B] (v : Bˣ) (m : ℤ) (a b : ℕ) :
    qBinomial v (a + b) a * qBinomialInt v m (a + b) =
      qBinomialInt v m a * qBinomialInt v (m - a) b := by
  let _ := specializationAlgebra B v
  have key : qBinomial (laurentUnit ℤ ℚ) (a + b) a * qBinomialInt (laurentUnit ℤ ℚ) m (a + b) =
      qBinomialInt (laurentUnit ℤ ℚ) m a * qBinomialInt (laurentUnit ℤ ℚ) (m - a) b := by
    apply algebraMap_laurentSubalgebra_injective ℤ ℚ
    rw [map_mul, map_mul, map_qBinomial, map_qBinomialInt, map_qBinomialInt, map_qBinomialInt,
      map_laurentUnit]
    have hv : ∀ n : ℕ, n ≠ 0 → genericParameter ℚ ^ n ≠ 1 := fun n hn =>
      genericParameter_pow_ne_one ℚ hn
    have h := KBinomial.qBinomial_smul_kBinom hv
      (((genericParameter ℚ ^ m : (RatFunc ℚ)ˣ) : RatFunc ℚ))
      (((genericParameter ℚ ^ m)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) 0 a b
    rw [smul_eq_mul, KBinomial.kBinom_zpow_add hv, KBinomial.kBinom_zpow_add hv,
      KBinomial.kBinom_zpow_add hv, add_zero, zero_sub, ← sub_eq_add_neg] at h
    exact h
  have h := congrArg (algebraMap (laurentSubalgebra ℤ ℚ) B) key
  rw [map_mul, map_mul, map_qBinomial, map_qBinomialInt, map_qBinomialInt, map_qBinomialInt,
    map_specialization_laurentUnit] at h
  exact h

namespace RestrictedUq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
  (B : Type*) [CommRing B] (ζ : Bˣ)

/-- `[a + b choose a] [K_i; c choose a + b] = [K_i; c choose a] [K_i; c - a choose b]` in the
restricted quantum group, the coefficient taken at `ζ_i = ζ ^ d_i`. -/
theorem kBinomial_mul_kBinomial (i : I) (c : ℤ) (a b : ℕ) :
    kBinomial R B ζ i c a * kBinomial R B ζ i (c - a) b =
      qBinomial (ζ ^ C.d i) (a + b) a • kBinomial R B ζ i c (a + b) := by
  have hv : ∀ n : ℕ, n ≠ 0 → (genericParameter ℚ ^ C.d i) ^ n ≠ 1 :=
    Uq.pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl (C.d_pos i).ne'
  let β : ℤ → ℕ → Uq.lusztigForm ℤ ℚ R := fun c s =>
    ⟨kBinom ((genericParameter ℚ) ^ C.d i)
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i))
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i)) c s,
      Uq.kBinom_mem_lusztigForm_laurent (genericParameter ℚ) R ℤ i hv c s⟩
  have key : β c a * β (c - a) b =
      qBinomial (parameterUnit ^ C.d i) (a + b) a • β c (a + b) := by
    apply Subtype.ext
    change (β c a : Uq (RatFunc ℚ) (genericParameter ℚ) R) * β (c - a) b =
      ((qBinomial (parameterUnit ^ C.d i) (a + b) a : laurentSubalgebra ℤ ℚ) : RatFunc ℚ) •
        (β c (a + b) : Uq (RatFunc ℚ) (genericParameter ℚ) R)
    rw [parameterUnit, coe_qBinomial_unitOfMem]
    exact (KBinomial.qBinomial_smul_kBinom hv _ _ c a b).symm
  have h := congrArg (ofLusztigForm R B ζ) key
  rw [map_mul, ofLusztigForm_smul, map_qBinomial, map_pow, map_parameterUnit] at h
  exact h

end RestrictedUq

end QuantumGroup
