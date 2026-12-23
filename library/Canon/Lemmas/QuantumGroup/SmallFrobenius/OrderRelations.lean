/-
Algebra maps that kill the small quantum group at a root of unity of odd order.
-/
import Canon.Lemmas.QuantumGroup.SmallFrobenius.AdPowers
import Canon.Lemmas.QuantumGroup.FrobeniusDividedPowers
import Canon.Lemmas.QuantumGroup.RestrictedCartanPower
import Canon.Lemmas.QuantumGroup.Classical.Braid
import Mathlib.Algebra.Lie.OfAssociative

/-!
# Algebra maps that kill the first divided powers

Let every `ζ_i = ζ ^ d_i` be a primitive root of unity of odd order `ℓ > 1` of a field of
characteristic zero, and let `φ` be an algebra map out of the restricted quantum group that sends
every `E_i` and `F_i` to `0` and every `K_μ` to `1`.  Put `e_i = φ E_i^(ℓ)`, `f_i = φ F_i^(ℓ)`
and `h_i = φ [K_i; 0 choose ℓ]`.

* `QuantumGroup.RestrictedUq.KillsSmall.map_E_of_not_dvd`,
  `QuantumGroup.RestrictedUq.KillsSmall.map_E_mul`: `φ E_i^(n)` is `0` for `ℓ ∤ n` and
  `e_i ^ m / m!` for `n = ℓ m`; the same for `F`.
* `QuantumGroup.RestrictedUq.KillsSmall.e_mul_f` and the following: the relations of the
  Chevalley generators, with the Serre relations `KillsSmall.serre_e`, `KillsSmall.serre_f`.
-/

noncomputable section

namespace QuantumGroup.RestrictedUq

open Finset

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {R : LatticeDatum C Λ}
  {k : Type*} [Field k] {ζ : kˣ} {A : Type*} [Ring A] [Algebra k A]

/-- An algebra map out of the restricted quantum group that sends all `E_i` and `F_i` to `0` and
all `K_μ` to `1`, at roots of unity `ζ_i` of odd order `ℓ > 1`. -/
structure KillsSmall (φ : RestrictedUq R k ζ →ₐ[k] A) (ℓ : ℕ) : Prop where
  /-- The order is larger than `1`. -/
  one_lt : 1 < ℓ
  /-- The order is odd. -/
  odd : Odd ℓ
  /-- Every `ζ_i` has order `ℓ`. -/
  primitive : ∀ i, IsPrimitiveRoot (ζ ^ C.d i) ℓ
  /-- The `E_i` go to `0`. -/
  map_E_one : ∀ i, φ (E R k ζ i 1) = 0
  /-- The `F_i` go to `0`. -/
  map_F_one : ∀ i, φ (F R k ζ i 1) = 0
  /-- The `K_μ` go to `1`. -/
  map_K : ∀ μ, φ (K R k ζ μ) = 1

/-- A sum over `r ≤ N ℓ` whose terms with `ℓ ∤ r` vanish is a sum over `s ≤ N`, `r = s ℓ`. -/
theorem sum_subset_of_mul_order {M : Type*} [AddCommMonoid M] {ℓ : ℕ} (hℓ : 0 < ℓ) (N : ℕ)
    {f : ℕ → M} (hf : ∀ r ∈ range (N * ℓ + 1), ¬ ℓ ∣ r → f r = 0) :
    ∑ r ∈ range (N * ℓ + 1), f r = ∑ s ∈ range (N + 1), f (s * ℓ) := by
  refine (Finset.sum_bij_ne_zero (fun s _ _ => s * ℓ) (fun s hs _ => ?_) (fun a _ _ b _ _ h => ?_)
    (fun r hr h0 => ?_) fun _ _ _ => rfl).symm
  · exact Finset.mem_range.2 (Nat.lt_succ_of_le
      (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hs))))
  · exact Nat.eq_of_mul_eq_mul_right hℓ h
  · obtain ⟨s, rfl⟩ : ℓ ∣ r := Decidable.of_not_not fun h => h0 (hf r hr h)
    rw [mul_comm ℓ s] at h0 hr
    exact ⟨s, Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_mul_le_mul_right
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)) hℓ)), h0, mul_comm _ _⟩

/-- The coefficient of the term `r = s ℓ` of a higher Serre relation at a root of odd order. -/
theorem coeff_order {ℓ : ℕ} (hodd : Odd ℓ) {v : kˣ} (hv : IsPrimitiveRoot v ℓ) {s : ℕ} {x : ℤ} :
    (-1 : k) ^ (ℓ * s) * ((v ^ (((ℓ * s : ℕ) : ℤ) * x) : kˣ) : k) = (-1) ^ s := by
  rw [pow_mul, hodd.neg_one_pow, Nat.cast_mul, mul_assoc, zpow_mul, zpow_natCast, hv.pow_eq_one,
    one_zpow, Units.val_one, mul_one]

namespace KillsSmall

variable {φ : RestrictedUq R k ζ →ₐ[k] A} {ℓ : ℕ} (hφ : KillsSmall φ ℓ)
include hφ

/-- The `E_i^(n)` with `0 < n < ℓ` go to `0`. -/
theorem map_E_lt (i : I) {n : ℕ} (h0 : n ≠ 0) (hn : n < ℓ) : φ (E R k ζ i n) = 0 := by
  have hu := qFactorial_ne_zero_of_isPrimitiveRoot _ hφ.odd (hφ.primitive i) hn
  have h := congrArg φ (E_one_pow R k ζ i n)
  rw [map_pow, hφ.map_E_one, zero_pow h0, map_smul] at h
  exact (smul_eq_zero.1 h.symm).resolve_left hu

/-- The `F_i^(n)` with `0 < n < ℓ` go to `0`. -/
theorem map_F_lt (i : I) {n : ℕ} (h0 : n ≠ 0) (hn : n < ℓ) : φ (F R k ζ i n) = 0 := by
  have hu := qFactorial_ne_zero_of_isPrimitiveRoot _ hφ.odd (hφ.primitive i) hn
  have h := congrArg φ (F_one_pow R k ζ i n)
  rw [map_pow, hφ.map_F_one, zero_pow h0, map_smul] at h
  exact (smul_eq_zero.1 h.symm).resolve_left hu

/-- The divided powers `E_i^(n)` with `ℓ ∤ n` go to `0`. -/
theorem map_E_of_not_dvd (i : I) {n : ℕ} (hn : ¬ ℓ ∣ n) : φ (E R k ζ i n) = 0 := by
  have hpos : 0 < ℓ := lt_trans one_pos hφ.one_lt
  have hr : n % ℓ ≠ 0 := fun h => hn (Nat.dvd_of_mod_eq_zero h)
  have h := congrArg φ (E_mul_E R k ζ i (n % ℓ) (ℓ * (n / ℓ)))
  rw [map_mul, hφ.map_E_lt i hr (Nat.mod_lt n hpos), zero_mul, map_smul,
    Nat.add_comm (n % ℓ) (ℓ * (n / ℓ)),
    qBinomial_mul_order_add_self (hφ.primitive i) hφ.one_lt hφ.odd _ (Nat.mod_lt n hpos),
    Nat.div_add_mod, one_smul] at h
  exact h.symm

/-- The divided powers `F_i^(n)` with `ℓ ∤ n` go to `0`. -/
theorem map_F_of_not_dvd (i : I) {n : ℕ} (hn : ¬ ℓ ∣ n) : φ (F R k ζ i n) = 0 := by
  have hpos : 0 < ℓ := lt_trans one_pos hφ.one_lt
  have hr : n % ℓ ≠ 0 := fun h => hn (Nat.dvd_of_mod_eq_zero h)
  have h := congrArg φ (F_mul_F R k ζ i (n % ℓ) (ℓ * (n / ℓ)))
  rw [map_mul, hφ.map_F_lt i hr (Nat.mod_lt n hpos), zero_mul, map_smul,
    Nat.add_comm (n % ℓ) (ℓ * (n / ℓ)),
    qBinomial_mul_order_add_self (hφ.primitive i) hφ.one_lt hφ.odd _ (Nat.mod_lt n hpos),
    Nat.div_add_mod, one_smul] at h
  exact h.symm

/-- `φ E_i^(ℓ m) = e_i ^ m / m!`. -/
theorem map_E_mul [CharZero k] (i : I) (m : ℕ) :
    φ (E R k ζ i (ℓ * m)) = (m.factorial : k)⁻¹ • φ (E R k ζ i ℓ) ^ m := by
  induction m with
  | zero => rw [mul_zero, E_zero, map_one, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
      pow_zero]
  | succ m ih =>
    have hne : ((m + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.2 m.succ_ne_zero
    have h := congrArg φ (E_mul_E R k ζ i ℓ (ℓ * m))
    rw [map_mul, map_smul, show ℓ + ℓ * m = ℓ * (m + 1) + 0 by ring,
      qBinomial_mul_order_add (hφ.primitive i) hφ.one_lt hφ.odd (m + 1)
        (lt_trans one_pos hφ.one_lt), add_zero, ih, mul_smul_comm, ← pow_succ'] at h
    rw [← inv_smul_smul₀ hne (φ (E R k ζ i (ℓ * (m + 1)))), ← h, smul_smul, Nat.factorial_succ,
      Nat.cast_mul, mul_inv]

/-- `φ F_i^(ℓ m) = f_i ^ m / m!`. -/
theorem map_F_mul [CharZero k] (i : I) (m : ℕ) :
    φ (F R k ζ i (ℓ * m)) = (m.factorial : k)⁻¹ • φ (F R k ζ i ℓ) ^ m := by
  induction m with
  | zero => rw [mul_zero, F_zero, map_one, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
      pow_zero]
  | succ m ih =>
    have hne : ((m + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.2 m.succ_ne_zero
    have h := congrArg φ (F_mul_F R k ζ i ℓ (ℓ * m))
    rw [map_mul, map_smul, show ℓ + ℓ * m = ℓ * (m + 1) + 0 by ring,
      qBinomial_mul_order_add (hφ.primitive i) hφ.one_lt hφ.odd (m + 1)
        (lt_trans one_pos hφ.one_lt), add_zero, ih, mul_smul_comm, ← pow_succ'] at h
    rw [← inv_smul_smul₀ hne (φ (F R k ζ i (ℓ * (m + 1)))), ← h, smul_smul, Nat.factorial_succ,
      Nat.cast_mul, mul_inv]

/-- The binomial elements `[K_i; 0 choose t]`, `0 < t < ℓ`, go to `0`. -/
theorem map_kBinomial_lt (i : I) {t : ℕ} (h0 : t ≠ 0) (ht : t < ℓ) :
    φ (kBinomial R k ζ i 0 t) = 0 := by
  induction t with
  | zero => exact absurd rfl h0
  | succ t ih =>
    have hne : (((ζ ^ C.d i) ^ ((t : ℤ) + 1) : kˣ) : k) -
        (((ζ ^ C.d i) ^ (-((t : ℤ) + 1)) : kˣ) : k) ≠ 0 := by
      rw [← sub_inv_mul_qInt]
      refine mul_ne_zero
        (val_sub_val_inv_ne_zero_of_isPrimitiveRoot _ hφ.one_lt hφ.odd (hφ.primitive i)) ?_
      have := qInt_ne_zero_of_isPrimitiveRoot _ hφ.odd (hφ.primitive i) t.succ_pos ht
      rwa [Nat.cast_succ] at this
    have h := congrArg φ (sub_inv_smul_kBinomial_succ R k ζ i 0 t)
    rw [map_smul, map_mul, map_sub, map_smul, map_smul, hφ.map_K, hφ.map_K] at h
    refine (smul_eq_zero.1 (h.trans ?_)).resolve_left hne
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · rw [Nat.cast_zero, sub_zero, neg_zero, sub_self, mul_zero]
    · rw [ih ht0.ne' (by omega), zero_mul]

/-- `φ [K_i; ℓ a choose ℓ] = h_i + a`. -/
theorem map_kBinomial_order (i : I) (a : ℤ) :
    φ (kBinomial R k ζ i (a * ℓ) ℓ) = φ (kBinomial R k ζ i 0 ℓ) + algebraMap k A (a : k) := by
  have hone : (((ζ ^ C.d i) ^ (a * ℓ))⁻¹ : kˣ) = 1 := by
    rw [mul_comm, zpow_mul, zpow_natCast, (hφ.primitive i).pow_eq_one, one_zpow, inv_one]
  rw [kBinomial_eq_sum, map_sum, Finset.sum_eq_add 0 ℓ (by have := hφ.one_lt; omega)]
  · rw [hone, map_smul, map_smul, map_mul, map_mul, map_pow, map_pow, hφ.map_K, one_pow, one_pow,
      one_mul, one_mul, Units.val_one, one_pow, one_pow, one_mul, one_mul, Nat.sub_zero,
      Nat.sub_self, qBinomialInt_zero_right, one_smul, kBinomial_zero, map_one, mul_comm a,
      qBinomialInt_mul_order_self (hφ.primitive i) hφ.one_lt hφ.odd, Algebra.algebraMap_eq_smul_one]
  · intro t ht hne
    rw [Finset.mem_range] at ht
    rw [map_smul, map_mul, hφ.map_kBinomial_lt i (by omega) (by omega), mul_zero, smul_zero]
  · exact fun h => absurd (Finset.mem_range.2 (Nat.succ_pos _)) h
  · exact fun h => absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) h

/-- `e_i f_i = f_i e_i + h_i`. -/
theorem e_mul_f (i : I) :
    φ (E R k ζ i ℓ) * φ (F R k ζ i ℓ) =
      φ (F R k ζ i ℓ) * φ (E R k ζ i ℓ) + φ (kBinomial R k ζ i 0 ℓ) := by
  rw [← map_mul, E_mul_F, map_sum, min_self,
    Finset.sum_eq_add 0 ℓ (by have := hφ.one_lt; omega)]
  · rw [kBinomial_zero, mul_one, Nat.sub_zero, map_mul, Nat.sub_self, F_zero, E_zero, one_mul,
      mul_one]
    congr 3
    ring
  · intro t ht hne
    rw [Finset.mem_range] at ht
    rw [map_mul, map_mul, hφ.map_F_lt i (by omega) (by omega), zero_mul, zero_mul]
  · exact fun h => absurd (Finset.mem_range.2 (Nat.succ_pos _)) h
  · exact fun h => absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) h

omit hφ in
/-- `e_i f_j = f_j e_i` for `i ≠ j`. -/
theorem e_mul_f_of_ne {i j : I} (hij : i ≠ j) :
    φ (E R k ζ i ℓ) * φ (F R k ζ j ℓ) = φ (F R k ζ j ℓ) * φ (E R k ζ i ℓ) := by
  rw [← map_mul, (commute_E_F R k ζ hij ℓ ℓ).eq, map_mul]

/-- `h_i e_j = e_j (h_i + a_ij)`. -/
theorem h_mul_e (i j : I) :
    φ (kBinomial R k ζ i 0 ℓ) * φ (E R k ζ j ℓ) =
      φ (E R k ζ j ℓ) * (φ (kBinomial R k ζ i 0 ℓ) + algebraMap k A (C.cartan i j : k)) := by
  rw [← map_mul, kBinomial_mul_E_of, map_mul, zero_add, hφ.map_kBinomial_order]

/-- `h_i f_j = f_j (h_i - a_ij)`. -/
theorem h_mul_f (i j : I) :
    φ (kBinomial R k ζ i 0 ℓ) * φ (F R k ζ j ℓ) =
      φ (F R k ζ j ℓ) * (φ (kBinomial R k ζ i 0 ℓ) - algebraMap k A (C.cartan i j : k)) := by
  rw [← map_mul, kBinomial_mul_F_of, map_mul, zero_sub, ← neg_mul, hφ.map_kBinomial_order,
    Int.cast_neg, map_neg, sub_eq_add_neg]

/-- The `h_i` commute with each other. -/
theorem commute_h (i j : I) :
    Commute (φ (kBinomial R k ζ i 0 ℓ)) (φ (kBinomial R k ζ j 0 ℓ)) := by
  have h1 : Commute (φ (kBinomial R k ζ i 0 ℓ)) (φ (E R k ζ j ℓ) * φ (F R k ζ j ℓ)) := by
    rw [Commute, SemiconjBy, ← mul_assoc, hφ.h_mul_e, mul_assoc, add_mul, hφ.h_mul_f,
      Algebra.commutes (C.cartan i j : k) (φ (F R k ζ j ℓ)), ← mul_add, sub_add_cancel,
      ← mul_assoc]
  have h2 : Commute (φ (kBinomial R k ζ i 0 ℓ)) (φ (F R k ζ j ℓ) * φ (E R k ζ j ℓ)) := by
    rw [Commute, SemiconjBy, ← mul_assoc, hφ.h_mul_f, mul_assoc, sub_mul, hφ.h_mul_e,
      Algebra.commutes (C.cartan i j : k) (φ (E R k ζ j ℓ)), ← mul_sub, add_sub_cancel_right,
      ← mul_assoc]
  have h3 := h1.sub_right h2
  rwa [hφ.e_mul_f j, add_sub_cancel_left] at h3

omit hφ in
/-- The passage from the higher Serre relation to the iterated commutator. -/
theorem serre_aux [CharZero k] (x y : A) (N : ℕ)
    (h : ∑ s ∈ range (N + 1), (-1 : k) ^ s •
      (((s.factorial : k)⁻¹ • x ^ s) * y * (((N - s).factorial : k)⁻¹ • x ^ (N - s))) = 0) :
    ((LinearMap.mulLeft k x - LinearMap.mulRight k x) ^ N) y = 0 := by
  rw [← Classical.qSerre_one_eq_ad_pow, qSerre, ← Finset.sum_flip]
  have h' := congrArg (((-1 : k) ^ N * N.factorial) • ·) h
  simp only [smul_zero, smul_sum] at h'
  refine Eq.trans (sum_congr rfl fun s hs => ?_) h'
  have hs' : s ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
  rw [Nat.sub_sub_self hs', qBinomial_one_unit, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    smul_smul, smul_smul, smul_smul]
  congr 1
  rw [Nat.choose_symm hs', Nat.cast_choose k hs']
  have h1 : ((-1 : k) ^ s) * (-1) ^ s = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
  have h2 : (-1 : k) ^ (N - s) = (-1) ^ N * (-1) ^ s := by
    conv_rhs => rw [← Nat.sub_add_cancel hs', pow_add, mul_assoc, h1, mul_one]
  rw [h2]
  field_simp

/-- The Serre relation `(ad e_i) ^ (1 - a_ij) e_j = 0`. -/
theorem serre_e [CharZero k] {i j : I} (hij : i ≠ j) :
    ((LinearMap.mulLeft k (φ (E R k ζ i ℓ)) - LinearMap.mulRight k (φ (E R k ζ i ℓ))) ^
      C.serreExp i j) (φ (E R k ζ j ℓ)) = 0 := by
  have hpos : 0 < ℓ := lt_trans one_pos hφ.one_lt
  set N := C.serreExp i j with hN
  have ha := C.cartan_nonpos i j hij
  have hm : -C.cartan i j * ℓ < ((N * ℓ : ℕ) : ℤ) := by
    rw [Nat.cast_mul]
    refine mul_lt_mul_of_pos_right ?_ (by exact_mod_cast hpos)
    rw [hN, CartanDatum.serreExp]
    omega
  have h := congrArg φ (sum_higherSerre_E_pow R k ζ hij ℓ hm)
  rw [map_sum, map_zero] at h
  refine serre_aux _ _ N (Eq.trans ?_ h)
  symm
  refine (sum_subset_of_mul_order hpos N fun r hr hdvd => ?_).trans (sum_congr rfl fun s hs => ?_)
  · rw [map_smul, map_mul, map_mul, hφ.map_E_of_not_dvd i hdvd, zero_mul, zero_mul, smul_zero]
  · rw [map_smul, map_mul, map_mul, ← Nat.sub_mul, mul_comm (N - s) ℓ, mul_comm s ℓ, hφ.map_E_mul,
      hφ.map_E_mul, coeff_order hφ.odd (hφ.primitive i)]

/-- The Serre relation `(ad f_i) ^ (1 - a_ij) f_j = 0`. -/
theorem serre_f [CharZero k] {i j : I} (hij : i ≠ j) :
    ((LinearMap.mulLeft k (φ (F R k ζ i ℓ)) - LinearMap.mulRight k (φ (F R k ζ i ℓ))) ^
      C.serreExp i j) (φ (F R k ζ j ℓ)) = 0 := by
  have hpos : 0 < ℓ := lt_trans one_pos hφ.one_lt
  set N := C.serreExp i j with hN
  have ha := C.cartan_nonpos i j hij
  have hm : -C.cartan i j * ℓ < ((N * ℓ : ℕ) : ℤ) := by
    rw [Nat.cast_mul]
    refine mul_lt_mul_of_pos_right ?_ (by exact_mod_cast hpos)
    rw [hN, CartanDatum.serreExp]
    omega
  have h := congrArg φ (sum_higherSerre_F_pow R k ζ hij ℓ hm)
  rw [map_sum, map_zero] at h
  refine serre_aux _ _ N (Eq.trans ?_ h)
  symm
  refine (sum_subset_of_mul_order hpos N fun r hr hdvd => ?_).trans (sum_congr rfl fun s hs => ?_)
  · rw [map_smul, map_mul, map_mul, hφ.map_F_of_not_dvd i hdvd, zero_mul, zero_mul, smul_zero]
  · rw [map_smul, map_mul, map_mul, ← Nat.sub_mul, mul_comm (N - s) ℓ, mul_comm s ℓ, hφ.map_F_mul,
      hφ.map_F_mul, coeff_order hφ.odd (hφ.primitive i)]

end KillsSmall

end QuantumGroup.RestrictedUq

end
