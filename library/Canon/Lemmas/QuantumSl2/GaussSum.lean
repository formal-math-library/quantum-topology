/-
The Gauss sums and the central charge of the quotient category of quantum `sl₂`.
-/
import Canon.Lemmas.QuantumSl2.Modular
import Canon.Lemmas.TensorCat.GaussSumPositive

/-!
# The Gauss sums of the quotient category of quantum `sl₂`

Let `q ^ 2 = s ^ 4` be a primitive root of unity of order `ℓ ≥ 2`.  The quotient category
`QuantumSl2.FundamentalQuotient s` with its twist is a pre-modular category whose simple objects
`W_0, …, W_{ℓ-2}` have the twists `θ_n = s ^ (n (n + 2))` and the dimensions `[n + 1]_q`.

* `QuantumSl2.FundamentalQuotient.twistScalar_twist_weyl`: the twist of `W_n` as a scalar.
* `QuantumSl2.FundamentalQuotient.gaussSum_twist`: the Gauss sums are
  `τ^± = ∑ s ^ (± n (n + 2)) [n + 1]_q ^ 2`.

For `ℓ = 4`, that is `s ^ 8 = -1`, there are three simple objects, of dimensions `1`,
`[2]_q = s ^ 2 + s ^ (-2)` with `[2]_q ^ 2 = 2`, and `1`, and of twists `1`, `s ^ 3`, `-1`:

* `QuantumSl2.FundamentalQuotient.isModular_twist_four`: the category is modular;
* `QuantumSl2.FundamentalQuotient.premodularDim_twist_four`: the dimension is `4`;
* `QuantumSl2.FundamentalQuotient.gaussSum_twist_four`: the Gauss sums are `τ^± = 2 s ^ (± 3)`;
* `QuantumSl2.FundamentalQuotient.centralCharge_twist_four`: the central charge with respect to
  an embedding `φ` is `φ(s) ^ 3`, a primitive 16th root of unity;
* `QuantumSl2.FundamentalQuotient.isPositiveTwist_twist_four_iff`: the twist is positive for `φ`
  exactly when `φ(s ^ 2 + s ^ (-2))` is the positive square root of `2`.

Over the complex numbers, for `s = exp(2πi a/16)` with `a` odd:

* `QuantumSl2.FundamentalQuotient.centralCharge_twist_of_eq_exp`,
  `QuantumSl2.FundamentalQuotient.additiveCentralCharge_twist_of_eq_exp`: the central charge is
  `ξ = exp(2πi 3a/16)`, that is `c = 3a/2` modulo `8`;
* `QuantumSl2.FundamentalQuotient.isPositiveTwist_twist_of_eq_exp_iff`: the twist is positive
  exactly when `cos(πa/4) > 0`.
-/

namespace QuantumSl2

open CategoryTheory MonoidalCategory TensorCat QuantumGroup

universe u

variable {k : Type u} [Field k]

namespace FundamentalQuotient

variable {s : kˣ} {ℓ : ℕ}

section RootOfUnity

variable (hℓ : 2 ≤ ℓ) (hs : IsPrimitiveRoot ((s : k) ^ 4) ℓ)

include hℓ hs

/-- The twist of the image `W_n`, `n + 1 < ℓ`, of a Weyl module in the quotient category, as a
scalar, is `s ^ (n (n + 2))`. -/
theorem twistScalar_twist_weyl {n : ℕ} (hn : n + 1 < ℓ)
    (h : IsFundamentalSummand (s ^ 2) (weylModule (s ^ 2) n)) :
    twistScalar k (twist s) (weyl s n h) = (s : k) ^ (n * (n + 2)) := by
  have := simple_weyl hℓ hs hn h
  unfold twistScalar
  rw [twist_hom_app_weyl]
  exact endScalar_smul_id k (id_nonzero (weyl s n h)) _

/-- The Gauss sums of the quotient category for its twist are the sums
`τ^± = ∑ s ^ (± n (n + 2)) [n + 1]_q ^ 2` over `n = 0, …, ℓ - 2`. -/
theorem gaussSum_twist (ε : ℤˣ) :
    gaussSum k (twist s) ε =
      ∑ i ∈ Finset.range (ℓ - 1),
        ((s : k) ^ (i * (i + 2))) ^ (ε : ℤ) * qInt (s ^ 2) ((i : ℤ) + 1) ^ 2 := by
  have hC : IsPremodular k (twist s) := ⟨isFusion hℓ hs, isRibbon_twist hℓ hs⟩
  have : ∀ i : Fin (ℓ - 1), Simple (weylSeq hℓ hs i) := fun i =>
    simple_weylSeq hℓ hs i (by omega)
  rw [hC.gaussSum_eq_sum_of_complete k (fun i : Fin (ℓ - 1) => weylSeq hℓ hs i)
    (fun i j hij => Fin.ext (eq_of_nonempty_weylSeq_iso hℓ hs i j (by omega) (by omega) hij))
    (fun X hX => by
      obtain ⟨n, hn, e⟩ := exists_weylSeq_iso_of_simple hℓ hs X hX
      exact ⟨⟨n, by omega⟩, e⟩) ε,
    ← Fin.sum_univ_eq_sum_range (fun i : ℕ =>
      ((s : k) ^ (i * (i + 2))) ^ (ε : ℤ) * qInt (s ^ 2) ((i : ℤ) + 1) ^ 2)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := isFundamentalSummand_weylModule_of_lt hℓ hs (show (i : ℕ) < ℓ by omega)
  rw [weylSeq_eq hℓ hs (by omega) hi, ribbonScalarDim_twist_weyl hℓ hs hi,
    twistScalar_twist_weyl hℓ hs (by omega) hi]

/-- The twist of the quotient category is positive for an embedding `φ` exactly when `φ` maps
the quantum integers `[1]_q, …, [ℓ - 1]_q`, the dimensions of the simple objects, to positive
real numbers. -/
theorem isPositiveTwist_twist_iff (φ : k →+* ℂ) :
    IsPositiveTwist φ (twist s) ↔
      ∀ i < ℓ - 1, ∃ r : ℝ, 0 < r ∧ φ (qInt (s ^ 2) ((i : ℤ) + 1)) = (r : ℂ) := by
  have hC : IsPremodular k (twist s) := ⟨isFusion hℓ hs, isRibbon_twist hℓ hs⟩
  have : ∀ i : Fin (ℓ - 1), Simple (weylSeq hℓ hs i) := fun i =>
    simple_weylSeq hℓ hs i (by omega)
  rw [isPositiveTwist_iff_of_complete (fun i : Fin (ℓ - 1) => weylSeq hℓ hs i)
    (fun X hX => by
      obtain ⟨n, hn, e⟩ := exists_weylSeq_iso_of_simple hℓ hs X hX
      exact ⟨⟨n, by omega⟩, e⟩) φ (twist s)]
  have key : ∀ i : Fin (ℓ - 1), ribbonScalarDim k (twist s) (weylSeq hℓ hs i) =
      qInt (s ^ 2) (((i : ℕ) : ℤ) + 1) := fun i => by
    have hi := isFundamentalSummand_weylModule_of_lt hℓ hs (show (i : ℕ) < ℓ by omega)
    rw [weylSeq_eq hℓ hs (by omega) hi, ribbonScalarDim_twist_weyl hℓ hs hi]
  simp only [key]
  exact ⟨fun h i hi => h.2 ⟨i, hi⟩, fun h => ⟨hC, fun i => h i i.2⟩⟩

end RootOfUnity

section Four

variable (hs : IsPrimitiveRoot ((s : k) ^ 4) 4)

include hs

/-- When `s ^ 4` is a primitive fourth root of unity, `s ^ 8 = -1`. -/
theorem pow_eight_eq_neg_one : (s : k) ^ 8 = -1 := by
  have h := (hs.pow_of_dvd two_ne_zero (by norm_num : 2 ∣ 4)).eq_neg_one_of_two_right
  rw [← h]
  ring

/-- When `s ^ 4` is a primitive fourth root of unity, `s` is a primitive sixteenth root of
unity. -/
theorem isPrimitiveRoot_sixteen : IsPrimitiveRoot (s : k) 16 := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by rw [show 16 = 4 * 4 from rfl, pow_mul]; exact hs.pow_eq_one, fun l hl => ?_⟩
  obtain ⟨m, rfl⟩ : 4 ∣ l :=
    (hs.pow_eq_one_iff_dvd l).mp (by rw [← pow_mul, mul_comm, pow_mul, hl, one_pow])
  have h2 : 4 ∣ m := (hs.pow_eq_one_iff_dvd m).mp (by rw [← pow_mul]; exact hl)
  exact mul_dvd_mul_left 4 h2

/-- When `q ^ 2 = s ^ 4` is a primitive fourth root of unity, `[2]_q ^ 2 = 2`. -/
theorem qInt_two_sq_of_four : qInt (s ^ 2) 2 ^ 2 = 2 := by
  have h8 := pow_eight_eq_neg_one hs
  have hinv : ((s ^ 2 : kˣ) : k) * (((s ^ 2)⁻¹ : kˣ) : k) = 1 := by simp
  have ha4 : ((s ^ 2 : kˣ) : k) ^ 4 = -1 := by
    rw [← h8]
    push_cast
    ring
  rw [qInt_two]
  linear_combination (2 - ((s ^ 2 : kˣ) : k) ^ 2 *
    (((s ^ 2 : kˣ) : k) * (((s ^ 2)⁻¹ : kˣ) : k) + 1)) * hinv +
    (((s ^ 2)⁻¹ : kˣ) : k) ^ 2 * ha4

/-- When `q ^ 2 = s ^ 4` is a primitive fourth root of unity, `[3]_q = 1`. -/
theorem qInt_three_of_four : qInt (s ^ 2) 3 = 1 := by
  have h := qInt_two_mul (s ^ 2) 2
  rw [show (2 : ℤ) + 1 = 3 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num, qInt_one] at h
  linear_combination qInt_two_sq_of_four hs - h

/-- When `q ^ 2 = s ^ 4` is a primitive fourth root of unity, the dimension of the quotient
category is `1 + [2]_q ^ 2 + [3]_q ^ 2 = 4`. -/
theorem premodularDim_twist_four : premodularDim k (twist s) = 4 := by
  rw [premodularDim_twist (by norm_num) hs, show 4 - 1 = 3 from rfl, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, show ((0 : ℕ) : ℤ) + 1 = 1 by norm_num,
    show ((1 : ℕ) : ℤ) + 1 = 2 by norm_num, show ((2 : ℕ) : ℤ) + 1 = 3 by norm_num, qInt_one,
    qInt_two_sq_of_four hs, qInt_three_of_four hs]
  norm_num

/-- When `q ^ 2 = s ^ 4` is a primitive fourth root of unity, the Gauss sums of the quotient
category are `τ^± = 1 + 2 s ^ (± 3) + s ^ (± 8) = 2 s ^ (± 3)`. -/
theorem gaussSum_twist_four (ε : ℤˣ) :
    gaussSum k (twist s) ε = 2 * ((s : k) ^ 3) ^ (ε : ℤ) := by
  rw [gaussSum_twist (by norm_num) hs, show 4 - 1 = 3 from rfl, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, show ((0 : ℕ) : ℤ) + 1 = 1 by norm_num,
    show ((1 : ℕ) : ℤ) + 1 = 2 by norm_num, show ((2 : ℕ) : ℤ) + 1 = 3 by norm_num, qInt_one,
    qInt_two_sq_of_four hs, qInt_three_of_four hs, show 2 * (2 + 2) = 8 from rfl,
    pow_eight_eq_neg_one hs, show 0 * (0 + 2) = 0 from rfl, show 1 * (1 + 2) = 3 from rfl,
    pow_zero, one_zpow]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [Units.val_one, zpow_one, zpow_one]
    ring
  · rw [Units.val_neg, Units.val_one, zpow_neg_one, zpow_neg_one, inv_neg, inv_one]
    ring

/-- When `q ^ 2 = s ^ 4` is a primitive fourth root of unity, the quotient category with its
twist is modular: `q ^ 4 = s ^ 8` is `-1`, not `1`. -/
theorem isModular_twist_four : IsModular k (twist s) :=
  isModular_twist (by norm_num) hs fun h =>
    hs.pow_ne_one_of_pos_of_lt two_ne_zero (by norm_num) (by rw [← h]; ring)

/-- When `q ^ 2 = s ^ 4` is a primitive fourth root of unity, the multiplicative central charge
of the quotient category with respect to an embedding `φ` is `φ(s) ^ 3`. -/
theorem centralCharge_twist_four (φ : k →+* ℂ) : centralCharge φ (twist s) = φ (s : k) ^ 3 := by
  have h2 : (2 : k) ≠ 0 := fun h0 => by
    have := congrArg φ h0
    rw [map_ofNat, map_zero] at this
    exact two_ne_zero this
  rw [centralCharge_of_premodularDim_eq_sq φ (twist s) 2
    (by rw [premodularDim_twist_four hs]; norm_num), gaussSum_twist_four hs, ← map_pow]
  congr 1
  rw [Units.val_one, zpow_one, Nat.cast_ofNat, mul_div_cancel_left₀ _ h2]

/-- When `q ^ 2 = s ^ 4` is a primitive fourth root of unity, the multiplicative central charge
`φ(s) ^ 3` of the quotient category is a primitive sixteenth root of unity. -/
theorem isPrimitiveRoot_centralCharge_twist_four (φ : k →+* ℂ) :
    IsPrimitiveRoot (centralCharge φ (twist s)) 16 := by
  rw [centralCharge_twist_four hs φ, ← map_pow]
  exact ((isPrimitiveRoot_sixteen hs).pow_of_coprime 3 (by norm_num)).map_of_injective
    φ.injective

/-- When `q ^ 2 = s ^ 4` is a primitive fourth root of unity, the twist of the quotient
category is positive for an embedding `φ` exactly when `φ` maps `[2]_q = s ^ 2 + s ^ (-2)`, a
square root of `2`, to the positive one. -/
theorem isPositiveTwist_twist_four_iff (φ : k →+* ℂ) :
    IsPositiveTwist φ (twist s) ↔
      φ ((s : k) ^ 2 + ((s : k) ^ 2)⁻¹) = (Real.sqrt 2 : ℝ) := by
  rw [isPositiveTwist_twist_iff (by norm_num) hs φ]
  have h2 : qInt (s ^ 2) 2 = (s : k) ^ 2 + ((s : k) ^ 2)⁻¹ := by
    rw [qInt_two]
    simp
  have hsq : φ ((s : k) ^ 2 + ((s : k) ^ 2)⁻¹) ^ 2 = 2 := by
    rw [← h2, ← map_pow, qInt_two_sq_of_four hs, map_ofNat]
  constructor
  · intro h
    obtain ⟨r, hr, hr'⟩ := h 1 (by norm_num)
    rw [show ((1 : ℕ) : ℤ) + 1 = 2 by norm_num, h2] at hr'
    rw [hr'] at hsq ⊢
    have h3 : r ^ 2 = 2 := by exact_mod_cast hsq
    rw [← h3, Real.sqrt_sq hr.le]
  · intro h i hi
    have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi3 with rfl | rfl | rfl
    · exact ⟨1, one_pos, by simp⟩
    · refine ⟨Real.sqrt 2, Real.sqrt_pos.2 two_pos, ?_⟩
      rw [show ((1 : ℕ) : ℤ) + 1 = 2 by norm_num, h2, h]
    · refine ⟨1, one_pos, ?_⟩
      rw [show ((2 : ℕ) : ℤ) + 1 = 3 by norm_num, qInt_three_of_four hs]
      simp

end Four

section Complex

open Complex

variable {s : ℂˣ} {a : ℕ}

/-- For `s = exp(2πi a/16)` with `a` odd, `s ^ 4` is a primitive fourth root of unity. -/
theorem isPrimitiveRoot_pow_four_of_eq_exp (ha : Odd a)
    (hs : (s : ℂ) = exp (2 * Real.pi * I * a / 16)) : IsPrimitiveRoot ((s : ℂ) ^ 4) 4 := by
  have h := isPrimitiveRoot_exp_of_coprime a 4 (by norm_num)
    (Nat.Coprime.pow_right 2 (Nat.coprime_two_right.mpr ha))
  have e : (s : ℂ) ^ 4 = exp (2 * Real.pi * I * ((a : ℂ) / ((4 : ℕ) : ℂ))) := by
    rw [hs, ← exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [e]
  exact h

/-- For `s = exp(2πi a/16)` with `a` odd, the quotient category of quantum `sl₂` with its twist
is modular. -/
theorem isModular_twist_of_eq_exp (ha : Odd a)
    (hs : (s : ℂ) = exp (2 * Real.pi * I * a / 16)) : IsModular ℂ (twist s) :=
  isModular_twist_four (isPrimitiveRoot_pow_four_of_eq_exp ha hs)

/-- For `s = exp(2πi a/16)` with `a` odd, the multiplicative central charge of the quotient
category of quantum `sl₂` is `s ^ 3 = exp(2πi 3a/16)`. -/
theorem centralCharge_twist_of_eq_exp (ha : Odd a)
    (hs : (s : ℂ) = exp (2 * Real.pi * I * a / 16)) :
    centralCharge (RingHom.id ℂ) (twist s) = exp (2 * Real.pi * I * (3 * a) / 16) := by
  rw [centralCharge_twist_four (isPrimitiveRoot_pow_four_of_eq_exp ha hs), RingHom.id_apply, hs,
    ← exp_nat_mul]
  congr 1
  push_cast
  ring

/-- For `s = exp(2πi a/16)` with `a` odd, the additive central charge of the quotient category
of quantum `sl₂` is `c = 3a/2` modulo `8`. -/
theorem additiveCentralCharge_twist_of_eq_exp (ha : Odd a)
    (hs : (s : ℂ) = exp (2 * Real.pi * I * a / 16)) :
    additiveCentralCharge (twist s) = (((3 * a / 2 : ℚ) : ℚ) : AddCircle (8 : ℚ)) := by
  apply additiveCentralCharge_eq_of_chargePhase_eq
  rw [chargePhase_coe, centralCharge_twist_of_eq_exp ha hs]
  congr 1
  push_cast
  ring

/-- For `s = exp(2πi a/16)` with `a` odd, the twist of the quotient category of quantum `sl₂`
is positive exactly when the dimension `[2]_q = 2 cos(πa/4)` of the fundamental object is
positive. -/
theorem isPositiveTwist_twist_of_eq_exp_iff (ha : Odd a)
    (hs : (s : ℂ) = exp (2 * Real.pi * I * a / 16)) :
    IsPositiveTwist (RingHom.id ℂ) (twist s) ↔ 0 < Real.cos (Real.pi * a / 4) := by
  have h4 := isPrimitiveRoot_pow_four_of_eq_exp ha hs
  have e : (s : ℂ) ^ 2 + ((s : ℂ) ^ 2)⁻¹ = ((2 * Real.cos (Real.pi * a / 4) : ℝ) : ℂ) := by
    rw [ofReal_mul, ofReal_cos, ofReal_ofNat, two_cos, hs, ← exp_nat_mul, ← exp_neg]
    congr 2
    · push_cast
      ring
    · push_cast
      ring
  have hsq : (2 * Real.cos (Real.pi * a / 4)) ^ 2 = 2 := by
    have h2 : qInt (s ^ 2) 2 = (s : ℂ) ^ 2 + ((s : ℂ) ^ 2)⁻¹ := by
      rw [qInt_two]
      simp
    have h3 := qInt_two_sq_of_four h4
    rw [h2, e] at h3
    exact_mod_cast h3
  rw [isPositiveTwist_twist_four_iff h4, RingHom.id_apply, e, ofReal_inj]
  constructor
  · intro h
    have h0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
    linarith
  · intro h
    have h0 : Real.sqrt ((2 * Real.cos (Real.pi * a / 4)) ^ 2) =
        2 * Real.cos (Real.pi * a / 4) := Real.sqrt_sq (by linarith)
    rw [hsq] at h0
    exact h0.symm

end Complex

end FundamentalQuotient

end QuantumSl2
