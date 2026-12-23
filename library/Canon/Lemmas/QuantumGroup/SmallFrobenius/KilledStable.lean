/-
The vectors fixed by the small quantum group form a submodule.
-/
import Canon.Lemmas.QuantumGroup.SmallFrobenius.OrderRelations
import Canon.Lemmas.QuantumGroup.RestrictedCharacter

/-!
# The fixed vectors of the small quantum group in a module

At roots of unity `ζ_i` of odd order `ℓ`, the vectors of a module that are killed by all `E_i`,
`F_i` and fixed by all `K_μ` form a subspace that is stable under the whole restricted quantum
group; the action on it kills the first divided powers.

* `QuantumGroup.RestrictedUq.fixedVectors`: the subspace.
* `QuantumGroup.RestrictedUq.apply_mem_fixedVectors`: its stability.
* `QuantumGroup.RestrictedUq.killsSmall_fixedAction`: the action on it.
-/

noncomputable section

namespace QuantumGroup.RestrictedUq

open Finset

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {R : LatticeDatum C Λ}
  {k : Type*} [Field k] {ζ : kˣ} {W : Type*} [AddCommGroup W] [Module k W]
  (ρ : RestrictedUq R k ζ →ₐ[k] Module.End k W)

/-- The vectors killed by the `E_i` and `F_i` and fixed by the `K_μ`. -/
def fixedVectors : Submodule k W :=
  (⨅ i, LinearMap.ker (ρ (E R k ζ i 1))) ⊓ (⨅ i, LinearMap.ker (ρ (F R k ζ i 1))) ⊓
    ⨅ μ, LinearMap.eqLocus (ρ (K R k ζ μ)) LinearMap.id

/-- Membership in the fixed vectors. -/
theorem mem_fixedVectors {w : W} :
    w ∈ fixedVectors ρ ↔ (∀ i, ρ (E R k ζ i 1) w = 0) ∧ (∀ i, ρ (F R k ζ i 1) w = 0) ∧
      ∀ μ, ρ (K R k ζ μ) w = w := by
  simp only [fixedVectors, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.mem_eqLocus, LinearMap.id_apply, and_assoc]

variable {ρ} {ℓ : ℕ} (hl : 1 < ℓ) (hodd : Odd ℓ)
  (hprim : ∀ i, IsPrimitiveRoot (ζ ^ C.d i) ℓ)
include hodd hprim

/-- The `E_i^(n)` with `0 < n < ℓ` kill the fixed vectors. -/
theorem E_lt_apply_eq_zero {w : W} (hw : w ∈ fixedVectors ρ) (i : I) {n : ℕ} (h0 : n ≠ 0)
    (hn : n < ℓ) : ρ (E R k ζ i n) w = 0 := by
  have hu := qFactorial_ne_zero_of_isPrimitiveRoot _ hodd (hprim i) hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have h := congrArg (fun a => ρ a w) (E_one_pow R k ζ i (m + 1))
  rw [pow_succ, map_mul, Module.End.mul_apply, ((mem_fixedVectors ρ).1 hw).1, map_zero, map_smul,
    LinearMap.smul_apply] at h
  exact (smul_eq_zero.1 h.symm).resolve_left hu

/-- The `F_i^(n)` with `0 < n < ℓ` kill the fixed vectors. -/
theorem F_lt_apply_eq_zero {w : W} (hw : w ∈ fixedVectors ρ) (i : I) {n : ℕ} (h0 : n ≠ 0)
    (hn : n < ℓ) : ρ (F R k ζ i n) w = 0 := by
  have hu := qFactorial_ne_zero_of_isPrimitiveRoot _ hodd (hprim i) hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have h := congrArg (fun a => ρ a w) (F_one_pow R k ζ i (m + 1))
  rw [pow_succ, map_mul, Module.End.mul_apply, ((mem_fixedVectors ρ).1 hw).2.1, map_zero,
    map_smul, LinearMap.smul_apply] at h
  exact (smul_eq_zero.1 h.symm).resolve_left hu

include hl

/-- The binomial elements `[K_i; c choose 1]` act on a fixed vector by a scalar. -/
theorem exists_kBinomial_one_apply {w : W} (hw : w ∈ fixedVectors ρ) (i : I) (c : ℤ) :
    ∃ a : k, ρ (kBinomial R k ζ i c 1) w = a • w := by
  have hne := val_sub_val_inv_ne_zero_of_isPrimitiveRoot _ hl hodd (hprim i)
  have h := congrArg (fun a => ρ a w) (sub_inv_smul_kBinomial_one R k ζ i c)
  simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
    ((mem_fixedVectors ρ).1 hw).2.2, ← sub_smul] at h
  refine ⟨(((ζ ^ C.d i : kˣ) : k) - (((ζ ^ C.d i)⁻¹ : kˣ) : k))⁻¹ *
    ((((ζ ^ C.d i) ^ c : kˣ) : k) - (((ζ ^ C.d i) ^ (-c) : kˣ) : k)), ?_⟩
  rw [← inv_smul_smul₀ hne (ρ (kBinomial R k ζ i c 1) w), h, smul_smul]

variable (hζ : ζ ^ ℓ = 1) (hS : ∀ i j, i ≠ j → C.serreExp i j ≤ ℓ)

omit hl hodd hprim in
include hζ in
/-- The `E_i^(ℓ)` commute with the `K_μ`. -/
theorem K_mul_E_order (μ : Λ) (i : I) :
    K R k ζ μ * E R k ζ i ℓ = E R k ζ i ℓ * K R k ζ μ := by
  rw [K_mul_E, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
    zpow_natCast, hζ, one_zpow, Units.val_one, one_smul]

omit hl hodd hprim in
include hζ in
/-- The `F_i^(ℓ)` commute with the `K_μ`. -/
theorem K_mul_F_order (μ : Λ) (i : I) :
    K R k ζ μ * F R k ζ i ℓ = F R k ζ i ℓ * K R k ζ μ := by
  rw [K_mul_F, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
    zpow_natCast, hζ, one_zpow, Units.val_one, one_smul]

include hζ hS

/-- `E_i^(ℓ)` preserves the fixed vectors. -/
theorem E_order_mem_fixedVectors {w : W} (hw : w ∈ fixedVectors ρ) (i : I) :
    ρ (E R k ζ i ℓ) w ∈ fixedVectors ρ := by
  obtain ⟨hE, hF, hK⟩ := (mem_fixedVectors ρ).1 hw
  refine (mem_fixedVectors ρ).2 ⟨fun j => ?_, fun j => ?_, fun μ => ?_⟩
  · by_cases hji : i = j
    · subst hji
      rw [← Module.End.mul_apply, ← map_mul,
        show E R k ζ i 1 * E R k ζ i ℓ = E R k ζ i ℓ * E R k ζ i 1 by
          rw [E_mul_E, E_mul_E, Nat.add_comm 1, ← qBinomial_symm _ (Nat.le_add_right ℓ 1),
            Nat.add_sub_cancel_left],
        map_mul, Module.End.mul_apply, hE, map_zero]
    · have h := congrArg (fun a => ρ a w) (sum_higherSerre_E R k ζ hji (hS i j hji))
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, map_mul,
        Module.End.mul_apply, map_zero, LinearMap.zero_apply] at h
      rw [Finset.sum_eq_single 0] at h
      · simpa [E_zero] using h
      · intro r hr hr0
        rw [Finset.mem_range] at hr
        by_cases hrl : r = ℓ
        · rw [hrl, Nat.sub_self, E_zero, map_one, Module.End.one_apply, hE, map_zero, smul_zero]
        · rw [E_lt_apply_eq_zero hodd hprim hw i (by omega) (by omega), map_zero, map_zero,
            smul_zero]
      · exact fun h' => absurd (Finset.mem_range.2 (Nat.succ_pos _)) h'
  · by_cases hji : i = j
    · subst hji
      have h := congrArg (fun a => ρ a w) (E_mul_F R k ζ i ℓ 1)
      rw [min_eq_right hl.le] at h
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, map_add, map_mul,
        LinearMap.add_apply, Module.End.mul_apply, Nat.sub_zero, Nat.sub_self, kBinomial_zero,
        F_zero, map_one, Module.End.one_apply, hF, map_zero,
        E_lt_apply_eq_zero hodd hprim hw i (show ℓ - 1 ≠ 0 by omega) (by omega), add_zero] at h
      exact h.symm
    · rw [← Module.End.mul_apply, ← map_mul, ← (commute_E_F R k ζ hji ℓ 1).eq, map_mul,
        Module.End.mul_apply, hF, map_zero]
  · rw [← Module.End.mul_apply, ← map_mul, K_mul_E_order hζ, map_mul,
      Module.End.mul_apply, hK]

/-- `F_i^(ℓ)` preserves the fixed vectors. -/
theorem F_order_mem_fixedVectors {w : W} (hw : w ∈ fixedVectors ρ) (i : I) :
    ρ (F R k ζ i ℓ) w ∈ fixedVectors ρ := by
  obtain ⟨hE, hF, hK⟩ := (mem_fixedVectors ρ).1 hw
  refine (mem_fixedVectors ρ).2 ⟨fun j => ?_, fun j => ?_, fun μ => ?_⟩
  · by_cases hji : j = i
    · subst hji
      obtain ⟨a, ha⟩ := exists_kBinomial_one_apply hl hodd hprim hw j (2 - 1 - (ℓ : ℤ))
      have h := congrArg (fun a => ρ a w) (E_mul_F R k ζ j 1 ℓ)
      rw [min_eq_left hl.le] at h
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, map_add, map_mul,
        LinearMap.add_apply, Module.End.mul_apply, Nat.sub_zero, Nat.sub_self, kBinomial_zero,
        E_zero, hE, map_zero, Nat.cast_one, mul_one] at h
      rw [h, ha, map_smul,
        F_lt_apply_eq_zero hodd hprim hw j (show ℓ - 1 ≠ 0 by omega) (by omega), smul_zero]
    · rw [← Module.End.mul_apply, ← map_mul, (commute_E_F R k ζ hji 1 ℓ).eq, map_mul,
        Module.End.mul_apply, hE, map_zero]
  · by_cases hji : i = j
    · subst hji
      rw [← Module.End.mul_apply, ← map_mul,
        show F R k ζ i 1 * F R k ζ i ℓ = F R k ζ i ℓ * F R k ζ i 1 by
          rw [F_mul_F, F_mul_F, Nat.add_comm 1, ← qBinomial_symm _ (Nat.le_add_right ℓ 1),
            Nat.add_sub_cancel_left],
        map_mul, Module.End.mul_apply, hF, map_zero]
    · have h := congrArg (fun a => ρ a w) (sum_higherSerre_F R k ζ hji (hS i j hji))
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, map_mul,
        Module.End.mul_apply, map_zero, LinearMap.zero_apply] at h
      rw [Finset.sum_eq_single 0] at h
      · simpa [F_zero] using h
      · intro r hr hr0
        rw [Finset.mem_range] at hr
        by_cases hrl : r = ℓ
        · rw [hrl, Nat.sub_self, F_zero, map_one, Module.End.one_apply, hF, map_zero, smul_zero]
        · rw [F_lt_apply_eq_zero hodd hprim hw i (by omega) (by omega), map_zero, map_zero,
            smul_zero]
      · exact fun h' => absurd (Finset.mem_range.2 (Nat.succ_pos _)) h'
  · rw [← Module.End.mul_apply, ← map_mul, K_mul_F_order hζ, map_mul,
      Module.End.mul_apply, hK]

variable [CharZero k]

/-- The fixed vectors are stable under the restricted quantum group. -/
theorem apply_mem_fixedVectors (u : RestrictedUq R k ζ) {w : W} (hw : w ∈ fixedVectors ρ) :
    ρ u w ∈ fixedVectors ρ := by
  have hpos : 0 < ℓ := lt_trans one_pos hl
  have hord : ∀ (i : I) (m : ℕ), ∀ w ∈ fixedVectors ρ,
      ρ (E R k ζ i (ℓ * m)) w ∈ fixedVectors ρ ∧ ρ (F R k ζ i (ℓ * m)) w ∈ fixedVectors ρ := by
    intro i m
    induction m with
    | zero => intro w hw; simp [E_zero, F_zero, hw]
    | succ m ih =>
      intro w hw
      have hne : ((m + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.2 m.succ_ne_zero
      have hq : qBinomial (ζ ^ C.d i) (ℓ + ℓ * m) ℓ = ((m + 1 : ℕ) : k) := by
        rw [← qBinomial_mul_order_add (hprim i) hl hodd (m + 1) hpos]
        congr 1
        ring
      constructor
      · have h := congrArg (fun a => ρ a w) (E_mul_E R k ζ i ℓ (ℓ * m))
        simp only [map_mul, map_smul, Module.End.mul_apply, LinearMap.smul_apply, hq] at h
        rw [show ℓ * (m + 1) = ℓ + ℓ * m by ring, ← inv_smul_smul₀ hne (ρ _ w), ← h]
        exact Submodule.smul_mem _ _ (E_order_mem_fixedVectors hl hodd hprim hζ hS (ih w hw).1 i)
      · have h := congrArg (fun a => ρ a w) (F_mul_F R k ζ i ℓ (ℓ * m))
        simp only [map_mul, map_smul, Module.End.mul_apply, LinearMap.smul_apply, hq] at h
        rw [show ℓ * (m + 1) = ℓ + ℓ * m by ring, ← inv_smul_smul₀ hne (ρ _ w), ← h]
        exact Submodule.smul_mem _ _ (F_order_mem_fixedVectors hl hodd hprim hζ hS (ih w hw).2 i)
  have hsplit : ∀ (i : I) (n : ℕ), n % ℓ ≠ 0 → ∀ w ∈ fixedVectors ρ,
      ρ (E R k ζ i n) w = 0 ∧ ρ (F R k ζ i n) w = 0 := by
    intro i n hr w hw
    have hlt := Nat.mod_lt n hpos
    have hq : qBinomial (ζ ^ C.d i) (n % ℓ + ℓ * (n / ℓ)) (n % ℓ) = 1 := by
      rw [Nat.add_comm, qBinomial_mul_order_add_self (hprim i) hl hodd _ hlt]
    constructor
    · have h := congrArg (fun a => ρ a w) (E_mul_E R k ζ i (n % ℓ) (ℓ * (n / ℓ)))
      simp only [map_mul, Module.End.mul_apply, hq, one_smul] at h
      rw [Nat.mod_add_div] at h
      rw [← h]
      exact E_lt_apply_eq_zero hodd hprim (hord i _ w hw).1 i hr hlt
    · have h := congrArg (fun a => ρ a w) (F_mul_F R k ζ i (n % ℓ) (ℓ * (n / ℓ)))
      simp only [map_mul, Module.End.mul_apply, hq, one_smul] at h
      rw [Nat.mod_add_div] at h
      rw [← h]
      exact F_lt_apply_eq_zero hodd hprim (hord i _ w hw).2 i hr hlt
  refine map_mem_of_generators R k ζ ρ (fixedVectors ρ) (fun i n w hw => ?_) (fun i n w hw => ?_)
    (fun μ w hw => ?_) u hw
  · by_cases hr : n % ℓ = 0
    · rw [← Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hr)]
      exact (hord i _ w hw).1
    · rw [(hsplit i n hr w hw).1]
      exact Submodule.zero_mem _
  · by_cases hr : n % ℓ = 0
    · rw [← Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hr)]
      exact (hord i _ w hw).2
    · rw [(hsplit i n hr w hw).2]
      exact Submodule.zero_mem _
  · rw [((mem_fixedVectors ρ).1 hw).2.2]
    exact hw

variable (ρ)

/-- The action of the restricted quantum group on the fixed vectors. -/
def fixedAction : RestrictedUq R k ζ →ₐ[k] Module.End k (fixedVectors ρ) where
  toFun u := (ρ u).restrict fun _ hw => apply_mem_fixedVectors hl hodd hprim hζ hS u hw
  map_one' := LinearMap.ext fun w => Subtype.ext (by simp)
  map_mul' u v := LinearMap.ext fun w => Subtype.ext (by simp)
  map_zero' := LinearMap.ext fun w => Subtype.ext (by simp)
  map_add' u v := LinearMap.ext fun w => Subtype.ext (by simp)
  commutes' c := LinearMap.ext fun w => Subtype.ext (by simp [Module.algebraMap_end_apply])

/-- The action on the fixed vectors kills the first divided powers. -/
theorem killsSmall_fixedAction : KillsSmall (fixedAction ρ hl hodd hprim hζ hS) ℓ :=
  ⟨hl, hodd, hprim,
    fun i => LinearMap.ext fun w => Subtype.ext (((mem_fixedVectors ρ).1 w.2).1 i),
    fun i => LinearMap.ext fun w => Subtype.ext (((mem_fixedVectors ρ).1 w.2).2.1 i),
    fun μ => LinearMap.ext fun w => Subtype.ext (((mem_fixedVectors ρ).1 w.2).2.2 μ)⟩

end QuantumGroup.RestrictedUq

end
