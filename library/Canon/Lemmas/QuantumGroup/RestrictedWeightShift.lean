/-
Divided powers shift the weights of representations of the restricted quantum group.
-/
import Canon.Lemmas.QuantumGroup.RestrictedCommutation

/-!
# Divided powers and weights

* `QuantumGroup.KBinomial.kBinom_mul_dividedPower_E`,
  `QuantumGroup.KBinomial.kBinom_mul_dividedPower_F`: in an algebra with elements `E`, `F`, `K`
  subject to `K E = v² E K` and `K F = v⁻² F K`, moving a divided power `E^(r)` (`F^(r)`) to
  the left of `[K; c choose t]` raises (lowers) `c` by `2 r`.
* `QuantumGroup.RestrictedUq.kBinomial_mul_E`, `QuantumGroup.RestrictedUq.kBinomial_mul_F`: the
  same in the restricted quantum group, at every unit of every commutative ring.
* `QuantumGroup.RestrictedUq.E_apply_mem_weightSpace`,
  `QuantumGroup.RestrictedUq.F_apply_mem_weightSpace`: in rank one the divided power `E^(r)`
  sends vectors of weight `m` to vectors of weight `m + 2 r`, and `F^(r)` to weight `m - 2 r`.
-/

namespace QuantumGroup

namespace KBinomial

section Generic

variable {k U : Type*} [Field k] [Ring U] [Algebra k U] {v : kˣ} {E F K K' : U}

/-- Moving `F` to the left of `[K; c choose t]` lowers `c` by two. -/
theorem kBinom_mul_F (hKK' : K * K' = 1) (hK'K : K' * K = 1)
    (hKF : K * F = (v : k) ^ (-2 : ℤ) • (F * K)) (c : ℤ) (t : ℕ) :
    kBinom v K K' c t * F = F * kBinom v K K' (c - 2) t := by
  induction t with
  | zero => simp [kBinom]
  | succ t ih =>
    have e : c - 2 - (t : ℤ) = c - (t : ℤ) - 2 := by ring
    rw [kBinom, kBinom, mul_assoc, smul_mul_assoc, kBracket_mul_F hKK' hK'K hKF, ← e,
      ← mul_smul_comm, ← mul_assoc, ih, mul_assoc]

/-- Moving a power of `E` to the left of `[K; c choose t]` raises `c` by twice the exponent. -/
theorem kBinom_mul_pow_E (hKK' : K * K' = 1) (hK'K : K' * K = 1)
    (hKE : K * E = (v : k) ^ (2 : ℤ) • (E * K)) (c : ℤ) (t r : ℕ) :
    kBinom v K K' c t * E ^ r = E ^ r * kBinom v K K' (c + 2 * r) t := by
  induction r generalizing c with
  | zero => simp
  | succ r ih =>
    have e : c + 2 * ((r + 1 : ℕ) : ℤ) - 2 = c + 2 * (r : ℤ) := by push_cast; ring
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, mul_assoc, E_mul_kBinom hKK' hK'K hKE, e]

/-- Moving a power of `F` to the left of `[K; c choose t]` lowers `c` by twice the exponent. -/
theorem kBinom_mul_pow_F (hKK' : K * K' = 1) (hK'K : K' * K = 1)
    (hKF : K * F = (v : k) ^ (-2 : ℤ) • (F * K)) (c : ℤ) (t r : ℕ) :
    kBinom v K K' c t * F ^ r = F ^ r * kBinom v K K' (c - 2 * r) t := by
  induction r generalizing c with
  | zero => simp
  | succ r ih =>
    have e : c - 2 - 2 * (r : ℤ) = c - 2 * ((r + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [pow_succ', ← mul_assoc, kBinom_mul_F hKK' hK'K hKF, mul_assoc, ih, e, mul_assoc]

/-- `[K; c choose t] E^(r) = E^(r) [K; c + 2 r choose t]`. -/
theorem kBinom_mul_dividedPower_E (hKK' : K * K' = 1) (hK'K : K' * K = 1)
    (hKE : K * E = (v : k) ^ (2 : ℤ) • (E * K)) (c : ℤ) (t r : ℕ) :
    kBinom v K K' c t * dividedPowerB v E r =
      dividedPowerB v E r * kBinom v K K' (c + 2 * r) t := by
  rw [dividedPowerB, mul_smul_comm, kBinom_mul_pow_E hKK' hK'K hKE, smul_mul_assoc]

/-- `[K; c choose t] F^(r) = F^(r) [K; c - 2 r choose t]`. -/
theorem kBinom_mul_dividedPower_F (hKK' : K * K' = 1) (hK'K : K' * K = 1)
    (hKF : K * F = (v : k) ^ (-2 : ℤ) • (F * K)) (c : ℤ) (t r : ℕ) :
    kBinom v K K' c t * dividedPowerB v F r =
      dividedPowerB v F r * kBinom v K K' (c - 2 * r) t := by
  rw [dividedPowerB, mul_smul_comm, kBinom_mul_pow_F hKK' hK'K hKF, smul_mul_assoc]

end Generic

end KBinomial

namespace RestrictedUq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}

section Relations

variable (R : LatticeDatum C Λ) (B : Type*) [CommRing B] (ζ : Bˣ)

/-- In the restricted quantum group, at every unit `ζ`:
`[K_i; c choose t] E_i^(r) = E_i^(r) [K_i; c + 2 r choose t]`. -/
theorem kBinomial_mul_E (i : I) (c : ℤ) (t r : ℕ) :
    kBinomial R B ζ i c t * E R B ζ i r = E R B ζ i r * kBinomial R B ζ i (c + 2 * r) t := by
  have hv : ∀ n : ℕ, n ≠ 0 → (genericParameter ℚ ^ C.d i) ^ n ≠ 1 :=
    Uq.pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl (C.d_pos i).ne'
  let e : ℕ → Uq.lusztigForm ℤ ℚ R := fun n =>
    ⟨dividedPowerB ((genericParameter ℚ) ^ C.d i) (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) n,
      Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, n, rfl⟩))⟩
  let β : ℤ → ℕ → Uq.lusztigForm ℤ ℚ R := fun c s =>
    ⟨kBinom ((genericParameter ℚ) ^ C.d i)
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i))
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i)) c s,
      Uq.kBinom_mem_lusztigForm_laurent (genericParameter ℚ) R ℤ i hv c s⟩
  have key : β c t * e r = e r * β (c + 2 * r) t :=
    Subtype.ext (KBinomial.kBinom_mul_dividedPower_E (Uq.K_mul_K_neg _) (Uq.K_neg_mul_K _)
      (Uq.K_root_mul_E (genericParameter ℚ) R i) c t r)
  have h := congrArg (ofLusztigForm R B ζ) key
  rw [map_mul, map_mul] at h
  exact h

/-- In the restricted quantum group, at every unit `ζ`:
`[K_i; c choose t] F_i^(r) = F_i^(r) [K_i; c - 2 r choose t]`. -/
theorem kBinomial_mul_F (i : I) (c : ℤ) (t r : ℕ) :
    kBinomial R B ζ i c t * F R B ζ i r = F R B ζ i r * kBinomial R B ζ i (c - 2 * r) t := by
  have hv : ∀ n : ℕ, n ≠ 0 → (genericParameter ℚ ^ C.d i) ^ n ≠ 1 :=
    Uq.pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl (C.d_pos i).ne'
  let f : ℕ → Uq.lusztigForm ℤ ℚ R := fun n =>
    ⟨dividedPowerB ((genericParameter ℚ) ^ C.d i) (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) n,
      Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, n, rfl⟩))⟩
  let β : ℤ → ℕ → Uq.lusztigForm ℤ ℚ R := fun c s =>
    ⟨kBinom ((genericParameter ℚ) ^ C.d i)
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i))
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i)) c s,
      Uq.kBinom_mem_lusztigForm_laurent (genericParameter ℚ) R ℤ i hv c s⟩
  have key : β c t * f r = f r * β (c - 2 * r) t :=
    Subtype.ext (KBinomial.kBinom_mul_dividedPower_F (Uq.K_mul_K_neg _) (Uq.K_neg_mul_K _)
      (Uq.K_root_mul_F (genericParameter ℚ) R i) c t r)
  have h := congrArg (ofLusztigForm R B ζ) key
  rw [map_mul, map_mul] at h
  exact h

end Relations

section Weight

variable [Unique I] {B : Type*} [CommRing B] {ζ : Bˣ} {V : Type*} [AddCommGroup V] [Module B V]
  {ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V}

/-- In rank one the divided power `E^(r)` sends a vector of weight `m` to a vector of weight
`m + 2 r`. -/
theorem E_apply_mem_weightSpace {x : I → ℤ} {v : V} (hv : v ∈ weightSpace ρ x) (r : ℕ) :
    ρ (E (RootDatum.rootLattice C) B ζ default r) v ∈
      weightSpace ρ (fun _ => x default + 2 * (r : ℤ)) := by
  intro i
  obtain rfl := Unique.eq_default i
  refine ⟨?_, fun t => ?_⟩
  · rw [← Module.End.mul_apply, ← map_mul, K_mul_E, map_smul, LinearMap.smul_apply, map_mul,
      Module.End.mul_apply, (hv default).1, map_smul, smul_smul]
    congr 1
    rw [LatticeDatum.pairing_root, C.cartan_diag, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    congr 1
    rw [zpow_mul, zpow_natCast, ← zpow_natCast ((ζ ^ C.d default) ^ (2 : ℤ)) r, ← zpow_mul,
      ← zpow_add]
    congr 1
    ring
  · rw [← Module.End.mul_apply, ← map_mul, kBinomial_mul_E, map_mul, Module.End.mul_apply,
      kBinomial_apply_of_mem_weightSpace hv, map_smul]
    congr 2
    ring

/-- In rank one the divided power `F^(r)` sends a vector of weight `m` to a vector of weight
`m - 2 r`. -/
theorem F_apply_mem_weightSpace {x : I → ℤ} {v : V} (hv : v ∈ weightSpace ρ x) (r : ℕ) :
    ρ (F (RootDatum.rootLattice C) B ζ default r) v ∈
      weightSpace ρ (fun _ => x default - 2 * (r : ℤ)) := by
  intro i
  obtain rfl := Unique.eq_default i
  refine ⟨?_, fun t => ?_⟩
  · rw [← Module.End.mul_apply, ← map_mul, K_mul_F, map_smul, LinearMap.smul_apply, map_mul,
      Module.End.mul_apply, (hv default).1, map_smul, smul_smul]
    congr 1
    rw [LatticeDatum.pairing_root, C.cartan_diag, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    congr 1
    rw [← mul_neg, zpow_mul, zpow_natCast, ← zpow_natCast ((ζ ^ C.d default) ^ (-2 : ℤ)) r,
      ← zpow_mul, ← zpow_add]
    congr 1
    ring
  · rw [← Module.End.mul_apply, ← map_mul, kBinomial_mul_F, map_mul, Module.End.mul_apply,
      kBinomial_apply_of_mem_weightSpace hv, map_smul]
    congr 2
    ring

end Weight

end RestrictedUq

end QuantumGroup
