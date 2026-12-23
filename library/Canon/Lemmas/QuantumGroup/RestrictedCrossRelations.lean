/-
Relations between the generators of two different indices in the restricted quantum group, and
the shift of weights by the divided powers, for every Cartan datum.
-/
import Canon.Lemmas.QuantumGroup.RestrictedWeightShift
import Canon.Lemmas.QuantumGroup.RestrictedCommutation
import Canon.Lemmas.QuantumGroup.Presentation

/-!
# Relations between two indices in the restricted quantum group

Let `U` be the restricted quantum group of lattice data of a Cartan datum `(a i j)` at a unit
`ζ` of a commutative ring.

* `QuantumGroup.RestrictedUq.kBinomial_mul_E_of`, `QuantumGroup.RestrictedUq.kBinomial_mul_F_of`:
  `[K_l; c choose t] E_j^(r) = E_j^(r) [K_l; c + a l j r choose t]` and
  `[K_l; c choose t] F_j^(r) = F_j^(r) [K_l; c - a l j r choose t]`, for all indices `l`, `j`.
* `QuantumGroup.RestrictedUq.commute_E_F`: `E_i^(a)` and `F_j^(b)` commute for `i ≠ j`.
* `QuantumGroup.RestrictedUq.commute_E_E`, `QuantumGroup.RestrictedUq.commute_F_F`: the divided
  powers of `E_i` and `E_j`, and those of `F_i` and `F_j`, commute when `i ≠ j` and `a i j = 0`.
* `QuantumGroup.RestrictedUq.commute_K_root_E`, `QuantumGroup.RestrictedUq.commute_kBinomial_E`
  and the same for `F`: `K_i` and the binomial elements `[K_i; c choose t]` commute with the
  divided powers of `E_j` and `F_j` when `a i j = 0`.
* `QuantumGroup.RestrictedUq.E_apply_mem_weightSpace_add`,
  `QuantumGroup.RestrictedUq.F_apply_mem_weightSpace_sub`: on a module, `E_j^(r)` sends the
  vectors of weight `x` to vectors of weight `x + r α_j` and `F_j^(r)` to vectors of weight
  `x - r α_j`, where `α_j` has the coordinates `a l j`.
-/

namespace QuantumGroup

namespace KBinomial

section Generic

variable {k U : Type*} [Field k] [Ring U] [Algebra k U] {v : kˣ} {X K K' : U}

/-- From `K X = v ^ a X K` and `K K' = 1 = K' K`: `K' X = v ^ (-a) X K'`. -/
theorem K'_mul_of_mul_eq (hKK' : K * K' = 1) (hK'K : K' * K = 1) {a : ℤ}
    (hKX : K * X = (v : k) ^ a • (X * K)) : K' * X = (v : k) ^ (-a) • (X * K') := by
  have hv0 : (v : k) ≠ 0 := v.ne_zero
  have h1 : X * K = (v : k) ^ (-a) • (K * X) := by
    rw [hKX, smul_smul, ← zpow_add₀ hv0, neg_add_cancel, zpow_zero, one_smul]
  calc K' * X = K' * (X * K) * K' := by rw [mul_assoc, mul_assoc, hKK', mul_one]
    _ = (v : k) ^ (-a) • (K' * K * X * K') := by
        rw [h1, mul_smul_comm, smul_mul_assoc, mul_assoc K' K X]
    _ = (v : k) ^ (-a) • (X * K') := by rw [hK'K, one_mul]

/-- Moving `X` to the left of `[K; c]` raises `c` by `a` when `K X = v ^ a X K`. -/
theorem kBracket_mul_of_mul_eq (hKK' : K * K' = 1) (hK'K : K' * K = 1) {a : ℤ}
    (hKX : K * X = (v : k) ^ a • (X * K)) (c : ℤ) :
    kBracket v K K' c * X = X * kBracket v K K' (c + a) := by
  have hv0 : (v : k) ≠ 0 := v.ne_zero
  have h2 := K'_mul_of_mul_eq hKK' hK'K hKX
  have e1 : (v : k) ^ c * (v : k) ^ a = (v : k) ^ (c + a) := (zpow_add₀ hv0 c a).symm
  have e2 : (v : k) ^ (-c) * (v : k) ^ (-a) = (v : k) ^ (-(c + a)) := by
    rw [← zpow_add₀ hv0, neg_add]
  unfold kBracket
  rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_smul_comm, mul_smul_comm,
    smul_mul_assoc, smul_mul_assoc, hKX, h2, smul_smul, smul_smul, e1, e2]

/-- Moving `X` to the left of `[K; c choose t]` raises `c` by `a` when `K X = v ^ a X K`. -/
theorem kBinom_mul_of_mul_eq (hKK' : K * K' = 1) (hK'K : K' * K = 1) {a : ℤ}
    (hKX : K * X = (v : k) ^ a • (X * K)) (c : ℤ) (t : ℕ) :
    kBinom v K K' c t * X = X * kBinom v K K' (c + a) t := by
  induction t with
  | zero => simp [kBinom]
  | succ t ih =>
    have e : c + a - (t : ℤ) = c - (t : ℤ) + a := by ring
    rw [kBinom, kBinom, mul_assoc, smul_mul_assoc, kBracket_mul_of_mul_eq hKK' hK'K hKX, ← e,
      ← mul_smul_comm, ← mul_assoc, ih, mul_assoc]

/-- Moving a power of `X` to the left of `[K; c choose t]` raises `c` by `a` times the exponent
when `K X = v ^ a X K`. -/
theorem kBinom_mul_pow_of_mul_eq (hKK' : K * K' = 1) (hK'K : K' * K = 1) {a : ℤ}
    (hKX : K * X = (v : k) ^ a • (X * K)) (c : ℤ) (t r : ℕ) :
    kBinom v K K' c t * X ^ r = X ^ r * kBinom v K K' (c + a * r) t := by
  induction r generalizing c with
  | zero => simp
  | succ r ih =>
    have e : c + a + a * (r : ℤ) = c + a * ((r + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [pow_succ', ← mul_assoc, kBinom_mul_of_mul_eq hKK' hK'K hKX, mul_assoc, ih, e, mul_assoc]

/-- `[K; c choose t] X^(r) = X^(r) [K; c + a r choose t]` when `K X = v ^ a X K`, for the
divided powers of `X` at any parameter `u`. -/
theorem kBinom_mul_dividedPower_of_mul_eq (u : kˣ) (hKK' : K * K' = 1) (hK'K : K' * K = 1)
    {a : ℤ} (hKX : K * X = (v : k) ^ a • (X * K)) (c : ℤ) (t r : ℕ) :
    kBinom v K K' c t * dividedPowerB u X r =
      dividedPowerB u X r * kBinom v K K' (c + a * r) t := by
  rw [dividedPowerB, mul_smul_comm, kBinom_mul_pow_of_mul_eq hKK' hK'K hKX, smul_mul_assoc]

/-- The divided powers of two commuting elements commute, at any two parameters. -/
theorem commute_dividedPower {X Y : U} (h : Commute X Y) (u w : kˣ) (a b : ℕ) :
    Commute (dividedPowerB u X a) (dividedPowerB w Y b) :=
  ((h.pow_pow a b).smul_left _).smul_right _

end Generic

end KBinomial

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable (k : Type*) [Field k] (q : kˣ) (R : LatticeDatum C Λ)

/-- `K_l E_j = q_l ^ (a l j) E_j K_l`, with `K_l = K (root l)` and `q_l = q ^ d l`. -/
theorem K_root_mul_E_of (l j : I) :
    K k q R (R.root l) * E k q R j =
      ((q ^ C.d l : kˣ) : k) ^ C.cartan l j • (E k q R j * K k q R (R.root l)) := by
  rw [K_mul_E, R.pairing_root, zpow_mul, zpow_natCast, Units.val_zpow_eq_zpow_val]

/-- `K_l F_j = q_l ^ (-a l j) F_j K_l`, with `K_l = K (root l)` and `q_l = q ^ d l`. -/
theorem K_root_mul_F_of (l j : I) :
    K k q R (R.root l) * F k q R j =
      ((q ^ C.d l : kˣ) : k) ^ (-C.cartan l j) • (F k q R j * K k q R (R.root l)) := by
  rw [K_mul_F, R.pairing_root, ← mul_neg, zpow_mul, zpow_natCast, Units.val_zpow_eq_zpow_val]

variable {k q R}

/-- `E_i` and `E_j` commute when `i ≠ j` and `a i j = 0`: the quantum Serre relation of
exponent one. -/
theorem commute_E_E {i j : I} (hij : i ≠ j) (h0 : C.cartan i j = 0) :
    Commute (E k q R i) (E k q R j) := by
  have h := qSerre_E (k := k) (q := q) (R := R) hij
  have hexp : C.serreExp i j = 1 := by rw [CartanDatum.serreExp, h0]; rfl
  rw [hexp, qSerre, Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [pow_zero, one_mul, qBinomial_zero_right, one_smul, pow_one, mul_one, Nat.sub_zero,
    Nat.sub_self, qBinomial_self, neg_smul] at h
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact h)

/-- `F_i` and `F_j` commute when `i ≠ j` and `a i j = 0`: the quantum Serre relation of
exponent one. -/
theorem commute_F_F {i j : I} (hij : i ≠ j) (h0 : C.cartan i j = 0) :
    Commute (F k q R i) (F k q R j) := by
  have h := qSerre_F (k := k) (q := q) (R := R) hij
  have hexp : C.serreExp i j = 1 := by rw [CartanDatum.serreExp, h0]; rfl
  rw [hexp, qSerre, Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [pow_zero, one_mul, qBinomial_zero_right, one_smul, pow_one, mul_one, Nat.sub_zero,
    Nat.sub_self, qBinomial_self, neg_smul] at h
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact h)

end Uq

namespace RestrictedUq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}

section Relations

variable (R : LatticeDatum C Λ) (B : Type*) [CommRing B] (ζ : Bˣ)

/-- In the restricted quantum group, at every unit `ζ` and for all indices `l`, `j`:
`[K_l; c choose t] E_j^(r) = E_j^(r) [K_l; c + a l j r choose t]`. -/
theorem kBinomial_mul_E_of (l j : I) (c : ℤ) (t r : ℕ) :
    kBinomial R B ζ l c t * E R B ζ j r =
      E R B ζ j r * kBinomial R B ζ l (c + C.cartan l j * r) t := by
  have hv : ∀ n : ℕ, n ≠ 0 → (genericParameter ℚ ^ C.d l) ^ n ≠ 1 :=
    Uq.pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl (C.d_pos l).ne'
  let e : ℕ → Uq.lusztigForm ℤ ℚ R := fun n =>
    ⟨dividedPowerB ((genericParameter ℚ) ^ C.d j) (Uq.E (RatFunc ℚ) (genericParameter ℚ) R j) n,
      Algebra.subset_adjoin (Or.inl (Or.inl ⟨j, n, rfl⟩))⟩
  let β : ℤ → ℕ → Uq.lusztigForm ℤ ℚ R := fun c s =>
    ⟨kBinom ((genericParameter ℚ) ^ C.d l)
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root l))
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root l)) c s,
      Uq.kBinom_mem_lusztigForm_laurent (genericParameter ℚ) R ℤ l hv c s⟩
  have key : β c t * e r = e r * β (c + C.cartan l j * r) t :=
    Subtype.ext (KBinomial.kBinom_mul_dividedPower_of_mul_eq _ (Uq.K_mul_K_neg _)
      (Uq.K_neg_mul_K _) (Uq.K_root_mul_E_of (RatFunc ℚ) (genericParameter ℚ) R l j) c t r)
  have h := congrArg (ofLusztigForm R B ζ) key
  rw [map_mul, map_mul] at h
  exact h

/-- In the restricted quantum group, at every unit `ζ` and for all indices `l`, `j`:
`[K_l; c choose t] F_j^(r) = F_j^(r) [K_l; c - a l j r choose t]`. -/
theorem kBinomial_mul_F_of (l j : I) (c : ℤ) (t r : ℕ) :
    kBinomial R B ζ l c t * F R B ζ j r =
      F R B ζ j r * kBinomial R B ζ l (c - C.cartan l j * r) t := by
  have hv : ∀ n : ℕ, n ≠ 0 → (genericParameter ℚ ^ C.d l) ^ n ≠ 1 :=
    Uq.pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl (C.d_pos l).ne'
  let f : ℕ → Uq.lusztigForm ℤ ℚ R := fun n =>
    ⟨dividedPowerB ((genericParameter ℚ) ^ C.d j) (Uq.F (RatFunc ℚ) (genericParameter ℚ) R j) n,
      Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, n, rfl⟩))⟩
  let β : ℤ → ℕ → Uq.lusztigForm ℤ ℚ R := fun c s =>
    ⟨kBinom ((genericParameter ℚ) ^ C.d l)
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root l))
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root l)) c s,
      Uq.kBinom_mem_lusztigForm_laurent (genericParameter ℚ) R ℤ l hv c s⟩
  have key : β c t * f r = f r * β (c - C.cartan l j * r) t := by
    have h := KBinomial.kBinom_mul_dividedPower_of_mul_eq
      (genericParameter ℚ ^ C.d j) (Uq.K_mul_K_neg _) (Uq.K_neg_mul_K _)
      (Uq.K_root_mul_F_of (RatFunc ℚ) (genericParameter ℚ) R l j) c t r
    rw [neg_mul, ← sub_eq_add_neg] at h
    exact Subtype.ext h
  have h := congrArg (ofLusztigForm R B ζ) key
  rw [map_mul, map_mul] at h
  exact h

/-- In the restricted quantum group the divided powers `E_i^(a)` and `F_j^(b)` of two different
indices commute. -/
theorem commute_E_F {i j : I} (hij : i ≠ j) (a b : ℕ) :
    Commute (E R B ζ i a) (F R B ζ j b) := by
  let e : Uq.lusztigForm ℤ ℚ R :=
    ⟨dividedPowerB ((genericParameter ℚ) ^ C.d i) (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) a,
      Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, a, rfl⟩))⟩
  let f : Uq.lusztigForm ℤ ℚ R :=
    ⟨dividedPowerB ((genericParameter ℚ) ^ C.d j) (Uq.F (RatFunc ℚ) (genericParameter ℚ) R j) b,
      Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, b, rfl⟩))⟩
  have key : e * f = f * e :=
    Subtype.ext (KBinomial.commute_dividedPower (Uq.E_mul_F_comm hij) _ _ a b)
  have h := congrArg (ofLusztigForm R B ζ) key
  rw [map_mul, map_mul] at h
  exact h

/-- In the restricted quantum group the divided powers `E_i^(a)` and `E_j^(b)` commute when
`i ≠ j` and `a i j = 0`. -/
theorem commute_E_E {i j : I} (hij : i ≠ j) (h0 : C.cartan i j = 0) (a b : ℕ) :
    Commute (E R B ζ i a) (E R B ζ j b) := by
  let e : I → ℕ → Uq.lusztigForm ℤ ℚ R := fun i n =>
    ⟨dividedPowerB ((genericParameter ℚ) ^ C.d i) (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) n,
      Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, n, rfl⟩))⟩
  have key : e i a * e j b = e j b * e i a :=
    Subtype.ext (KBinomial.commute_dividedPower (Uq.commute_E_E hij h0) _ _ a b)
  have h := congrArg (ofLusztigForm R B ζ) key
  rw [map_mul, map_mul] at h
  exact h

/-- In the restricted quantum group the divided powers `F_i^(a)` and `F_j^(b)` commute when
`i ≠ j` and `a i j = 0`. -/
theorem commute_F_F {i j : I} (hij : i ≠ j) (h0 : C.cartan i j = 0) (a b : ℕ) :
    Commute (F R B ζ i a) (F R B ζ j b) := by
  let f : I → ℕ → Uq.lusztigForm ℤ ℚ R := fun i n =>
    ⟨dividedPowerB ((genericParameter ℚ) ^ C.d i) (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) n,
      Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, n, rfl⟩))⟩
  have key : f i a * f j b = f j b * f i a :=
    Subtype.ext (KBinomial.commute_dividedPower (Uq.commute_F_F hij h0) _ _ a b)
  have h := congrArg (ofLusztigForm R B ζ) key
  rw [map_mul, map_mul] at h
  exact h

/-- `K_i` commutes with the divided powers of `E_j` when `a i j = 0`. -/
theorem commute_K_root_E {i j : I} (h0 : C.cartan i j = 0) (b : ℕ) :
    Commute (K R B ζ (R.root i)) (E R B ζ j b) := by
  rw [Commute, SemiconjBy, K_mul_E, R.pairing_root, h0, mul_zero, zpow_zero, Units.val_one,
    one_pow, one_smul]

/-- The binomial elements `[K_i; c choose t]` commute with the divided powers of `E_j` when
`a i j = 0`. -/
theorem commute_kBinomial_E {i j : I} (h0 : C.cartan i j = 0) (c : ℤ) (t b : ℕ) :
    Commute (kBinomial R B ζ i c t) (E R B ζ j b) := by
  rw [Commute, SemiconjBy, kBinomial_mul_E_of, h0, zero_mul, add_zero]

end Relations

section Weight

variable {B : Type*} [CommRing B] {ζ : Bˣ} {V : Type*} [AddCommGroup V] [Module B V]
  {ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V}

/-- The divided power `E_j^(r)` sends a vector of weight `x` to a vector of weight `x + r α_j`:
the coordinate `l` of the weight grows by `a l j r`. -/
theorem E_apply_mem_weightSpace_add {x : I → ℤ} {v : V} (hv : v ∈ weightSpace ρ x) (j : I)
    (r : ℕ) :
    ρ (E (RootDatum.rootLattice C) B ζ j r) v ∈
      weightSpace ρ (fun l => x l + C.cartan l j * (r : ℤ)) := by
  intro l
  refine ⟨?_, fun t => ?_⟩
  · rw [← Module.End.mul_apply, ← map_mul, K_mul_E, map_smul, LinearMap.smul_apply, map_mul,
      Module.End.mul_apply, (hv l).1, map_smul, smul_smul]
    congr 1
    rw [LatticeDatum.pairing_root, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    congr 1
    rw [zpow_mul, zpow_natCast, ← zpow_natCast ((ζ ^ C.d l) ^ C.cartan l j) r, ← zpow_mul,
      ← zpow_add]
    congr 1
    ring
  · rw [← Module.End.mul_apply, ← map_mul, kBinomial_mul_E_of, map_mul, Module.End.mul_apply,
      kBinomial_apply_of_mem_weightSpace hv, map_smul]
    congr 2
    ring

/-- The divided power `F_j^(r)` sends a vector of weight `x` to a vector of weight `x - r α_j`:
the coordinate `l` of the weight decreases by `a l j r`. -/
theorem F_apply_mem_weightSpace_sub {x : I → ℤ} {v : V} (hv : v ∈ weightSpace ρ x) (j : I)
    (r : ℕ) :
    ρ (F (RootDatum.rootLattice C) B ζ j r) v ∈
      weightSpace ρ (fun l => x l - C.cartan l j * (r : ℤ)) := by
  intro l
  refine ⟨?_, fun t => ?_⟩
  · rw [← Module.End.mul_apply, ← map_mul, K_mul_F, map_smul, LinearMap.smul_apply, map_mul,
      Module.End.mul_apply, (hv l).1, map_smul, smul_smul]
    congr 1
    rw [LatticeDatum.pairing_root, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    congr 1
    rw [← mul_neg, zpow_mul, zpow_natCast, ← zpow_natCast ((ζ ^ C.d l) ^ (-C.cartan l j)) r,
      ← zpow_mul, ← zpow_add]
    congr 1
    ring
  · rw [← Module.End.mul_apply, ← map_mul, kBinomial_mul_F_of, map_mul, Module.End.mul_apply,
      kBinomial_apply_of_mem_weightSpace hv, map_smul]
    congr 2
    ring

end Weight

end RestrictedUq

end QuantumGroup
