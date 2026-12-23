/-
Relations between divided powers and binomial elements of the restricted quantum group.
-/
import Canon.Lemmas.QuantumGroup.RestrictedTensor
import Canon.Lemmas.QuantumGroup.KBinomialLusztig
import Canon.Lemmas.QuantumGroup.RestrictedRelations

/-!
# Commutation of divided powers in the restricted quantum group

Identities of the generic quantum group between elements of Lusztig's integral form hold in the
restricted quantum group at every unit `ζ` of every commutative ring.

* `QuantumGroup.KBinomial.kBinom_eq_sum`: the binomial elements `[K; c choose t]` in terms of
  the elements `[K; 0 choose s]` and the powers of `K`.
* `QuantumGroup.RestrictedUq.kBinomial_eq_sum`: the same in the restricted quantum group.
* `QuantumGroup.RestrictedUq.E_mul_F`: the commutation formula
  `E_i^(r) F_i^(s) = ∑ t, F_i^(s - t) [K_i; 2t - r - s choose t] E_i^(r - t)`.
* `QuantumGroup.RestrictedUq.E_mul_E`, `QuantumGroup.RestrictedUq.F_mul_F`: products of divided
  powers of one generator.
* `QuantumGroup.RestrictedUq.kBinomial_apply_of_mem_weightSpace`: on a weight vector of weight
  `x` the element `[K_i; c choose t]` acts as the Gaussian binomial coefficient
  `[x i + c choose t]`.
* `QuantumGroup.RestrictedUq.E_apply_F_apply_of_highestWeight`: on a vector `u` of weight `x`
  killed by the `E_i^(r)`, `r ≠ 0`, one has
  `E_i^(r) F_i^(s) u = [x i + r - s choose r] F_i^(s - r) u`.
-/

namespace QuantumGroup

namespace KBinomial

open Finset

section Shift

variable {k U : Type*} [Field k] [Ring U] [Algebra k U] {v : kˣ}

/-- Rescaling `K` by `v ^ c` and `K'` by `v ^ (-c)` shifts the element `[K; m]` to
`[K; m + c]`. -/
theorem kBracket_smul (K K' : U) (c m : ℤ) :
    kBracket v ((v : k) ^ c • K) ((v : k) ^ (-c) • K') m = kBracket v K K' (m + c) := by
  have hv0 : (v : k) ≠ 0 := v.ne_zero
  unfold kBracket
  rw [smul_smul, smul_smul, ← zpow_add₀ hv0, ← zpow_add₀ hv0, neg_add]

/-- Rescaling `K` by `v ^ c` and `K'` by `v ^ (-c)` turns `[K; 0 choose t]` into
`[K; c choose t]`. -/
theorem kBinom_smul (K K' : U) (c : ℤ) (t : ℕ) :
    kBinom v ((v : k) ^ c • K) ((v : k) ^ (-c) • K') 0 t = kBinom v K K' c t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [kBinom, kBinom, ih, kBracket_smul, zero_sub, neg_add_eq_sub]

end Shift

section Comm

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] {v : kˣ}

/-- The binomial element `[X; c choose t]` of a commutative algebra in terms of the elements
`[X; 0 choose s]`: `[X; c choose t] = ∑ j, v^(-c (t - j)) [c choose j] X^j [X; 0 choose t - j]`,
when `v` is not a root of unity. -/
theorem kBinom_eq_sum_of_comm (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) (X X' : A) (c : ℤ) (t : ℕ) :
    kBinom v X X' c t =
      ∑ j ∈ range (t + 1), ((((v ^ c)⁻¹ : kˣ) : k) ^ (t - j) * qBinomialInt v c j) •
        (X ^ j * kBinom v X X' 0 (t - j)) := by
  have h := kBinom_mul_eq_sum hv X X' (algebraMap k A ((v ^ c : kˣ) : k))
    (algebraMap k A (((v ^ c)⁻¹ : kˣ) : k)) t
  have hl : kBinom v (X * algebraMap k A ((v ^ c : kˣ) : k))
      (X' * algebraMap k A (((v ^ c)⁻¹ : kˣ) : k)) 0 t = kBinom v X X' c t := by
    rw [← kBinom_smul X X' c t, mul_comm X, mul_comm X', ← Algebra.smul_def, ← Algebra.smul_def,
      Units.val_zpow_eq_zpow_val, ← zpow_neg, Units.val_zpow_eq_zpow_val]
  have hr : ∀ j, kBinom v (algebraMap k A ((v ^ c : kˣ) : k))
      (algebraMap k A (((v ^ c)⁻¹ : kˣ) : k)) 0 j = algebraMap k A (qBinomialInt v c j) := by
    intro j
    rw [← kBinom_zpow hv c j]
    exact (map_kBinom (Algebra.ofId k A) v _ _ 0 j).symm
  rw [hl] at h
  rw [h]
  refine sum_congr rfl fun j _ => ?_
  rw [hr, ← map_pow, ← map_mul, Algebra.smul_def, mul_comm]

end Comm

section Ring

variable {k U : Type*} [Field k] [Ring U] [Algebra k U] {v : kˣ}

open scoped IsMulCommutative in
/-- The binomial element `[K; c choose t]` in terms of the elements `[K; 0 choose s]`, for two
commuting elements `K`, `K'` of an algebra:
`[K; c choose t] = ∑ j, v^(-c (t - j)) [c choose j] K^j [K; 0 choose t - j]`. -/
theorem kBinom_eq_sum (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) (K K' : U) (hK : K * K' = K' * K)
    (c : ℤ) (t : ℕ) :
    kBinom v K K' c t =
      ∑ j ∈ range (t + 1), ((((v ^ c)⁻¹ : kˣ) : k) ^ (t - j) * qBinomialInt v c j) •
        (K ^ j * kBinom v K K' 0 (t - j)) := by
  have hcomm : ∀ a ∈ ({K, K'} : Set U), ∀ b ∈ ({K, K'} : Set U), a * b = b * a := by
    rintro a (rfl | rfl) b (rfl | rfl)
    · rfl
    · exact hK
    · exact hK.symm
    · rfl
  have : IsMulCommutative (Algebra.adjoin k ({K, K'} : Set U)) :=
    Algebra.isMulCommutative_adjoin k hcomm
  let κ : Algebra.adjoin k ({K, K'} : Set U) := ⟨K, Algebra.subset_adjoin (by simp)⟩
  let κ' : Algebra.adjoin k ({K, K'} : Set U) := ⟨K', Algebra.subset_adjoin (by simp)⟩
  have h := congrArg (Algebra.adjoin k ({K, K'} : Set U)).val
    (kBinom_eq_sum_of_comm hv κ κ' c t)
  have hval : ∀ c s, (Algebra.adjoin k ({K, K'} : Set U)).val (kBinom v κ κ' c s) =
      kBinom v K K' c s := fun c s => map_kBinom _ v κ κ' c s
  rw [hval, map_sum] at h
  simp only [map_smul, map_mul, map_pow, hval] at h
  exact h

end Ring

end KBinomial

namespace RestrictedUq

open Finset

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}

section Shift

variable (R : LatticeDatum C Λ) (B : Type*) [CommRing B] (ζ : Bˣ)

/-- Lusztig's binomial elements with a shift in terms of those without:
`[K_i; c choose t] = ∑ j, ζ_i^(-c (t - j)) [c choose j] K_i^j [K_i; 0 choose t - j]`, with
`ζ_i = ζ ^ d_i`. -/
theorem kBinomial_eq_sum (i : I) (c : ℤ) (t : ℕ) :
    kBinomial R B ζ i c t =
      ∑ j ∈ range (t + 1),
        (((((ζ ^ C.d i) ^ c)⁻¹ : Bˣ) : B) ^ (t - j) * qBinomialInt (ζ ^ C.d i) c j) •
          (K R B ζ (R.root i) ^ j * kBinomial R B ζ i 0 (t - j)) := by
  have hv : ∀ n : ℕ, n ≠ 0 → (genericParameter ℚ ^ C.d i) ^ n ≠ 1 :=
    Uq.pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl (C.d_pos i).ne'
  let κ : Uq.lusztigForm ℤ ℚ R :=
    ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i),
      Algebra.subset_adjoin (Or.inr ⟨R.root i, rfl⟩)⟩
  let β : ℤ → ℕ → Uq.lusztigForm ℤ ℚ R := fun c s =>
    ⟨kBinom ((genericParameter ℚ) ^ C.d i)
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i))
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i)) c s,
      Uq.kBinom_mem_lusztigForm_laurent (genericParameter ℚ) R ℤ i hv c s⟩
  let a : ℕ → laurentSubalgebra ℤ ℚ := fun j =>
    ((((parameterUnit ^ C.d i) ^ c)⁻¹ : (laurentSubalgebra ℤ ℚ)ˣ) : laurentSubalgebra ℤ ℚ) ^
      (t - j) * qBinomialInt (parameterUnit ^ C.d i) c j
  have ha : ∀ j, ((a j : laurentSubalgebra ℤ ℚ) : RatFunc ℚ) =
      ((((genericParameter ℚ ^ C.d i) ^ c)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ (t - j) *
        qBinomialInt (genericParameter ℚ ^ C.d i) c j := by
    intro j
    have h1 := map_qBinomialInt (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ))
      (parameterUnit ^ C.d i) c j
    have h2 := map_val_zpow_inv (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ))
      (parameterUnit ^ C.d i) c
    rw [map_pow, parameterUnit, map_unitOfMem] at h1 h2
    change algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ) (a j) = _
    rw [map_mul, map_pow]
    exact congrArg₂ (fun x y => x ^ (t - j) * y) h2 h1
  have key : β c t = ∑ j ∈ range (t + 1), a j • (κ ^ j * β 0 (t - j)) := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    refine (KBinomial.kBinom_eq_sum hv _ _
      ((Uq.K_mul_K_neg _).trans (Uq.K_neg_mul_K _).symm) c t).trans ?_
    refine sum_congr rfl fun j _ => ?_
    rw [← ha j]
    rfl
  have h := congrArg (ofLusztigForm R B ζ) key
  rw [map_sum] at h
  refine h.trans (sum_congr rfl fun j _ => ?_)
  have h3 : specializationHom B ζ (a j) =
      ((((ζ ^ C.d i) ^ c)⁻¹ : Bˣ) : B) ^ (t - j) * qBinomialInt (ζ ^ C.d i) c j := by
    have h1 := map_qBinomialInt (specializationHom B ζ) (parameterUnit ^ C.d i) c j
    have h2 := map_val_zpow_inv (specializationHom B ζ) (parameterUnit ^ C.d i) c
    rw [map_pow, map_parameterUnit] at h1 h2
    rw [map_mul, map_pow]
    exact congrArg₂ (fun x y => x ^ (t - j) * y) h2 h1
  rw [ofLusztigForm_smul, h3, map_mul, map_pow]
  rfl

end Shift

section Relations

variable (R : LatticeDatum C Λ) (B : Type*) [CommRing B] (ζ : Bˣ)

/-- The commutation formula for divided powers in the restricted quantum group, at every unit
`ζ`: `E_i^(r) F_i^(s) = ∑ t, F_i^(s - t) [K_i; 2t - r - s choose t] E_i^(r - t)`, the sum over
`0 ≤ t ≤ min r s`. -/
theorem E_mul_F (i : I) (r s : ℕ) :
    E R B ζ i r * F R B ζ i s =
      ∑ t ∈ range (min r s + 1),
        F R B ζ i (s - t) * kBinomial R B ζ i (2 * (t : ℤ) - r - s) t * E R B ζ i (r - t) := by
  have hv : ∀ n : ℕ, n ≠ 0 → (genericParameter ℚ ^ C.d i) ^ n ≠ 1 :=
    Uq.pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl (C.d_pos i).ne'
  let e : ℕ → Uq.lusztigForm ℤ ℚ R := fun n =>
    ⟨dividedPowerB ((genericParameter ℚ) ^ C.d i) (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) n,
      Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, n, rfl⟩))⟩
  let f : ℕ → Uq.lusztigForm ℤ ℚ R := fun n =>
    ⟨dividedPowerB ((genericParameter ℚ) ^ C.d i) (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) n,
      Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, n, rfl⟩))⟩
  let β : ℤ → ℕ → Uq.lusztigForm ℤ ℚ R := fun c s =>
    ⟨kBinom ((genericParameter ℚ) ^ C.d i)
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i))
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i)) c s,
      Uq.kBinom_mem_lusztigForm_laurent (genericParameter ℚ) R ℤ i hv c s⟩
  have key : e r * f s =
      ∑ t ∈ range (min r s + 1), f (s - t) * β (2 * (t : ℤ) - r - s) t * e (r - t) := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    exact Uq.dividedPower_E_mul_dividedPower_F (genericParameter ℚ) R i hv r s
  have h := congrArg (ofLusztigForm R B ζ) key
  rw [map_mul, map_sum] at h
  refine h.trans (sum_congr rfl fun t _ => ?_)
  rw [map_mul, map_mul]
  rfl

/-- The product of two divided powers of `F_i` in the restricted quantum group:
`F_i^(r) F_i^(s) = [r + s choose r] F_i^(r + s)`, the Gaussian binomial coefficient taken at
`ζ_i = ζ ^ d_i`. -/
theorem F_mul_F (i : I) (r s : ℕ) :
    F R B ζ i r * F R B ζ i s = qBinomial (ζ ^ C.d i) (r + s) r • F R B ζ i (r + s) := by
  have hgen : qFactorial (genericParameter ℚ ^ C.d i) (r + s) ≠ 0 :=
    qFactorial_ne_zero _ (pow_zpow_eq_one (genericParameter ℚ) ratFuncX_zpow_eq_one
      (C.d_pos i).ne') (r + s)
  let f : ℕ → Uq.lusztigForm ℤ ℚ R := fun n =>
    ⟨dividedPowerB ((genericParameter ℚ) ^ C.d i) (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) n,
      Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, n, rfl⟩))⟩
  have key : f r * f s = qBinomial (parameterUnit ^ C.d i) (r + s) r • f (r + s) := by
    apply Subtype.ext
    change dividedPowerB (genericParameter ℚ ^ C.d i)
        (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) r *
        dividedPowerB (genericParameter ℚ ^ C.d i) (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) s =
      ((qBinomial (parameterUnit ^ C.d i) (r + s) r : laurentSubalgebra ℤ ℚ) : RatFunc ℚ) •
        dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) (r + s)
    rw [parameterUnit, coe_qBinomial_unitOfMem]
    exact dividedPower_mul_dividedPower _ _ hgen
  have h := congrArg (ofLusztigForm R B ζ) key
  rw [map_mul, ofLusztigForm_smul, map_qBinomial, map_pow, map_parameterUnit] at h
  exact h

/-- The product of two divided powers of `E_i` in the restricted quantum group:
`E_i^(r) E_i^(s) = [r + s choose r] E_i^(r + s)`, the Gaussian binomial coefficient taken at
`ζ_i = ζ ^ d_i`. -/
theorem E_mul_E (i : I) (r s : ℕ) :
    E R B ζ i r * E R B ζ i s = qBinomial (ζ ^ C.d i) (r + s) r • E R B ζ i (r + s) := by
  have hgen : qFactorial (genericParameter ℚ ^ C.d i) (r + s) ≠ 0 :=
    qFactorial_ne_zero _ (pow_zpow_eq_one (genericParameter ℚ) ratFuncX_zpow_eq_one
      (C.d_pos i).ne') (r + s)
  let e : ℕ → Uq.lusztigForm ℤ ℚ R := fun n =>
    ⟨dividedPowerB ((genericParameter ℚ) ^ C.d i) (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) n,
      Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, n, rfl⟩))⟩
  have key : e r * e s = qBinomial (parameterUnit ^ C.d i) (r + s) r • e (r + s) := by
    apply Subtype.ext
    change dividedPowerB (genericParameter ℚ ^ C.d i)
        (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) r *
        dividedPowerB (genericParameter ℚ ^ C.d i) (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) s =
      ((qBinomial (parameterUnit ^ C.d i) (r + s) r : laurentSubalgebra ℤ ℚ) : RatFunc ℚ) •
        dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) (r + s)
    rw [parameterUnit, coe_qBinomial_unitOfMem]
    exact dividedPower_mul_dividedPower _ _ hgen
  have h := congrArg (ofLusztigForm R B ζ) key
  rw [map_mul, ofLusztigForm_smul, map_qBinomial, map_pow, map_parameterUnit] at h
  exact h

end Relations

section Weight

variable {B : Type*} [CommRing B] {ζ : Bˣ} {V : Type*} [AddCommGroup V] [Module B V]

/-- On a weight vector of weight `x` the binomial element `[K_i; c choose t]` acts as the
Gaussian binomial coefficient `[x i + c choose t]` at `ζ_i = ζ ^ d_i`. -/
theorem kBinomial_apply_of_mem_weightSpace
    {ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V} {x : I → ℤ} {v : V}
    (hv : v ∈ weightSpace ρ x) (i : I) (c : ℤ) (t : ℕ) :
    ρ (kBinomial (RootDatum.rootLattice C) B ζ i c t) v =
      qBinomialInt (ζ ^ C.d i) (x i + c) t • v := by
  rw [kBinomial_eq_sum, map_sum, LinearMap.sum_apply, qBinomialInt_add, sum_smul]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul, LinearMap.smul_apply, map_mul, Module.End.mul_apply, (hv i).2, map_smul,
    K_root_pow_apply_of_mem_weightSpace hv, smul_smul, smul_smul]
  congr 1
  ring

end Weight

section HighestWeight

variable {B : Type*} [CommRing B] {ζ : Bˣ} {V : Type*} [AddCommGroup V] [Module B V]

/-- On a vector `u` of weight `x` that all the divided powers `E_i^(r)`, `r ≠ 0`, kill, the
divided powers of `E_i` undo those of `F_i` up to Gaussian binomial coefficients:
`E_i^(r) F_i^(s) u = [x i + r - s choose r] F_i^(s - r) u` for `r ≤ s`, and `0` for `r > s`. -/
theorem E_apply_F_apply_of_highestWeight
    {ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V} {x : I → ℤ} {u : V}
    (hu : u ∈ weightSpace ρ x) (i : I)
    (hE : ∀ r : ℕ, r ≠ 0 → ρ (E (RootDatum.rootLattice C) B ζ i r) u = 0) (r s : ℕ) :
    ρ (E (RootDatum.rootLattice C) B ζ i r) (ρ (F (RootDatum.rootLattice C) B ζ i s) u) =
      if r ≤ s then
        qBinomialInt (ζ ^ C.d i) (x i + r - s) r • ρ (F (RootDatum.rootLattice C) B ζ i (s - r)) u
      else 0 := by
  have hterm : ∀ t : ℕ, t < r →
      ρ (F (RootDatum.rootLattice C) B ζ i (s - t) *
        kBinomial (RootDatum.rootLattice C) B ζ i (2 * (t : ℤ) - r - s) t *
          E (RootDatum.rootLattice C) B ζ i (r - t)) u = 0 := by
    intro t ht
    rw [map_mul, Module.End.mul_apply, hE _ (by omega), map_zero]
  rw [← Module.End.mul_apply, ← map_mul, E_mul_F, map_sum, LinearMap.sum_apply]
  split_ifs with hrs
  · rw [sum_eq_single r]
    · rw [Nat.sub_self, E_zero, mul_one, map_mul, Module.End.mul_apply,
        kBinomial_apply_of_mem_weightSpace hu, map_smul]
      congr 2
      ring
    · intro t ht htr
      exact hterm t (by have := mem_range.1 ht; omega)
    · intro h
      exact absurd (mem_range.2 (by omega)) h
  · exact sum_eq_zero fun t ht => hterm t (by have := mem_range.1 ht; omega)

end HighestWeight

end RestrictedUq

end QuantumGroup
