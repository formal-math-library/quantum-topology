/-
The binomial elements `[K_i; c choose t]` of a quantum group lie in Lusztig's integral form.
-/
import Canon.Lemmas.QuantumGroup.KBinomial
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.QuantumGroup.IntegralForm
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Binomial elements in the Lusztig form

For an index `i` of a quantum group `U_q(𝔤)` the elements `E_i`, `F_i`, `K_i = K (root i)` and
`K_i⁻¹ = K (-root i)` form a quantum `sl₂`-triple with parameter `q_i = q ^ d i`
(`Uq.K_root_mul_E`, `Uq.K_root_mul_F`, `Uq.E_mul_F_sub'`).  Hence, when `q_i` is not a root of
unity, the results of `Canon.Lemmas.QuantumGroup.KBinomial` apply:

* `Uq.dividedPower_E_mul_dividedPower_F`: the commutation formula
  `E_i^(r) F_i^(s) = ∑_t F_i^(s-t) [K_i; 2t - r - s choose t] E_i^(r-t)`;
* `Uq.kBinom_mem_lusztigForm`: the elements
  `[K_i; c choose t] = kBinom (q ^ d i) (K (root i)) (K (-root i)) c t` lie in the Lusztig form
  `Uq.lusztigFormOver A q R` over every coefficient ring `A` whose image in `k` contains `q` and
  `q⁻¹`.
-/

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] (q : kˣ)
  {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- `K_i E_i = q_i² E_i K_i`, with `K_i = K (root i)` and `q_i = q ^ d i`. -/
theorem K_root_mul_E (i : I) :
    K k q R (R.root i) * E k q R i =
      ((q ^ C.d i : kˣ) : k) ^ (2 : ℤ) • (E k q R i * K k q R (R.root i)) := by
  rw [K_mul_E, R.pairing_root, C.cartan_diag, zpow_mul, zpow_natCast, Units.val_zpow_eq_zpow_val]

/-- `K_i F_i = q_i⁻² F_i K_i`, with `K_i = K (root i)` and `q_i = q ^ d i`. -/
theorem K_root_mul_F (i : I) :
    K k q R (R.root i) * F k q R i =
      ((q ^ C.d i : kˣ) : k) ^ (-2 : ℤ) • (F k q R i * K k q R (R.root i)) := by
  rw [K_mul_F, R.pairing_root, C.cartan_diag, ← mul_neg, zpow_mul, zpow_natCast,
    Units.val_zpow_eq_zpow_val]

/-- `E_i F_i - F_i E_i = (K_i - K_i⁻¹) / (q_i - q_i⁻¹)`, with the inverse of `q_i` written in
the field. -/
theorem E_mul_F_sub' (i : I) :
    E k q R i * F k q R i - F k q R i * E k q R i =
      (((q ^ C.d i : kˣ) : k) - ((q ^ C.d i : kˣ) : k)⁻¹)⁻¹ •
        (K k q R (R.root i) - K k q R (-R.root i)) := by
  rw [E_mul_F_sub, Units.val_inv_eq_inv_val]

/-- The commutation formula for divided powers in a quantum group:
`E_i^(r) F_i^(s) = ∑_{t = 0}^{min r s} F_i^(s-t) [K_i; 2t - r - s choose t] E_i^(r-t)`,
when `q_i = q ^ d i` is not a root of unity. -/
theorem dividedPower_E_mul_dividedPower_F (i : I) (hv : ∀ n : ℕ, n ≠ 0 → (q ^ C.d i) ^ n ≠ 1)
    (r s : ℕ) :
    dividedPowerB (q ^ C.d i) (E k q R i) r * dividedPowerB (q ^ C.d i) (F k q R i) s =
      ∑ t ∈ Finset.range (min r s + 1), dividedPowerB (q ^ C.d i) (F k q R i) (s - t) *
        kBinom (q ^ C.d i) (K k q R (R.root i)) (K k q R (-R.root i)) (2 * t - r - s) t *
          dividedPowerB (q ^ C.d i) (E k q R i) (r - t) :=
  KBinomial.dividedPower_mul_dividedPower hv (K_mul_K_neg _) (K_neg_mul_K _)
    (K_root_mul_E q R i) (K_root_mul_F q R i) (E_mul_F_sub' q R i) r s

/-- The binomial elements `[K_i; c choose t]` lie in the Lusztig form of the quantum group over
every coefficient ring `A` whose image in the ground field contains `q` and `q⁻¹`, when
`q_i = q ^ d i` is not a root of unity. -/
theorem kBinom_mem_lusztigForm (A : Type*) [CommRing A] [Algebra A k]
    (hq : (q : k) ∈ (algebraMap A k).range) (hq' : (q : k)⁻¹ ∈ (algebraMap A k).range) (i : I)
    (hv : ∀ n : ℕ, n ≠ 0 → (q ^ C.d i) ^ n ≠ 1) (c : ℤ) (t : ℕ) :
    kBinom (q ^ C.d i) (K k q R (R.root i)) (K k q R (-R.root i)) c t ∈ lusztigFormOver A q R := by
  obtain ⟨a, ha⟩ := hq
  obtain ⟨a', ha'⟩ := hq'
  have : IsScalarTower A k (Uq k q R) :=
    inferInstanceAs (IsScalarTower A k (RingQuot (Uq.Rel k q R)))
  have hmem : ∀ (b : A) (x : Uq k q R), x ∈ lusztigFormOver A q R →
      algebraMap A k b • x ∈ lusztigFormOver A q R := by
    intro b x hx
    rw [algebraMap_smul]
    exact Subalgebra.smul_mem _ hx b
  refine KBinomial.kBinom_mem (S := (lusztigFormOver A q R).toSubring) hv (K_mul_K_neg _)
    (K_neg_mul_K _) (K_root_mul_E q R i) (K_root_mul_F q R i) (E_mul_F_sub' q R i)
    (fun n => Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, n, rfl⟩)))
    (fun n => Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, n, rfl⟩)))
    (Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩)) (fun x hx => ?_) (fun x hx => ?_) c t
  · have : ((q ^ C.d i : kˣ) : k) = algebraMap A k (a ^ C.d i) := by
      rw [map_pow, ha, Units.val_pow_eq_pow_val]
    rw [this]
    exact hmem _ x hx
  · have : ((q ^ C.d i : kˣ) : k)⁻¹ = algebraMap A k (a' ^ C.d i) := by
      rw [map_pow, ha', Units.val_pow_eq_pow_val, inv_pow]
    rw [this]
    exact hmem _ x hx

/-- The binomial elements `[K_i; c choose t]` lie in the Lusztig form over the coefficient ring
`R₀[q, q⁻¹]`, when `q_i = q ^ d i` is not a root of unity; for the generic parameter this is
the Lusztig form over `QuantumGroup.laurentSubalgebra`. -/
theorem kBinom_mem_lusztigForm_laurent (R₀ : Type*) [CommRing R₀] [Algebra R₀ k] (i : I)
    (hv : ∀ n : ℕ, n ≠ 0 → (q ^ C.d i) ^ n ≠ 1) (c : ℤ) (t : ℕ) :
    kBinom (q ^ C.d i) (K k q R (R.root i)) (K k q R (-R.root i)) c t ∈
      lusztigFormOver (Algebra.adjoin R₀ {(q : k), ((q⁻¹ : kˣ) : k)}) q R := by
  refine kBinom_mem_lusztigForm q R (Algebra.adjoin R₀ {(q : k), ((q⁻¹ : kˣ) : k)}) ?_ ?_ i hv c t
  · exact ⟨⟨(q : k), Algebra.subset_adjoin (by simp)⟩, rfl⟩
  · exact ⟨⟨((q⁻¹ : kˣ) : k), Algebra.subset_adjoin (by simp)⟩, Units.val_inv_eq_inv_val q⟩

/-- In the field of rational functions over a field `F`, a unit `q` whose value is the
indeterminate has no power `q ^ d`, `d ≠ 0`, that is a root of unity: the hypothesis of
`Uq.kBinom_mem_lusztigForm` holds for the generic parameter. -/
theorem pow_pow_ne_one_of_eq_X {F : Type*} [Field F] (q : (RatFunc F)ˣ)
    (hq : (q : RatFunc F) = RatFunc.X) {d : ℕ} (hd : d ≠ 0) (n : ℕ) (hn : n ≠ 0) :
    (q ^ d) ^ n ≠ 1 := by
  intro h
  have h1 : (RatFunc.X : RatFunc F) ^ (d * n) = 1 := by
    rw [← hq, ← Units.val_pow_eq_pow_val, pow_mul, h, Units.val_one]
  have h2 : (Polynomial.X : Polynomial F) ^ (d * n) = 1 := by
    apply RatFunc.algebraMap_injective F
    rw [map_pow, RatFunc.algebraMap_X, h1, map_one]
  have h3 := congrArg Polynomial.natDegree h2
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at h3
  exact Nat.mul_ne_zero hd hn h3

end Uq

end QuantumGroup
