/-
The l-th powers of the generators are central at a root of unity of order l.
-/
import Canon.Lemmas.QuantumGroup.DCK.RegularAt
import Canon.Lemmas.QuantumGroup.SerreTwisted
import Canon.Lemmas.QuantumGroup.RootPowerKernel
import Canon.Lemmas.RootSystem.SemisimpleCoprime

/-!
# Central elements of the presented algebra at a root of unity

Let `ζ` be a primitive `l`-th root of unity, `l > 1` odd and prime to every `d_i`, for a Cartan
datum of finite type.

* `Uq.isGoodValue_of_isPrimitiveRoot`: `ζ` is a good value of the parameter.
* `Uq.E_pow_mul_comm`, `Uq.F_pow_mul_comm`, `Uq.K_mul_comm_of_dvd`: the `E_i ^ l`, `F_i ^ l` and
  the `K_μ` with `μ` divisible by `l` are central.
-/

noncomputable section

namespace QuantumGroup

section Twisted

variable {k : Type*} [Field k] {B : Type*} [Ring B] [Algebra k B]

/-- A longer list of Serre twists kills what a shorter one kills. -/
theorem twAd_serreTwists_eq_zero_of_le (c p : k) {n m : ℕ} (hnm : n ≤ m) {x z : B}
    (h : twAd x (serreTwists c p n) z = 0) : twAd x (serreTwists c p m) z = 0 := by
  induction hnm with
  | refl => exact h
  | step _ ih => rw [serreTwists_succ, twAd_cons, ih]; simp

/-- When `v² ` has order `l` the quantum binomials `[l over s]`, `0 < s < l`, vanish. -/
theorem qBinomial_self_eq_zero (v : kˣ) {l : ℕ}
    (hv : ∀ m : ℕ, 0 < m → m < l → v ^ (2 * m) ≠ 1) (hl : 1 < l) (h1 : v ^ l = 1) {s : ℕ}
    (hs0 : 0 < s) (hsl : s < l) : qBinomial v l s = 0 := by
  have h0 : (v : k) - (v : k)⁻¹ ≠ 0 := by
    intro h
    refine hv 1 one_pos hl ?_
    rw [← Units.val_inv_eq_inv_val, sub_eq_zero, Units.val_inj] at h
    rw [mul_one, sq]
    nth_rewrite 1 [h]
    rw [inv_mul_cancel]
  have hll : qFactorial v l = 0 := by
    obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
    rw [qFactorial_succ]
    refine mul_eq_zero_of_right _ ((qInt_eq_zero_iff v h0 _).mpr ?_)
    rw [show (2 * ((n : ℤ) + 1)) = (((n + 1) * 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      pow_mul, h1, one_pow]
  have h := qBinomial_mul_qFactorial v hsl.le
  rw [hll] at h
  exact (mul_eq_zero.mp h).resolve_right (mul_ne_zero (qFactorial_ne_zero_of_lt v hv hsl)
    (qFactorial_ne_zero_of_lt v hv (by omega)))

/-- **The `l`-th power commutes.**  If the Serre relation of exponent `n ≤ l` holds for `x` and
`z` at `v`, where `v` has odd order `l`, then `x ^ l` commutes with `z`. -/
theorem pow_mul_comm_of_qSerre (v : kˣ) {l n : ℕ} (hl : 1 < l) (hodd : Odd l)
    (hv : ∀ m : ℕ, 0 < m → m < l → v ^ (2 * m) ≠ 1) (h1 : v ^ l = 1) (hn : n ≤ l) {x z : B}
    (h : qSerre k v n x z = 0) : x ^ l * z = z * x ^ l := by
  rw [qSerre_eq_twAd] at h
  have h2 := twAd_serreTwists_eq_zero_of_le _ _ hn h
  rw [twAd_serreTwists_eq_sum, Finset.sum_range_succ,
    show Finset.range l = insert 0 ((Finset.range l).erase 0) from
      (Finset.insert_erase (Finset.mem_range.mpr (by omega))).symm,
    Finset.sum_insert (Finset.notMem_erase _ _),
    Finset.sum_eq_zero (s := (Finset.range l).erase 0) (fun s hs => by
      rw [Finset.mem_erase, Finset.mem_range] at hs
      rw [qBinomial_self_eq_zero v hv hl h1 (by omega) hs.2, mul_zero, zero_smul])] at h2
  have e : ((v ^ ((l : ℤ) * ((l : ℤ) - 1 + (1 - (n : ℤ)))) : kˣ) : k) = 1 := by
    rw [zpow_mul, zpow_natCast, h1, one_zpow, Units.val_one]
  rw [qBinomial_zero_right, qBinomial_self, e, hodd.neg_one_pow] at h2
  simp only [Nat.cast_zero, zero_mul, zpow_zero, Units.val_one, pow_zero, one_mul, mul_one,
    one_smul, Nat.sub_zero, Nat.sub_self, add_zero, neg_smul] at h2
  rwa [← sub_eq_add_neg, sub_eq_zero] at h2

end Twisted

namespace Uq

variable {I : Type*} {k : Type*} [Field k] {C : CartanDatum I} {ζ : kˣ} {l : ℕ}

/-- The order of `ζ_i`. -/
theorem pow_d_two_mul_ne_one (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i))
    (hζ : IsPrimitiveRoot (ζ : k) l) (i : I) {m : ℕ} (h0 : 0 < m) (hm : m < l) :
    (ζ ^ C.d i) ^ (2 * m) ≠ 1 :=
  pow_two_mul_ne_one_of_isPrimitiveRoot (IsPrimitiveRoot.coe_units_iff.1 hζ) hodd (hd i).symm
    h0 hm

/-- `ζ_i ^ l = 1`. -/
theorem pow_d_pow_eq_one (hζ : IsPrimitiveRoot (ζ : k) l) (i : I) : (ζ ^ C.d i) ^ l = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, (IsPrimitiveRoot.coe_units_iff.1 hζ).pow_eq_one, one_pow]

variable [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- The exponents of the Serre relations are at most `l`. -/
theorem serreExp_le_of_coprime (hC : C.IsFiniteType) (hl : 1 < l) (hodd : Odd l)
    (hd : ∀ i, l.Coprime (C.d i)) {i j : I} (hij : i ≠ j) : C.serreExp i j ≤ l := by
  have h4 := hC.cartan_mul_cartan_lt_four hij
  have h1 := C.cartan_nonpos i j hij
  have h2 := C.cartan_nonpos j i hij.symm
  obtain ⟨m, hm⟩ := hodd
  rw [CartanDatum.serreExp]
  rcases eq_or_lt_of_le h2 with h | h
  · have := (C.cartan_eq_zero_iff j i).1 h
    omega
  · have hlb : -3 ≤ C.cartan i j := by nlinarith
    by_cases h3 : C.cartan i j = -3
    · have hji : C.cartan j i = -1 := by rw [h3] at h4; omega
      have hs := C.symm i j
      rw [h3, hji] at hs
      have hne : l ≠ 3 := fun hl3 => by
        have h5 : (3 : ℤ) ∣ (C.d j : ℤ) := ⟨C.d i, by linarith⟩
        have h6 := hl3 ▸ hd j
        exact (Nat.prime_three.coprime_iff_not_dvd.mp h6) (by exact_mod_cast h5)
      omega
    · omega

/-- **A primitive root of odd order prime to the `d_i` is a good value.** -/
theorem isGoodValue_of_isPrimitiveRoot (hC : C.IsFiniteType) (hl : 1 < l) (hodd : Odd l)
    (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l) : IsGoodValue C ζ where
  sub_inv_ne_zero i h := by
    refine pow_d_two_mul_ne_one hodd hd hζ i one_pos hl ?_
    rw [sub_eq_zero, Units.val_inj] at h
    rw [mul_one, sq]
    nth_rewrite 1 [h]
    rw [inv_mul_cancel]
  qFactorial_ne_zero i j hij m hm := by
    refine qFactorial_ne_zero_of_lt _ (fun m h0 hml => pow_d_two_mul_ne_one hodd hd hζ i h0 hml) ?_
    have := serreExp_le_of_coprime hC hl hodd hd hij
    have h1 := C.cartan_nonpos i j hij
    rw [CartanDatum.serreExp] at this
    omega

variable (hC : C.IsFiniteType) (hl : 1 < l) (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i))
  (hζ : IsPrimitiveRoot (ζ : k) l)
include hC hl hodd hd hζ

omit [DecidableEq I] [Fintype I] hC hl hodd hd in
/-- The `K_μ` with `μ` divisible by `l` are central. -/
theorem K_mul_comm_of_dvd {μ : I →₀ ℤ} (hμ : ∃ ν, μ = (l : ℤ) • ν)
    (x : Uq k ζ (RootDatum.rootLattice C)) :
    K k ζ (RootDatum.rootLattice C) μ * x = x * K k ζ (RootDatum.rootLattice C) μ := by
  obtain ⟨ν, rfl⟩ := hμ
  refine K_mul_comm_of_pairing (fun i => ?_) x
  rw [map_zsmul, smul_eq_mul, zpow_mul, zpow_natCast,
    (IsPrimitiveRoot.coe_units_iff.1 hζ).pow_eq_one, one_zpow]

/-- **`E_i ^ l` is central.** -/
theorem E_pow_mul_comm (i : I) (x : Uq k ζ (RootDatum.rootLattice C)) :
    E k ζ (RootDatum.rootLattice C) i ^ l * x = x * E k ζ (RootDatum.rootLattice C) i ^ l := by
  have hv := fun m => pow_d_two_mul_ne_one hodd hd hζ i (m := m)
  have h1 := pow_d_pow_eq_one (C := C) hζ i
  refine mul_comm_of_generators (fun j => ?_) (fun j => ?_) (fun μ => ?_) x
  · by_cases hij : i = j
    · subst hij
      rw [← pow_succ, ← pow_succ']
    · exact pow_mul_comm_of_qSerre _ hl hodd hv h1
        (serreExp_le_of_coprime hC hl hodd hd hij) (qSerre_E hij)
  · by_cases hij : i = j
    · subst hij
      refine (F_mul_E_pow_comm i ?_ ?_).symm
      · rw [← pow_mul, mul_comm, pow_mul, h1, one_pow]
      · exact hv 1 one_pos hl
    · exact ((show Commute (E k ζ (RootDatum.rootLattice C) i) (F k ζ _ j) from
        E_mul_F_comm hij).pow_left l).eq
  · rw [K_mul_E_pow, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
      zpow_natCast, (IsPrimitiveRoot.coe_units_iff.1 hζ).pow_eq_one, one_zpow, Units.val_one,
      one_smul]

/-- **`F_i ^ l` is central.** -/
theorem F_pow_mul_comm (i : I) (x : Uq k ζ (RootDatum.rootLattice C)) :
    F k ζ (RootDatum.rootLattice C) i ^ l * x = x * F k ζ (RootDatum.rootLattice C) i ^ l := by
  have hv := fun m => pow_d_two_mul_ne_one hodd hd hζ i (m := m)
  have h1 := pow_d_pow_eq_one (C := C) hζ i
  refine mul_comm_of_generators (fun j => ?_) (fun j => ?_) (fun μ => ?_) x
  · by_cases hij : i = j
    · subst hij
      refine (E_mul_F_pow_comm i ?_ ?_).symm
      · rw [← pow_mul, mul_comm, pow_mul, h1, one_pow]
      · exact hv 1 one_pos hl
    · exact ((show Commute (F k ζ (RootDatum.rootLattice C) i) (E k ζ _ j) from
        (E_mul_F_comm (Ne.symm hij)).symm).pow_left l).eq
  · by_cases hij : i = j
    · subst hij
      rw [← pow_succ, ← pow_succ']
    · exact pow_mul_comm_of_qSerre _ hl hodd hv h1
        (serreExp_le_of_coprime hC hl hodd hd hij) (qSerre_F hij)
  · rw [K_mul_F_pow, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
      zpow_natCast, (IsPrimitiveRoot.coe_units_iff.1 hζ).pow_eq_one, one_zpow, Units.val_one,
      one_smul]

end Uq

end QuantumGroup
