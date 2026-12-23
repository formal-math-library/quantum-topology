import Canon.Lemmas.PowerSeries.NoncommutativeDilogShift
import Canon.Lemmas.QuantumGroup.ClusterRealisation.TorusFactorisation
import Mathlib.RingTheory.HahnSeries.PowerSeries
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Quantum dilogarithms in a completed quantum torus

The completion of a quantum torus along a grading `φ` of its lattice is taken in the Hahn series
over it: `e a` is the series `hahnMono a` supported at `φ a`, and for `0 < φ c` the quantum
dilogarithm of `e c` is `hahnDilog c`. Conjugation by it multiplies a monomial `e a` with
`ω c a = 2 s` by a product of `|s|` binomials in `e c` or by its inverse.

## Main results

* `coeff_hahnDilog`: the coefficients.
* `isUnit_hahnMono`, `isUnit_hahnDilog`: invertibility.
* `hahnDilog_mul_hahnMono_nonneg`, `hahnDilog_mul_hahnMono_nonpos`: the conjugation rules.
-/

open NoncommutativeDilog Skein

namespace QuasiRFactorisation

variable {k : Type*} [Field k] (t : kˣ) {Λ : Type*} [AddCommGroup Λ] (ω : Λ →+ Λ →+ ℤ)
  (φ : Λ →+ ℤ)

/-- The monomial `e a` of the completion. -/
noncomputable def hahnMono (a : Λ) : HahnSeries ℤ (QuantumTorus k t ω) :=
  HahnSeries.single (φ a) (QuantumTorus.e t ω a)

/-- The quantum dilogarithm of `e c` in the completion. -/
noncomputable def hahnDilog (c : Λ) : HahnSeries ℤ (QuantumTorus k t ω) :=
  HahnSeries.ofPowerSeries ℤ _ (dilog ((t : k) ^ 2) (gradedMonomial t ω φ c))

variable {t ω φ}

/-- A monomial power series becomes a single term of Hahn series. -/
theorem ofPowerSeries_monomial {A : Type*} [Semiring A] (n : ℕ) (x : A) :
    HahnSeries.ofPowerSeries ℤ A (PowerSeries.monomial n x) = HahnSeries.single (n : ℤ) x := by
  ext m
  rcases lt_or_ge m 0 with hm | hm
  · rw [HahnSeries.coeff_single_of_ne (by omega), HahnSeries.ofPowerSeries_apply,
      HahnSeries.embDomain_of_notMem_range]
    rintro ⟨j, hj⟩
    simp only [Nat.castOrderEmbedding_apply] at hj
    omega
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_monomial, HahnSeries.coeff_single]
    simp only [Nat.cast_inj]

/-- Scalars pass to the Hahn series. -/
theorem ofPowerSeries_smul {A : Type*} [Semiring A] [Algebra k A] (c : k) (x : PowerSeries A) :
    HahnSeries.ofPowerSeries ℤ A (c • x) = c • HahnSeries.ofPowerSeries ℤ A x := by
  ext m
  rcases lt_or_ge m 0 with hm | hm
  · rw [HahnSeries.coeff_smul, HahnSeries.ofPowerSeries_apply, HahnSeries.ofPowerSeries_apply,
      HahnSeries.embDomain_of_notMem_range, HahnSeries.embDomain_of_notMem_range, smul_zero] <;>
    · rintro ⟨j, hj⟩
      simp only [Nat.castOrderEmbedding_apply] at hj
      omega
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [HahnSeries.coeff_smul, HahnSeries.ofPowerSeries_apply_coeff,
      HahnSeries.ofPowerSeries_apply_coeff, LinearMap.map_smul_of_tower]

/-- The placed monomial of a nonnegative degree becomes the monomial of the completion. -/
theorem ofPowerSeries_gradedMonomial {a : Λ} (h : 0 ≤ φ a) :
    HahnSeries.ofPowerSeries ℤ _ (gradedMonomial t ω φ a) = hahnMono t ω φ a := by
  rw [gradedMonomial, ofPowerSeries_monomial, hahnMono, Int.toNat_of_nonneg h]

/-- The product of two monomials of the completion. -/
theorem hahnMono_mul (a b : Λ) :
    hahnMono t ω φ a * hahnMono t ω φ b = ((t ^ ω a b : kˣ) : k) • hahnMono t ω φ (a + b) := by
  rw [hahnMono, hahnMono, hahnMono, HahnSeries.single_mul_single, QuantumTorus.e_mul_e, map_add]
  ext m
  rw [HahnSeries.coeff_smul, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split <;> simp

/-- Monomials of the completion are invertible. -/
theorem isUnit_hahnMono (a : Λ) : IsUnit (hahnMono t ω φ a) := by
  refine ⟨⟨hahnMono t ω φ a,
    HahnSeries.single (-φ a) ((QuantumTorus.eUnit t ω a)⁻¹ : (QuantumTorus k t ω)ˣ).val, ?_, ?_⟩,
    rfl⟩
  · rw [hahnMono, HahnSeries.single_mul_single, add_neg_cancel, ← QuantumTorus.coe_eUnit,
      Units.mul_inv, HahnSeries.single_zero_one]
  · rw [hahnMono, HahnSeries.single_mul_single, neg_add_cancel, ← QuantumTorus.coe_eUnit,
      Units.inv_mul, HahnSeries.single_zero_one]

/-- A power series with constant coefficient `1` is invertible. -/
theorem isUnit_of_constantCoeff_eq_one {A : Type*} [Ring A] {x : PowerSeries A}
    (h : PowerSeries.constantCoeff x = 1) : IsUnit x :=
  ⟨⟨x, _, PowerSeries.mul_invOfUnit x 1 h, PowerSeries.invOfUnit_mul x 1 h⟩, rfl⟩

/-- Quantum dilogarithms of the completion are invertible. -/
theorem isUnit_hahnDilog (c : Λ) : IsUnit (hahnDilog t ω φ c) :=
  (isUnit_of_constantCoeff_eq_one (constantCoeff_dilog _)).map (HahnSeries.ofPowerSeries ℤ _)

/-- The coefficients of the quantum dilogarithm of `e c`: at `j φ c` it is the multiple
`dilogCoeff j` of `e c ^ j`. -/
theorem coeff_hahnDilog {c : Λ} (hc : 0 < φ c) (n : ℕ) :
    (hahnDilog t ω φ c).coeff n = if (φ c).toNat ∣ n then
      dilogCoeff ((t : k) ^ 2) (n / (φ c).toNat) • QuantumTorus.e t ω c ^ (n / (φ c).toNat)
        else 0 := by
  rw [hahnDilog, HahnSeries.ofPowerSeries_apply_coeff, gradedMonomial,
    coeff_dilog_monomial _ (by omega)]

/-- Moving a monomial to the left past a quantum dilogarithm rescales the argument by the
commutation scalar. -/
theorem hahnDilog_mul_hahnMono (hω : ∀ a b, ω b a = -ω a b) {c : Λ} (hc : 0 < φ c) (a : Λ) :
    hahnDilog t ω φ c * hahnMono t ω φ a = hahnMono t ω φ a * HahnSeries.ofPowerSeries ℤ _
      (dilog ((t : k) ^ 2) (((t ^ (2 * ω c a) : kˣ) : k) • gradedMonomial t ω φ c)) := by
  have h0 : PowerSeries.constantCoeff (gradedMonomial t ω φ c) = 0 :=
    constantCoeff_gradedMonomial hc
  set x : PowerSeries (QuantumTorus k t ω) := PowerSeries.monomial 0 (QuantumTorus.e t ω a) with hx
  have hcomm : gradedMonomial t ω φ c * x =
      ((t ^ (2 * ω c a) : kˣ) : k) • (x * gradedMonomial t ω φ c) := by
    rw [hx, gradedMonomial, PowerSeries.monomial_mul_monomial, PowerSeries.monomial_mul_monomial,
      QuantumTorus.e_mul_e_comm, hω c a, sub_neg_eq_add, ← two_mul, monomial_smul, add_comm]
  have hm : hahnMono t ω φ a =
      HahnSeries.ofPowerSeries ℤ _ x * HahnSeries.single (φ a) 1 := by
    rw [hx, ofPowerSeries_monomial, HahnSeries.single_mul_single, Nat.cast_zero, zero_add, mul_one,
      hahnMono]
  have hcentral : ∀ y : HahnSeries ℤ (QuantumTorus k t ω),
      HahnSeries.single (φ a) 1 * y = y * HahnSeries.single (φ a) 1 := by
    intro y
    ext m
    rw [HahnSeries.coeff_single_mul, HahnSeries.coeff_mul_single, one_mul, mul_one]
  rw [hahnDilog, hm, ← mul_assoc, ← map_mul, dilog_mul_of_comm h0 hcomm, map_mul, mul_assoc,
    ← hcentral, ← mul_assoc]

/-- The conjugation rule for `ω c a = 2 s` with `s = m ≥ 0`. -/
theorem hahnDilog_mul_hahnMono_nonneg (hω : ∀ a b, ω b a = -ω a b)
    (hq : ∀ m : ℕ, 0 < m → ((t : k) ^ 2) ^ (2 * m) ≠ 1) {c : Λ} (hc : 0 < φ c) {a : Λ} {m : ℕ}
    (h : ω c a = 2 * m) :
    hahnDilog t ω φ c * hahnMono t ω φ a = hahnMono t ω φ a *
      ((List.range m).map fun r => 1 + ((t : k) ^ 2) ^ (2 * r + 1) • hahnMono t ω φ c).prod *
        hahnDilog t ω φ c := by
  have h0 : PowerSeries.constantCoeff (gradedMonomial t ω φ c) = 0 :=
    constantCoeff_gradedMonomial hc
  have hscalar : ((t ^ (2 * ω c a) : kˣ) : k) = ((t : k) ^ 2) ^ (2 * m) := by
    rw [h, ← pow_mul, show (2 : ℤ) * (2 * m) = ((2 * (2 * m) : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, Units.val_pow_eq_pow_val]
  rw [hahnDilog_mul_hahnMono hω hc, hscalar, dilog_pow_smul hq h0, map_mul, ← mul_assoc,
    ← hahnDilog, map_list_prod, List.map_reverse, List.map_map]
  congr 2
  rw [(List.reverse_perm _).prod_eq']
  · refine congrArg List.prod (List.map_congr_left fun r _ => ?_)
    simp only [Function.comp_apply, map_add, map_one, ofPowerSeries_smul,
      ofPowerSeries_gradedMonomial hc.le]
  · rw [List.pairwise_reverse, List.pairwise_map]
    refine List.pairwise_of_forall fun r s => ((Commute.one_left _).add_left
      (((Commute.one_right _).add_right ((Commute.refl _).smul_right _)).smul_left _)).map _

/-- The conjugation rule for `ω c a = 2 s` with `s = -m ≤ 0`: the inverse product appears, with
the inverse parameter. -/
theorem hahnDilog_mul_hahnMono_nonpos (hω : ∀ a b, ω b a = -ω a b)
    (hq : ∀ m : ℕ, 0 < m → ((t : k) ^ 2) ^ (2 * m) ≠ 1) {c : Λ} (hc : 0 < φ c) {a : Λ} {m : ℕ}
    (h : ω c a = -(2 * m)) :
    IsUnit ((List.range m).map fun r =>
        1 + (((t : k) ^ 2)⁻¹) ^ (2 * r + 1) • hahnMono t ω φ c).prod ∧
      hahnDilog t ω φ c * hahnMono t ω φ a = hahnMono t ω φ a *
        Ring.inverse ((List.range m).map fun r =>
          1 + (((t : k) ^ 2)⁻¹) ^ (2 * r + 1) • hahnMono t ω φ c).prod *
          hahnDilog t ω φ c := by
  set q := (t : k) ^ 2 with hqdef
  set g := gradedMonomial t ω φ c with hg
  have hq0 : q ≠ 0 := pow_ne_zero 2 t.ne_zero
  have h0 : PowerSeries.constantCoeff g = 0 := constantCoeff_gradedMonomial hc
  have hscalar : ((t ^ (2 * ω c a) : kˣ) : k) = (q ^ (2 * m))⁻¹ := by
    rw [h, hqdef, ← pow_mul, show (2 : ℤ) * -(2 * m) = -((2 * (2 * m) : ℕ) : ℤ) by
      push_cast; ring, zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
  set w := (q ^ (2 * m))⁻¹ • g with hw
  have hw0 : PowerSeries.constantCoeff w = 0 := by
    rw [hw, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, LinearMap.map_smul_of_tower,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, smul_zero]
  have hgw : g = q ^ (2 * m) • w := by
    rw [hw, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hq0), one_smul]
  set P := ((List.range m).map fun r => 1 + q⁻¹ ^ (2 * r + 1) • g).prod with hP
  have hP' : ((List.range m).map fun r => 1 + q ^ (2 * r + 1) • w).reverse.prod = P := by
    rw [hP]
    refine congrArg List.prod (List.ext_getElem (by simp) fun r h1 h2 => ?_)
    simp only [List.getElem_reverse, List.getElem_map, List.getElem_range, List.length_map,
      List.length_range, hw, smul_smul, inv_pow] at *
    simp only [List.length_reverse, List.length_map, List.length_range] at h1
    congr 2
    rw [← div_eq_mul_inv, div_eq_iff (pow_ne_zero _ hq0), ← div_eq_inv_mul,
      eq_div_iff (pow_ne_zero _ hq0), ← pow_add]
    congr 1
    omega
  have hPu : IsUnit P := by
    refine isUnit_of_constantCoeff_eq_one ?_
    rw [hP, map_list_prod, List.map_map]
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx
    rw [Function.comp_apply, map_add, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      LinearMap.map_smul_of_tower, PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, smul_zero,
      add_zero]
  have hD : dilog q w = Ring.inverse P * dilog q g := by
    conv_rhs => rw [hgw, dilog_pow_smul hq hw0, hP', ← mul_assoc,
      Ring.inverse_mul_cancel _ hPu, one_mul]
  set f := HahnSeries.ofPowerSeries ℤ (QuantumTorus k t ω) with hf
  have hmap : f P = ((List.range m).map fun r =>
      1 + q⁻¹ ^ (2 * r + 1) • hahnMono t ω φ c).prod := by
    rw [hP, map_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun r _ => ?_)
    simp only [Function.comp_apply, map_add, map_one, hf, ofPowerSeries_smul, hg,
      ofPowerSeries_gradedMonomial hc.le]
  have hinv : f (Ring.inverse P) = Ring.inverse (f P) := by
    obtain ⟨u, hu⟩ := hPu
    rw [← hu, Ring.inverse_unit]
    exact (Ring.inverse_unit (Units.map f.toMonoidHom u)).symm
  refine ⟨hmap ▸ hPu.map f, ?_⟩
  rw [hahnDilog_mul_hahnMono hω hc, ← hqdef, ← hg, hscalar, ← hw, hD, map_mul, ← hmap, ← hinv,
    ← mul_assoc]
  rfl

end QuasiRFactorisation
