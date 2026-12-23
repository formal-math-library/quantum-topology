/-
The level of a normal congruence subgroup of the modular group.
-/
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Group

/-!
# The level of a normal congruence subgroup of `SL(2, ℤ)`

Let `H` be a normal subgroup of `SL(2, ℤ)` that contains the principal congruence subgroup
`Γ(M)` for some `M ≠ 0`. The least `m > 0` with `Γ(m) ≤ H` (the level of `H`) is then the order
of `T = !![1, 1; 0, 1]` modulo `H`. This is the normal case of Wohlfahrt's theorem on the level
of a congruence subgroup.

## Main results

* `ModularGroup.Gamma_le_of_T_pow_mem`: if `H` is normal, `Γ(M) ≤ H`, `d ∣ M` and `T ^ d ∈ H`,
  then `Γ(d) ≤ H`.
* `ModularGroup.Gamma_le_ker_iff_orderOf_map_T_dvd`: for a homomorphism `f` out of `SL(2, ℤ)`
  whose kernel contains some `Γ(M)`, `M ≠ 0`: `Γ(m) ≤ ker f` if and only if the order of `f T`
  divides `m`.
* `ModularGroup.finite_range_of_Gamma_le_ker`: such a homomorphism has finite image.

## Proof

Work modulo `M`. A matrix `g ≡ 1` modulo `d` can be multiplied by a lower unitriangular matrix
in `H` so that its upper left entry `u` becomes invertible modulo `M`
(`ModularGroup.exists_isCoprime_add_mul`); two further unitriangular factors in `H` clear the
off-diagonal entries modulo `M`, and the remaining diagonal matrix `diag(u, u⁻¹)` is, modulo `M`,
the product of four unitriangular matrices, each of which is conjugate to an element of `H`.
-/

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups

namespace ModularGroup

/-- For coprime integers `a`, `b` and a nonzero integer `M`, some member `a + b * y` of the
residue class of `a` modulo `b` is coprime to `M`. -/
theorem exists_isCoprime_add_mul (a b : ℤ) {M : ℤ} (hM : M ≠ 0) (hab : IsCoprime a b) :
    ∃ y : ℤ, IsCoprime (a + b * y) M := by
  classical
  let ps : Finset ℕ := M.natAbs.primeFactors.filter (fun p => ¬ (p : ℤ) ∣ a)
  refine ⟨((ps.prod id : ℕ) : ℤ), ?_⟩
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs]
  apply Nat.Coprime.symm
  apply Nat.coprime_of_dvd
  intro p pp hpM hp
  have hpM' : p ∈ M.natAbs.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨pp, hpM, Int.natAbs_ne_zero.mpr hM⟩
  have hp' : (p : ℤ) ∣ a + b * ((ps.prod id : ℕ) : ℤ) := Int.natCast_dvd.mpr hp
  by_cases hpa : (p : ℤ) ∣ a
  · have h1 : (p : ℤ) ∣ b * ((ps.prod id : ℕ) : ℤ) := (Int.dvd_add_right hpa).mp hp'
    have pp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp pp
    rcases pp'.dvd_or_dvd h1 with h | h
    · exact pp'.not_isUnit (hab.isUnit_of_dvd' hpa h)
    · have h2 : p ∣ ps.prod id := Int.natCast_dvd_natCast.mp h
      obtain ⟨q, hq, hq'⟩ := (pp.prime.dvd_finsetProd_iff id).mp h2
      rw [Finset.mem_filter, Nat.mem_primeFactors] at hq
      have : p = q := (Nat.prime_dvd_prime_iff_eq pp hq.1.1).mp hq'
      subst this
      exact hq.2 hpa
  · have hps : p ∈ ps := Finset.mem_filter.mpr ⟨hpM', hpa⟩
    have h1 : (p : ℤ) ∣ b * ((ps.prod id : ℕ) : ℤ) :=
      Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem id hps)) b
    exact hpa ((Int.dvd_add_left h1).mp hp')

/-- The conjugate `S * T ^ (-k) * S⁻¹` is the lower unitriangular matrix `!![1, 0; k, 1]`. -/
theorem coe_S_mul_T_zpow_mul_S_inv (k : ℤ) :
    ((S * T ^ (-k) * S⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; k, 1] := by
  rw [S_inv]
  simp only [coe_mul, coe_neg, coe_S, coe_T_zpow, Matrix.mul_fin_two, Matrix.neg_of]
  simp

/-- The `m`-th power of `T` lies in the principal congruence subgroup of level `m`. -/
theorem T_pow_mem_Gamma (m : ℕ) : T ^ m ∈ Gamma m := by
  have h := ModularGroup_T_pow_mem_Gamma (m : ℤ) (m : ℤ) dvd_rfl
  rwa [zpow_natCast, Int.natAbs_natCast] at h

/-- The principal congruence subgroups decrease along divisibility. -/
theorem Gamma_le_Gamma_of_dvd {d m : ℕ} (h : d ∣ m) : Gamma m ≤ Gamma d := by
  intro g hg
  have key : ∀ x y : ℤ, (x : ZMod m) = y → (x : ZMod d) = y := by
    intro x y hxy
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hxy ⊢
    exact dvd_trans (Int.natCast_dvd_natCast.mpr h) hxy
  obtain ⟨h00, h01, h10, h11⟩ := Gamma_mem.mp hg
  refine Gamma_mem.mpr ⟨?_, ?_, ?_, ?_⟩
  · exact_mod_cast key _ 1 (by exact_mod_cast h00)
  · exact_mod_cast key _ 0 (by exact_mod_cast h01)
  · exact_mod_cast key _ 0 (by exact_mod_cast h10)
  · exact_mod_cast key _ 1 (by exact_mod_cast h11)

/-- If a subgroup `H` contains the principal congruence subgroup of level `M`, then a matrix
with the same reduction modulo `M` as an element of `H` lies in `H`. -/
theorem mem_of_map_eq_of_Gamma_le {M : ℕ} {H : Subgroup SL(2, ℤ)} (hH : Gamma M ≤ H)
    {g h : SL(2, ℤ)} (hh : h ∈ H)
    (hgh : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod M)) g =
      Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod M)) h) : g ∈ H := by
  have : g * h⁻¹ ∈ Gamma M := by
    rw [Gamma_mem', map_mul, map_inv, hgh, mul_inv_cancel]
  simpa using H.mul_mem (hH this) hh

/-- Wohlfahrt's theorem for normal subgroups: a normal subgroup `H` of `SL(2, ℤ)` that contains
the principal congruence subgroup of level `M ≠ 0` and the power `T ^ d`, where `d` divides `M`,
contains the principal congruence subgroup of level `d`. -/
theorem Gamma_le_of_T_pow_mem {H : Subgroup SL(2, ℤ)} [hn : H.Normal] {M d : ℕ} (hM : M ≠ 0)
    (hdM : d ∣ M) (hH : Gamma M ≤ H) (hT : T ^ d ∈ H) : Gamma d ≤ H := by
  intro g hg
  have hTk : ∀ k : ℤ, (d : ℤ) ∣ k → T ^ k ∈ H := by
    rintro k ⟨j, rfl⟩
    rw [_root_.zpow_mul, zpow_natCast]
    exact H.zpow_mem hT j
  have hLk : ∀ k : ℤ, (d : ℤ) ∣ k → S * T ^ (-k) * S⁻¹ ∈ H := fun k hk =>
    hn.conj_mem _ (hTk _ ((dvd_neg).mpr hk)) S
  obtain ⟨h00, h01, h10, h11⟩ := Gamma_mem.mp hg
  obtain ⟨a, b, c, e, hgm⟩ : ∃ a b c e : ℤ, (g : Matrix (Fin 2) (Fin 2) ℤ) = !![a, b; c, e] :=
    ⟨_, _, _, _, Matrix.eta_fin_two _⟩
  have hdet : a * e - b * c = 1 := by
    have := g.det_coe
    rwa [hgm, Matrix.det_fin_two_of] at this
  simp only [hgm, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val',
    Matrix.cons_val_fin_one] at h00 h01 h10 h11
  have da : (d : ℤ) ∣ a - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [h00, sub_self]
  have db : (d : ℤ) ∣ b := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h01
  have dc : (d : ℤ) ∣ c := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h10
  have hcop : IsCoprime a (b * d) := by
    apply IsCoprime.mul_right
    · exact ⟨e, -c, by linarith⟩
    · obtain ⟨t, ht⟩ := da
      exact ⟨1, -t, by linarith⟩
  -- `u = a + b * d * y` is invertible modulo `M`, with inverse `ū`
  obtain ⟨y, hy⟩ := exists_isCoprime_add_mul a (b * d) (M := (M : ℤ))
    (by exact_mod_cast hM) hcop
  obtain ⟨ū, v, huv⟩ := hy
  have hL : ∀ k : ℤ,
      ((S * T ^ (-k) * S⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; k, 1] :=
    coe_S_mul_T_zpow_mul_S_inv
  have huv' : (ū : ZMod M) * ((a : ZMod M) + b * d * y) = 1 := by
    have := congrArg (Int.cast : ℤ → ZMod M) huv
    push_cast at this
    simpa using this
  have hdet' : (a : ZMod M) * e - b * c = 1 := by
    have := congrArg (Int.cast : ℤ → ZMod M) hdet
    push_cast at this
    exact this
  have dU : (d : ℤ) ∣ a + b * d * y - 1 := by
    have : a + b * d * y - 1 = (a - 1) + d * (b * y) := by ring
    rw [this]
    exact dvd_add da (dvd_mul_right _ _)
  have dū : (d : ℤ) ∣ ū - 1 := by
    have : ū - 1 = -(ū * (a + b * d * y - 1)) - v * M := by linear_combination huv
    rw [this]
    exact dvd_sub ((dvd_neg).mpr (dvd_mul_of_dvd_right dU _))
      (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hdM) _)
  -- an element of `H` congruent to `diag(u, ū)` modulo `M`
  have hw : (S * T ^ (-(ū - 1)) * S⁻¹) * T * (S * T ^ (-(a + b * d * y - 1)) * S⁻¹) *
      T ^ (-ū) ∈ H := by
    have e1 : (S * T ^ (-(ū - 1)) * S⁻¹) * T * (S * T ^ (-(a + b * d * y - 1)) * S⁻¹) *
        T ^ (-ū) = (S * T ^ (-(ū - 1)) * S⁻¹) *
          (T * (S * T ^ (-(a + b * d * y - 1)) * S⁻¹) * T⁻¹) * T ^ (-(ū - 1)) := by
      rw [show -(ū - 1) = 1 + -ū by ring, _root_.zpow_add, zpow_one]
      group
    rw [e1]
    exact H.mul_mem (H.mul_mem (hLk _ dū) (hn.conj_mem _ (hLk _ dU) T))
      (hTk _ ((dvd_neg).mpr dū))
  -- `g`, multiplied by three unitriangular elements of `H`, is congruent to it modulo `M`
  have hg3 : (S * T ^ (-(-ū * (c + e * d * y))) * S⁻¹) * g * (S * T ^ (-(d * y)) * S⁻¹) *
      T ^ (-ū * b) ∈ H := by
    refine mem_of_map_eq_of_Gamma_le hH hw ?_
    ext i j
    simp only [SL_reduction_mod_hom_val, coe_mul, hL, coe_T_zpow, hgm, Matrix.mul_fin_two, coe_T]
    fin_cases i <;> fin_cases j
    · simp
      ring
    · simp
      linear_combination (1 - (b : ZMod M)) * huv'
    · simp
      linear_combination (-((c : ZMod M) + e * d * y + 1)) * huv'
    · simp
      linear_combination (((c : ZMod M) + e * d * y) * ū * b + ū - e) * huv' +
        (ū : ZMod M) * hdet'
  have e2 : g = (S * T ^ (-(-ū * (c + e * d * y))) * S⁻¹)⁻¹ *
      ((S * T ^ (-(-ū * (c + e * d * y))) * S⁻¹) * g * (S * T ^ (-(d * y)) * S⁻¹) *
        T ^ (-ū * b)) * (T ^ (-ū * b))⁻¹ * (S * T ^ (-(d * y)) * S⁻¹)⁻¹ := by
    group
  rw [e2]
  refine H.mul_mem (H.mul_mem (H.mul_mem (H.inv_mem (hLk _ ?_)) hg3) (H.inv_mem (hTk _ ?_)))
    (H.inv_mem (hLk _ (dvd_mul_right _ _)))
  · refine dvd_mul_of_dvd_right (dvd_add dc ?_) _
    have : e * d * y = d * (e * y) := by ring
    rw [this]
    exact dvd_mul_right _ _
  · exact dvd_mul_of_dvd_right db _

section Hom

variable {G : Type*} [Group G] (f : SL(2, ℤ) →* G)

/-- If the kernel of a homomorphism `f` out of `SL(2, ℤ)` contains the principal congruence
subgroup of level `m`, then the order of `f T` divides `m`. -/
theorem orderOf_map_T_dvd_of_Gamma_le_ker {m : ℕ} (h : Gamma m ≤ f.ker) : orderOf (f T) ∣ m := by
  apply orderOf_dvd_of_pow_eq_one
  rw [← map_pow]
  exact h (T_pow_mem_Gamma m)

/-- The level of the kernel of a homomorphism `f` out of `SL(2, ℤ)`: if the kernel contains the
principal congruence subgroup of some level `M ≠ 0`, then it contains the one of level `m`
exactly when the order of `f T` divides `m`. -/
theorem Gamma_le_ker_iff_orderOf_map_T_dvd {M : ℕ} (hM : M ≠ 0) (hf : Gamma M ≤ f.ker) (m : ℕ) :
    Gamma m ≤ f.ker ↔ orderOf (f T) ∣ m := by
  refine ⟨orderOf_map_T_dvd_of_Gamma_le_ker f, fun h => ?_⟩
  have hd : Gamma (orderOf (f T)) ≤ f.ker := by
    refine Gamma_le_of_T_pow_mem hM (orderOf_map_T_dvd_of_Gamma_le_ker f hf) hf ?_
    rw [MonoidHom.mem_ker, map_pow, pow_orderOf_eq_one]
  exact (Gamma_le_Gamma_of_dvd h).trans hd

/-- A homomorphism out of `SL(2, ℤ)` whose kernel contains a principal congruence subgroup of
nonzero level has finite image. -/
theorem finite_range_of_Gamma_le_ker {M : ℕ} (hM : M ≠ 0) (hf : Gamma M ≤ f.ker) :
    Finite f.range := by
  have : NeZero M := ⟨hM⟩
  have h1 : f.ker.FiniteIndex := Subgroup.finiteIndex_of_le hf
  have h2 : Finite (SL(2, ℤ) ⧸ f.ker) := Subgroup.finite_quotient_of_finiteIndex
  exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange f).toEquiv

end Hom

end ModularGroup
