/-
The monic Drinfeld polynomial from the relations of the quantum loop algebra of sl(2).
-/
import Canon.Lemmas.QuantumLoop.DrinfeldPolynomial
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Highest `ℓ`-weight vectors of finite-dimensional representations of quantum loop `sl(2)`

The operators `xp a`, `xm a` (`a : ℤ`), `h r`, `ψp s`, `ψm s` (for `ψ⁺ s`, `ψ⁻ (-s)`) satisfy the
relations of the quantum loop algebra of `sl(2)` in Drinfeld's presentation with trivial central
charge.  A highest `ℓ`-weight vector then has one Drinfeld polynomial.

## Main statement

* `QuantumLoop.exists_monic_drinfeld_of_relations`.
-/

namespace QuantumLoop

open Polynomial Finset

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **Drinfeld polynomial of a highest `ℓ`-weight vector.**  If a nonzero vector of a
finite-dimensional representation of the quantum loop algebra of `sl(2)`, `q` not a root of unity,
is killed by every `xp a` and has eigenvalues `Ψ s`, `Ψm s` of `ψp s`, `ψm s`, with `q^N` that of
`ψp 0`, then a monic polynomial `R` of degree `N` with nonzero constant term has
`q^N R(q⁻² u) / R(u)` expand to `Ψ` at `0` and to `Ψm` at infinity, and `(xm 1)^r`, `(xm (-1))^r`
kill the vector for `r > N`. -/
theorem exists_monic_drinfeld_of_relations {q : K} (hq0 : q ≠ 0)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {xp xm h : ℤ → Module.End K V}
    {ψp ψm : ℕ → Module.End K V} (hk : ψm 0 * ψp 0 = 1) (hk' : ψp 0 * ψm 0 = 1)
    (hkxm : ∀ l, ψp 0 * xm l = (q ^ 2)⁻¹ • (xm l * ψp 0))
    (hψp : ∀ s : ℕ, (s : K) • ψp s =
      ∑ t ∈ range s, ((q - q⁻¹) * (t + 1 : ℕ)) • (h (t + 1 : ℕ) * ψp (s - 1 - t)))
    (hψm : ∀ s : ℕ, (s : K) • ψm s =
      ∑ t ∈ range s, ((q⁻¹ - q) * (t + 1 : ℕ)) • (h (-(t + 1 : ℕ)) * ψm (s - 1 - t)))
    (hh : ∀ r l : ℤ, r ≠ 0 → h r * xm l - xm l * h r =
      -(((q ^ 2) ^ r - ((q ^ 2)⁻¹) ^ r) / ((q - q⁻¹) * r)) • xm (l + r))
    (hxx : ∀ a l : ℤ, xm (a + 1) * xm l - (q ^ 2)⁻¹ • (xm l * xm (a + 1)) =
      (q ^ 2)⁻¹ • (xm a * xm (l + 1)) - xm (l + 1) * xm a)
    (hpm : ∀ a b : ℤ, xp a * xm b - xm b * xp a = (q - q⁻¹)⁻¹ •
      ((if 0 ≤ a + b then ψp (a + b).toNat else 0) -
        if a + b ≤ 0 then ψm (-(a + b)).toNat else 0))
    {v : V} (hv : v ≠ 0) {Ψ Ψm : ℕ → K} {N : ℤ} (hxv : ∀ a, xp a v = 0)
    (hψpv : ∀ s, ψp s v = Ψ s • v) (hψmv : ∀ s, ψm s v = Ψm s • v) (hΨ0 : Ψ 0 = q ^ N) :
    ∃ R : K[X], R.Monic ∧ (R.natDegree : ℤ) = N ∧ R.coeff 0 ≠ 0 ∧
      PowerSeries.mk Ψ * (R : PowerSeries K) = PowerSeries.C (q ^ R.natDegree) *
        PowerSeries.rescale (q ^ 2)⁻¹ (R : PowerSeries K) ∧
      PowerSeries.mk Ψm * (R.reflect R.natDegree : PowerSeries K) =
        PowerSeries.C (q ^ R.natDegree)⁻¹ *
          PowerSeries.rescale (q ^ 2) (R.reflect R.natDegree : PowerSeries K) ∧
      ∀ r, R.natDegree < r → (xm 1 ^ r) v = 0 ∧ (xm (-1) ^ r) v = 0 := by
  have hq1 : q - q⁻¹ ≠ 0 := fun hz => by
    rw [sub_eq_zero] at hz
    exact hq 2 (by omega) (by nth_rewrite 1 [sq, hz]; exact inv_mul_cancel₀ hq0)
  have hq1' : q⁻¹ - q⁻¹⁻¹ ≠ 0 := by
    rw [inv_inv, ← neg_sub]
    exact neg_ne_zero.2 hq1
  have hkv : ψp 0 v = q ^ N • v := by rw [hψpv, hΨ0]
  obtain ⟨n, rfl, hnil⟩ := exists_natCast_eq_and_pow_succ_eq_zero hq0 hq (e := xp (-1)) (f := xm 1)
    (hkxm 1) hk (by simpa using hpm (-1) 1) hv (hxv _) hkv
  obtain ⟨n', hn', hnil'⟩ := exists_natCast_eq_and_pow_succ_eq_zero hq0 hq (e := xp 1)
    (f := xm (-1)) (hkxm (-1)) hk (by simpa using hpm 1 (-1)) hv (hxv _) hkv
  obtain rfl : n = n' := by exact_mod_cast hn'.symm
  rw [zpow_natCast] at hΨ0 hkv
  -- the positive side
  have hff : ∀ a l : ℕ, xm (a + 1 : ℕ) * xm (l : ℕ) + xm (l + 1 : ℕ) * xm (a : ℕ) =
      (q ^ 2)⁻¹ • (xm (l : ℕ) * xm (a + 1 : ℕ) + xm (a : ℕ) * xm (l + 1 : ℕ)) := fun a l => by
    have h1 := hxx a l
    push_cast
    linear_combination (norm := module) h1
  obtain ⟨P, -, hP0, hP⟩ := exists_drinfeld_polynomial hq0 hq (e := xp 0)
    (f := fun l : ℕ => xm l) (ψ := ψp) hff
    (psi_mul_eq_sum hq0 hq1 ψp (fun r : ℕ => h r) (fun l : ℕ => xm l) (fun l => hkxm l) hψp
      fun r l hr => by simpa using hh r l (by omega))
    (fun l => by
      rw [hpm, if_pos (by omega), if_neg (by omega), sub_zero]
      congr 2
      omega)
    hv (hxv 0) hψpv hΨ0 (fun r hr => by simpa using hnil r hr)
  -- the negative side, with `q⁻¹` for `q`
  have hb' : ((q⁻¹) ^ 2)⁻¹ = q ^ 2 := by rw [inv_pow, inv_inv]
  have hψmv0 : Ψm 0 = (q⁻¹) ^ n := by
    have h1 := LinearMap.congr_fun hk v
    rw [Module.End.mul_apply, hψpv, map_smul, hψmv, hΨ0, smul_smul, Module.End.one_apply] at h1
    have h2 : q ^ n * Ψm 0 = 1 := by
      rw [← sub_eq_zero]
      refine (smul_eq_zero.1 ?_).resolve_right hv
      rw [sub_smul, one_smul, h1, sub_self]
    rw [inv_pow]
    exact eq_inv_of_mul_eq_one_right h2
  have hkm : ∀ l, ψm 0 * xm l = q ^ 2 • (xm l * ψm 0) := fun l => by
    calc ψm 0 * xm l = q ^ 2 • (ψm 0 * ((q ^ 2)⁻¹ • (xm l * ψp 0)) * ψm 0) := by
          rw [mul_smul_comm, smul_mul_assoc, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hq0),
            one_smul, mul_assoc, mul_assoc, hk', mul_one]
      _ = q ^ 2 • (xm l * ψm 0) := by rw [← hkxm, ← mul_assoc, hk, one_mul]
  have hff' : ∀ a l : ℕ, xm (-(a + 1 : ℕ)) * xm (-(l : ℕ)) + xm (-(l + 1 : ℕ)) * xm (-(a : ℕ)) =
      ((q⁻¹) ^ 2)⁻¹ • (xm (-(l : ℕ)) * xm (-(a + 1 : ℕ)) + xm (-(a : ℕ)) * xm (-(l + 1 : ℕ))) := by
    intro a l
    have h1 := congrArg (q ^ 2 • ·) (hxx (-(a + 1 : ℕ)) (-(l + 1 : ℕ)))
    rw [show -((a + 1 : ℕ) : ℤ) + 1 = -(a : ℕ) by omega,
      show -((l + 1 : ℕ) : ℤ) + 1 = -(l : ℕ) by omega] at h1
    simp only [smul_sub, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hq0), one_smul] at h1
    rw [hb']
    linear_combination (norm := module) -h1
  obtain ⟨Q, hQd, hQ0, hQ⟩ := exists_drinfeld_polynomial (q := q⁻¹) (inv_ne_zero hq0)
    (fun m hm he => hq m hm (by rwa [inv_pow, inv_eq_one] at he)) (e := xp 0)
    (f := fun l : ℕ => xm (-l)) (ψ := ψm) hff'
    (psi_mul_eq_sum (inv_ne_zero hq0) hq1' ψm (fun r : ℕ => h (-r)) (fun l : ℕ => xm (-l))
      (fun l => by simpa [hb'] using hkm (-l))
      (fun s => by simpa using hψm s)
      fun r l hr => by
        rw [hh (-r) (-l) (by omega)]
        simp only [neg_add, Nat.cast_add, zpow_neg, zpow_natCast, inv_pow, inv_inv, Int.cast_neg,
          Int.cast_natCast, show (q - q⁻¹) * -(r : K) = (q⁻¹ - q) * r by ring])
    (fun l => by
      rw [hpm, if_neg (by omega), if_pos (by omega), zero_sub, inv_inv, ← neg_sub q, inv_neg,
        neg_smul, smul_neg]
      congr 3)
    hv (hxv 0) hψmv hψmv0 (fun r hr => by simpa using hnil' r hr)
  rw [hb', inv_pow] at hQ
  -- the recurrence
  have hψ1 := LinearMap.congr_fun (hψm 1) v
  simp only [sum_range_one, Nat.cast_one, zero_add, Nat.sub_self, one_smul, mul_one,
    LinearMap.smul_apply, Module.End.mul_apply, hψmv, map_smul, smul_smul] at hψ1
  have hψm0 : Ψm 0 ≠ 0 := by rw [hψmv0]; exact pow_ne_zero _ (inv_ne_zero hq0)
  set H := Ψm 1 / ((q⁻¹ - q) * Ψm 0)
  have hne : (q⁻¹ - q) * Ψm 0 ≠ 0 :=
    mul_ne_zero (by rw [← neg_sub]; exact neg_ne_zero.2 hq1) hψm0
  have hH : h (-1) v = H • v := by
    refine smul_right_injective V hne ?_
    simp only [smul_smul, H, mul_div_cancel₀ _ hne]
    exact hψ1.symm
  set c2 := -(((q ^ 2) ^ (-1 : ℤ) - ((q ^ 2)⁻¹) ^ (-1 : ℤ)) / ((q - q⁻¹) * ((-1 : ℤ) : K))) with hc2
  have hc2' : c2 ≠ 0 := by
    rw [hc2]
    refine neg_ne_zero.2 (div_ne_zero ?_ (mul_ne_zero hq1 (by simp)))
    rw [zpow_neg_one, zpow_neg_one, inv_inv, sub_ne_zero]
    exact fun he => hq 4 (by omega) (by
      field_simp at he
      linear_combination -he)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero K hv
  obtain ⟨D, hD, hrec⟩ := exists_shift_annihilator (c2⁻¹ • (h (-1) - H • 1)) (fun m => xm m v)
    (fun m => by
      have h1 := LinearMap.congr_fun (hh (-1) m (by omega)) v
      rw [← hc2, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, hH, map_smul,
        LinearMap.smul_apply] at h1
      simp only [LinearMap.smul_apply, LinearMap.sub_apply, Module.End.one_apply, h1, smul_smul,
        inv_mul_cancel₀ hc2', one_smul]
      rfl)
    ((φ v)⁻¹ • (φ.comp ((q - q⁻¹) • xp 0)))
  have hΦ : (fun m : ℤ => ((φ v)⁻¹ • (φ.comp ((q - q⁻¹) • xp 0))) (xm m v)) =
      extendSeq (PowerSeries.mk Ψ) - reflectSeq (PowerSeries.mk Ψm) := by
    funext m
    have h1 := LinearMap.congr_fun (hpm 0 m) v
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, hxv 0, map_zero, sub_zero,
      zero_add, LinearMap.smul_apply, LinearMap.sub_apply] at h1
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, h1, smul_smul, mul_inv_cancel₀ hq1,
      one_smul, smul_eq_mul]
    rcases lt_trichotomy m 0 with hm | rfl | hm
    · rw [if_neg (by omega), if_pos hm.le]
      simp [reflectSeq, extendSeq, hψmv, hm.le, not_le.2 hm]
      field_simp
    · simp [reflectSeq, extendSeq, hψpv, hψmv, ← sub_smul]
      field_simp
    · rw [if_pos hm.le, if_neg (by omega)]
      simp [reflectSeq, extendSeq, hψpv, hm.le, not_le.2 hm]
      field_simp
  rw [hΦ] at hrec
  obtain ⟨R, hRm, hRd, hR0, hR1, hR2⟩ := exists_monic_drinfeld hq0 hq hP0 hQd hQ0 hP hQ hD hrec
  subst hRd
  exact ⟨R, hRm, rfl, hR0, hR1, hR2, fun r hr => ⟨hnil r hr, hnil' r hr⟩⟩

end QuantumLoop
