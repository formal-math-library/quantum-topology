/-
Torsion and commutation in two-cone groups.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.TwoConeAbelian
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Torsion and commutation in two-cone groups

Modulo the fibre an element of finite order of a two-cone group is a conjugate of a power of a
cone, so when each invariant is prime to its multiplicity the group is torsion free. The two
cones do not commute.

## Main results

* `Manifold3.IsTwoConeGroup.eq_one_of_zpow_eq_one_of_isCoprime`
* `Manifold3.IsTwoConeGroup.exists_not_commute`
-/

namespace Manifold3.IsTwoConeGroup

open Monoid

variable {P : Type*} [Group P] {q r : ℕ} {a b : ℤ} {x y h : P}

/-- A cone to a power times the fibre to a power is of finite order only when it is trivial. -/
private theorem zpow_mul_zpow_eq_one (hP : IsTwoConeGroup q r a b x y h) (hq : 2 ≤ q) (hr : 2 ≤ r)
    {z : P} {s : ℕ} {c : ℤ} (hs : s ≠ 0) (hcop : IsCoprime (s : ℤ) c) (hrel : z ^ s * h ^ c = 1)
    {k j n : ℤ} (hn : n ≠ 0) (hg : (z ^ k * h ^ j) ^ n = 1) : z ^ k * h ^ j = 1 := by
  have hc : Commute z h := hP.commute_fibre z
  have hzs : z ^ (s : ℤ) = h ^ (-c) := by
    rw [zpow_natCast, zpow_neg]
    exact mul_eq_one_iff_eq_inv.1 hrel
  have h1 : h ^ ((-(c * k) + j * s) * n) = 1 := by
    calc h ^ ((-(c * k) + j * s) * n) = ((z ^ k * h ^ j) ^ n) ^ (s : ℤ) := by
          rw [← zpow_mul, (hc.zpow_zpow k j).mul_zpow, ← zpow_mul, ← zpow_mul,
            show k * (n * (s : ℤ)) = (s : ℤ) * (k * n) by ring, zpow_mul z, hzs, ← zpow_mul,
            ← zpow_add]
          congr 1
          ring
      _ = 1 := by rw [hg, one_zpow]
  have h2 : -(c * k) + j * s = 0 :=
    (mul_eq_zero.1 (hP.eq_zero_of_zpow_eq_one (by omega) (by omega) h1)).resolve_right hn
  obtain ⟨k', rfl⟩ : (s : ℤ) ∣ k := hcop.dvd_of_dvd_mul_left ⟨j, by linarith⟩
  obtain rfl : j = c * k' :=
    mul_right_cancel₀ (Int.natCast_ne_zero.2 hs) (by linarith : j * (s : ℤ) = c * k' * s)
  rw [zpow_mul, hzs, ← zpow_mul, ← zpow_add]
  simp

/-- **No torsion.** When the invariants are prime to the multiplicities an element of finite order
is trivial. -/
theorem eq_one_of_zpow_eq_one_of_isCoprime (hP : IsTwoConeGroup q r a b x y h) (hq : 2 ≤ q)
    (hr : 2 ≤ r) (hqa : IsCoprime (q : ℤ) a) (hrb : IsCoprime (r : ℤ) b) {g : P} {n : ℤ}
    (hn : n ≠ 0) (hg : g ^ n = 1) : g = 1 := by
  classical
  obtain ⟨π, hx, hy, hh, hsurj, hker⟩ := hP.exists_proj
  have hfin : IsOfFinOrder (π g) := isOfFinOrder_iff_zpow_eq_one.2
    ⟨n, hn, by rw [← map_zpow, hg, map_one]⟩
  obtain ⟨i, m, u, hu⟩ := CoprodI.exists_conj_of_isOfFinOrder hfin
  obtain ⟨v, rfl⟩ := hsurj u
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective (Multiplicative.toAdd m)
  have hm : m = coneFactorGen q r i ^ k := by
    rw [coneFactorGen, ← ofAdd_zsmul, zsmul_one, hk, ofAdd_toAdd]
  have hz : π (cond i y x ^ k) = CoprodI.of m := by
    rw [map_zpow, hm, map_zpow]
    cases i <;> simp [hx, hy, coneElem]
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 (hker ((cond i y x ^ k)⁻¹ * (v⁻¹ * g * v)) (by
    rw [map_mul, map_inv, map_mul, map_mul, map_inv, hz, hu]
    group))
  have hgv : cond i y x ^ k * h ^ j = v⁻¹ * g * v := by rw [hj, mul_inv_cancel_left]
  have hpow : (cond i y x ^ k * h ^ j) ^ n = 1 := by
    rw [hgv, show v⁻¹ * g * v = v⁻¹ * g * v⁻¹⁻¹ by rw [inv_inv], conj_zpow, hg, mul_one,
      mul_inv_cancel]
  have h1 : v⁻¹ * g * v = 1 := hgv ▸ by
    cases i
    · exact hP.zpow_mul_zpow_eq_one hq hr (by omega) hqa hP.rel_left hn hpow
    · exact hP.zpow_mul_zpow_eq_one hq hr (by omega) hrb hP.rel_right hn hpow
  calc g = v * (v⁻¹ * g * v) * v⁻¹ := by group
    _ = 1 := by rw [h1, mul_one, mul_inv_cancel]

/-- The group is not commutative. -/
theorem exists_not_commute (hP : IsTwoConeGroup q r a b x y h) (hq : 2 ≤ q) (hr : 2 ≤ r) :
    ∃ g g' : P, ¬Commute g g' := by
  refine ⟨x, y, fun hc => ?_⟩
  obtain ⟨π, hx, hy, hh, -, -⟩ := hP.exists_proj
  have hpow : ∀ {z : P} {s : ℕ} {c : ℤ}, z ^ s * h ^ c = 1 → π z ^ (s : ℤ) = 1 :=
    fun {z s c} e => by
    rw [zpow_natCast, ← map_pow, eq_inv_of_mul_eq_one_left e, map_inv, map_zpow, hh, one_zpow,
      inv_one]
  have h1 : coneProd q r ^ ((q : ℤ) * r) = 1 := by
    rw [coneProd, ← hx, ← hy, (hc.map π).mul_zpow, zpow_mul, hpow hP.rel_left, mul_comm (q : ℤ),
      zpow_mul, hpow hP.rel_right, one_zpow, one_zpow, mul_one]
  rcases mul_eq_zero.1 (eq_zero_of_coneProd_zpow_eq_one hq hr h1) with e | e <;> omega

end Manifold3.IsTwoConeGroup
