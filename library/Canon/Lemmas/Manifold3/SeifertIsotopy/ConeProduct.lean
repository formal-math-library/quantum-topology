/-
The product of the two cone elements in the free product of two cyclic groups.
-/
import Canon.Lemmas.GroupTheory.FreeProductLetterCount
import Canon.Lemmas.Manifold3.SeifertIsotopy.TwoConeGroup

/-!
# The product of the cone elements

In the free product of the cyclic groups of orders `q` and `r`, the boundary class is the product
of the two generators. Its powers are conjugate only with equal exponents up to sign, and up to
nothing unless `q = r = 2`. Projections onto the factors separate the generators.

## Main definitions

* `Manifold3.coneProjection`: the projection onto a factor.

## Main results

* `Manifold3.natAbs_le_of_conj_coneProd`
* `Manifold3.eq_of_conj_coneProd_zpow`

This file contains lemmas and auxiliary definitions only.
-/

namespace Manifold3

open Monoid Monoid.CoprodI

variable {q r : ℕ}

/-- The projection of the free product onto the factor `i`. -/
def coneProjection (q r : ℕ) (i : Bool) : CoprodI (ConeFactor q r) →* ConeFactor q r i :=
  CoprodI.lift fun j => if h : j = i then h ▸ MonoidHom.id _ else 1

theorem coneProjection_of (i : Bool) (m : ConeFactor q r i) :
    coneProjection q r i (CoprodI.of m) = m := by
  simp [coneProjection]

theorem coneProjection_of_ne {i j : Bool} (h : j ≠ i) (m : ConeFactor q r j) :
    coneProjection q r i (CoprodI.of m) = 1 := by
  simp [coneProjection, h]

theorem coneProjection_coneElem (i : Bool) :
    coneProjection q r i (coneElem q r i) = coneFactorGen q r i :=
  coneProjection_of i _

theorem coneFactorGen_ne_one {i : Bool} (h : 2 ≤ cond i r q) : coneFactorGen q r i ≠ 1 := by
  have : Fact (1 < cond i r q) := ⟨h⟩
  intro e
  have e' : Multiplicative.toAdd (coneFactorGen q r i) =
      Multiplicative.toAdd (1 : ConeFactor q r i) := congrArg _ e
  exact one_ne_zero (α := ZMod (cond i r q)) e'

theorem coneFactorGen_inv_ne_self {i : Bool} (h : 3 ≤ cond i r q) :
    (coneFactorGen q r i)⁻¹ ≠ coneFactorGen q r i := by
  intro e
  have e' : -(1 : ZMod (cond i r q)) = 1 := congrArg Multiplicative.toAdd e
  have h2 : ((2 : ℕ) : ZMod (cond i r q)) = 0 := by
    rw [Nat.cast_ofNat, ← one_add_one_eq_two]
    nth_rw 1 [← e']
    exact neg_add_cancel 1
  rw [ZMod.natCast_eq_zero_iff] at h2
  have := Nat.le_of_dvd two_pos h2
  omega

/-- The product of the two cone elements. -/
def coneProd (q r : ℕ) : CoprodI (ConeFactor q r) := coneElem q r false * coneElem q r true

theorem coneProjection_coneProd (i : Bool) :
    coneProjection q r i (coneProd q r) = coneFactorGen q r i := by
  cases i <;>
    simp [coneProd, coneElem, coneProjection_of, coneProjection_of_ne]

/-- Powers of the product are shortest among their conjugates. -/
theorem natAbs_le_of_conj_coneProd (hq : 2 ≤ q) (hr : 2 ≤ r) {m n : ℤ}
    {u : CoprodI (ConeFactor q r)} (h : u * coneProd q r ^ m * u⁻¹ = coneProd q r ^ n) :
    n.natAbs ≤ m.natAbs := by
  classical
  let w := (NeWord.singleton (coneFactorGen q r false) (coneFactorGen_ne_one hq)).append
    Bool.false_ne_true (NeWord.singleton (coneFactorGen q r true) (coneFactorGen_ne_one hr))
  have hw : w.prod = coneProd q r := by simp [w, coneProd, coneElem]
  have hpow : ∀ k : ℕ, syllableLength (coneProd q r ^ k) ≤ 2 * k := fun k => by
    refine (syllableLength_pow_le _ k).trans ?_
    have := syllableLength_mul_le (coneElem q r false) (coneElem q r true)
    have := syllableLength_of_le (G := ConeFactor q r) (coneFactorGen q r false)
    have := syllableLength_of_le (G := ConeFactor q r) (coneFactorGen q r true)
    simp only [coneElem] at *
    rw [coneProd, coneElem, coneElem]
    nlinarith
  have hzpow : ∀ k : ℤ, syllableLength (coneProd q r ^ k) ≤ 2 * k.natAbs := fun k => by
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · simpa using hpow k
    · simpa [syllableLength_inv] using hpow k
  rcases Nat.eq_zero_or_pos n.natAbs with h0 | h0
  · omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
  obtain ⟨v, hv, hl⟩ := w.exists_pow Bool.false_ne_true k
  have key : ∀ m' : ℤ, m'.natAbs = m.natAbs →
      u * coneProd q r ^ m' * u⁻¹ = v.prod → n.natAbs ≤ m.natAbs := by
    intro m' hm' he
    have h1 := (v.length_le_of_conj Bool.false_ne_true he).trans (hzpow m')
    simp only [hl, w, NeWord.toList, List.length_append, List.length_singleton, hm'] at h1
    omega
  rcases Int.natAbs_eq n with hn | hn
  · exact key m rfl (by rw [h, hn, hk, zpow_natCast, hv, hw])
  · exact key (-m) (by simp) (by
      rw [zpow_neg, ← conj_inv, h, hn, hk, zpow_neg, inv_inv, zpow_natCast, hv, hw])

/-- Unless both cones are of order two, conjugate powers of the product have equal exponents. -/
theorem eq_of_conj_coneProd_zpow (hq : 2 ≤ q) (hr : 2 ≤ r) (hqr : ¬(q = 2 ∧ r = 2)) {m n : ℤ}
    {u : CoprodI (ConeFactor q r)} (h : u * coneProd q r ^ m * u⁻¹ = coneProd q r ^ n) :
    n = m := by
  classical
  have h₁ := natAbs_le_of_conj_coneProd hq hr h
  have h₂ := natAbs_le_of_conj_coneProd hq hr (u := u⁻¹) (m := n) (n := m) (by
    rw [← h]; group)
  rcases Int.natAbs_eq_natAbs_iff.1 (le_antisymm h₁ h₂) with e | e
  · exact e
  subst e
  suffices hm : m = 0 by rw [hm, neg_zero]
  rcases Nat.lt_or_ge 2 q with hq3 | hq2
  · exact eq_zero_of_conj_zpow_eq_inv Bool.false_ne_true (coneFactorGen_inv_ne_self hq3)
      (coneFactorGen_ne_one hr) h
  · have hr3 : 3 ≤ r := by omega
    -- read the product in the other order
    set e₀ := coneElem q r false
    set e₁ := coneElem q r true
    have hc : ∀ k : ℤ, (e₁ * e₀) ^ k = e₀⁻¹ * coneProd q r ^ k * e₀ := fun k => by
      conv_rhs => rw [← inv_inv e₀, inv_inv e₀⁻¹, ← conj_zpow]
      rw [coneProd]
      congr 1
      simp only [e₀, e₁]
      group
    refine eq_zero_of_conj_zpow_eq_inv (u := e₀⁻¹ * u * e₀) Bool.false_ne_true.symm
      (coneFactorGen_inv_ne_self hr3) (coneFactorGen_ne_one hq) ?_
    show e₀⁻¹ * u * e₀ * (e₁ * e₀) ^ m * (e₀⁻¹ * u * e₀)⁻¹ = (e₁ * e₀) ^ (-m)
    rw [hc, hc, ← h]
    group

end Manifold3
