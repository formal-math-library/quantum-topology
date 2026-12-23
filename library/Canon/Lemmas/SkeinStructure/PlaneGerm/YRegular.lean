/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.PlaneGerm.Weierstrass

/-!
# Series regular in `y`

The restriction to the axis `x = 0` respects products, so the orders in `y` add up, and a
Weierstrass polynomial is regular of order its degree.

## Main results

* `SkeinStructure.PlaneGerm.IsYRegular.mul`: orders add up.
* `SkeinStructure.PlaneGerm.IsYRegular.exists_of_mul`: factors of a regular series are regular.
-/

open MvPowerSeries Finset PlaneCurve

noncomputable section

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

namespace SkeinStructure.PlaneGerm

variable {n k : ℕ} {g : convergentSeries}

/-- The coefficients on the axis `x = 0` of a product are those of the product of the
restrictions. -/
theorem coeff_single_one_mul (a b : convergentSeries) (m : ℕ) :
    coeff (Finsupp.single (1 : Fin 2) m) (a * b).1 =
      ∑ p ∈ antidiagonal m,
        coeff (Finsupp.single 1 p.1) a.1 * coeff (Finsupp.single 1 p.2) b.1 := by
  classical
  rw [Subalgebra.coe_mul, coeff_mul, Finsupp.antidiagonal_single, sum_map]
  rfl

/-- A series regular in `y` is not zero. -/
theorem IsYRegular.ne_zero {q : convergentSeries} (hq : IsYRegular n q) : q ≠ 0 := fun h =>
  hq.2 (by rw [h]; simp)

/-- A series regular of positive order in `y` vanishes at the origin. -/
theorem IsYRegular.constantCoeff_eq_zero (hg : IsYRegular n g) (hn : 0 < n) :
    constantCoeff g.1 = 0 := by
  simpa using hg.1 0 hn

/-- Orders on the axis `x = 0` add up under products. -/
theorem IsYRegular.mul {a b : convergentSeries} {i j : ℕ} (ha : IsYRegular i a)
    (hb : IsYRegular j b) : IsYRegular (i + j) (a * b) := by
  classical
  have hc := coeff_single_one_mul a b
  refine ⟨fun m hm => (hc m).trans (Finset.sum_eq_zero fun p hp => ?_), ?_⟩
  · rw [Finset.mem_antidiagonal] at hp
    rcases lt_or_ge p.1 i with h | h
    · rw [ha.1 _ h, zero_mul]
    · rw [hb.1 _ (by omega), mul_zero]
  · rw [hc, Finset.sum_eq_single (i, j)]
    · exact mul_ne_zero ha.2 hb.2
    · intro p hp hne
      rw [Finset.mem_antidiagonal] at hp
      rcases lt_trichotomy p.1 i with h | h | h
      · rw [ha.1 _ h, zero_mul]
      · exact absurd (Prod.ext h (by omega)) hne
      · rw [hb.1 _ (by omega), mul_zero]
    · exact fun h => absurd (by simp) h

/-- The factors of a series regular in `y` are regular in `y`, with orders adding up. -/
theorem IsYRegular.exists_of_mul {a b : convergentSeries} (h : IsYRegular k (a * b)) :
    ∃ i j, i + j = k ∧ IsYRegular i a ∧ IsYRegular j b := by
  classical
  have hc := coeff_single_one_mul a b
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hc k ▸ h.2)
  rw [mul_ne_zero_iff] at hne
  rw [Finset.mem_antidiagonal] at hp
  have ha : ∃ i, coeff (Finsupp.single (1 : Fin 2) i) a.1 ≠ 0 := ⟨_, hne.1⟩
  have hb : ∃ j, coeff (Finsupp.single (1 : Fin 2) j) b.1 ≠ 0 := ⟨_, hne.2⟩
  have hle : Nat.find ha + Nat.find hb ≤ k :=
    hp ▸ Nat.add_le_add (Nat.find_min' ha hne.1) (Nat.find_min' hb hne.2)
  refine ⟨_, _, hle.eq_or_lt.resolve_right fun hlt => ?_,
    ⟨fun j hj => not_not.1 (Nat.find_min ha hj), Nat.find_spec ha⟩,
    ⟨fun j hj => not_not.1 (Nat.find_min hb hj), Nat.find_spec hb⟩⟩
  have e := (hc _).symm.trans (h.1 _ hlt)
  rw [Finset.sum_eq_single (Nat.find ha, Nat.find hb)] at e
  · exact mul_ne_zero (Nat.find_spec ha) (Nat.find_spec hb) e
  · intro q hq hne'
    rw [Finset.mem_antidiagonal] at hq
    rcases lt_or_ge q.1 (Nat.find ha) with hl | hl
    · rw [not_not.1 (Nat.find_min ha hl), zero_mul]
    · rw [not_not.1 (Nat.find_min hb (show q.2 < Nat.find hb by
        rcases hl.eq_or_lt with he | hlt'
        · exact absurd (Prod.ext he.symm (by omega)) hne'
        · omega)), mul_zero]
  · exact fun hmem => absurd (by simp) hmem

/-- The series of a Weierstrass polynomial is regular of order its degree. -/
theorem isYRegular_toSeries_of_coeff_eq_zero {W : Polynomial xSeries} (hW : W.Monic)
    (hdeg : W.natDegree = k) (hlow : ∀ j < k, coeff 0 (W.coeff j).1.1 = 0) :
    IsYRegular k (toSeries W) := by
  constructor
  · intro j hj
    rw [coeff_toSeries]
    simpa using hlow j hj
  · rw [coeff_toSeries]
    subst hdeg
    simp [hW.coeff_natDegree]

end SkeinStructure.PlaneGerm
