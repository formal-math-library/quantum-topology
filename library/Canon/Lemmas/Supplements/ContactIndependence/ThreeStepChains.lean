/-
The highest free class of a complex in three steps.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.HighestDegree

/-!
# A complex with three generators

Let a complex over the pairs `[x, i]`, `i ≤ 0`, have three generators `a`, `b`, `c` and the
differential `[c, i] ↦ s [b, i]`, `[a, i] ↦ t [b, i - 1]`, `[b, i] ↦ 0` with signs `s` and `t`.  Its
homology is free on the classes of `[a, i] - s t [c, i - 1]`, and the highest of them has `i = 0`.

## Main results

* `Supplements.ThreeStepChains.mem_range_iff`: the boundaries.
* `Supplements.ThreeStepChains.isTopCycle_iff`: the cycles of the highest class.
-/

open Set
open FarFloer.TopGeneratorModel (levelZero)

namespace Supplements.ThreeStepChains

/-- The level below. -/
def below (i : ↥(Iic (0 : ℤ))) : ↥(Iic (0 : ℤ)) :=
  ⟨i - 1, mem_Iic.2 (by have : (i : ℤ) ≤ 0 := i.2; omega)⟩

/-- The value of the level below. -/
theorem coe_below (i : ↥(Iic (0 : ℤ))) : (below i : ℤ) = i - 1 := rfl

/-- Different levels are above different levels. -/
theorem below_injective : Function.Injective below := fun _ _ h =>
  Subtype.ext (sub_left_injective (congrArg Subtype.val h))

/-- Every level is the highest or below another. -/
theorem eq_or_exists_below (i : ↥(Iic (0 : ℤ))) : i = levelZero ∨ ∃ j, i = below j := by
  have hi : (i : ℤ) ≤ 0 := i.2
  by_cases h : (i : ℤ) = 0
  · exact .inl (Subtype.ext h)
  · exact .inr ⟨⟨i + 1, mem_Iic.2 (by omega)⟩, Subtype.ext (add_sub_cancel_right (i : ℤ) 1).symm⟩

/-- The pairs `[x, i]` of the three generators `a`, `b`, `c` have the differential
`[c, i] ↦ s [b, i]`, `[a, i] ↦ t [b, i - 1]`, `[b, i] ↦ 0`. -/
structure IsThreeStep {G : Type*}
    (δ : (G × ↥(Iic (0 : ℤ)) →₀ ℤ) →ₗ[ℤ] (G × ↥(Iic (0 : ℤ)) →₀ ℤ)) (a b c : G) (s t : ℤˣ) :
    Prop where
  eq_or : ∀ x, x = a ∨ x = b ∨ x = c
  ne_ab : a ≠ b
  ne_ac : a ≠ c
  ne_bc : b ≠ c
  first : ∀ i r, δ (Finsupp.single (a, i) r) = Finsupp.single (b, below i) (r * t)
  middle : ∀ i r, δ (Finsupp.single (b, i) r) = 0
  last : ∀ i r, δ (Finsupp.single (c, i) r) = Finsupp.single (b, i) (r * s)

/-- The combination `[a, 0] - s t [c, -1]` of two pairs. -/
noncomputable def topCycle {G : Type*} (a c : G) (s t : ℤˣ) : G × ↥(Iic (0 : ℤ)) →₀ ℤ :=
  Finsupp.single (a, levelZero) 1 - Finsupp.single (c, below levelZero) (s * t : ℤ)

variable {G : Type*} {δ : (G × ↥(Iic (0 : ℤ)) →₀ ℤ) →ₗ[ℤ] (G × ↥(Iic (0 : ℤ)) →₀ ℤ)} {a b c : G}
  {s t : ℤˣ} (h : IsThreeStep δ a b c s t)

include h

/-- The coefficients of a boundary. -/
theorem apply_eq (v : G × ↥(Iic (0 : ℤ)) →₀ ℤ) (i : ↥(Iic (0 : ℤ))) :
    δ v (a, i) = 0 ∧ δ v (c, i) = 0 ∧ δ v (b, levelZero) = s * v (c, levelZero) ∧
      δ v (b, below i) = s * v (c, below i) + t * v (a, i) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    obtain ⟨f1, f2, f3, f4⟩ := hf
    obtain ⟨g1, g2, g3, g4⟩ := hg
    simp only [map_add, Finsupp.add_apply, f1, f2, f3, f4, g1, g2, g3, g4]
    exact ⟨rfl, rfl, by ring, by ring⟩
  | single p r =>
    obtain ⟨w, j⟩ := p
    have hlev : below j ≠ levelZero := fun hj => by
      have h1 : (j : ℤ) - 1 = 0 := congrArg Subtype.val hj
      have h2 : (j : ℤ) ≤ 0 := j.2
      omega
    have h1 := h.ne_ab
    have h2 := h.ne_ac
    have h3 := h.ne_bc
    rcases h.eq_or w with rfl | rfl | rfl
    · simp [h.first, Finsupp.single_apply, h1, h2.symm, h3.symm, hlev, below_injective.eq_iff,
        mul_comm]
    · simp [h.middle, h1, h3.symm]
    · simp [h.last, Finsupp.single_apply, h1, h2, h3.symm, mul_comm]

/-- The boundaries are the combinations of the pairs `[b, i]`. -/
theorem mem_range_iff (v : G × ↥(Iic (0 : ℤ)) →₀ ℤ) :
    v ∈ LinearMap.range δ ↔ ∀ i, v (a, i) = 0 ∧ v (c, i) = 0 := by
  refine ⟨?_, fun hv => ⟨v.sum fun p r => Finsupp.single (c, p.2) (r * s), ?_⟩⟩
  · rintro ⟨w, rfl⟩ i
    exact ⟨(apply_eq h w i).1, (apply_eq h w i).2.1⟩
  · rw [map_finsuppSum]
    refine (Finsupp.sum_congr fun p hp => ?_).trans v.sum_single
    rw [h.last, mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, mul_one]
    obtain ⟨w, j⟩ := p
    rcases h.eq_or w with rfl | rfl | rfl
    · exact absurd (hv j).1 (Finsupp.mem_support_iff.1 hp)
    · rfl
    · exact absurd (hv j).2 (Finsupp.mem_support_iff.1 hp)

/-- A cycle has no part at `[c, 0]`, and its part at `[a, i]` determines that at `[c, i - 1]`. -/
theorem apply_of_isCycle {v : G × ↥(Iic (0 : ℤ)) →₀ ℤ} (hv : δ v = 0) (i : ↥(Iic (0 : ℤ))) :
    v (c, levelZero) = 0 ∧ v (c, below i) = -(s * t * v (a, i)) := by
  obtain ⟨-, -, h1, h2⟩ := apply_eq h v i
  rw [hv, Finsupp.zero_apply] at h1 h2
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
    simp at h1 h2 ⊢ <;> constructor <;> linarith

/-- The combination `[a, 0] - s t [c, -1]` is a cycle. -/
theorem isCycle_topCycle : δ (topCycle a c s t) = 0 := by
  rw [topCycle, map_sub, h.first, h.last, mul_comm (s : ℤ), mul_assoc, ← Units.val_mul,
    Int.units_mul_self]
  simp

variable {M : G → ℤ} (ha : M a = M b - 1) (hc : M c = M b + 1)

include ha hc

/-- The cycles of the degree of `[a, 0]` are the multiples of `[a, 0] - s t [c, -1]`. -/
theorem eq_smul_topCycle {v : G × ↥(Iic (0 : ℤ)) →₀ ℤ} (hv : δ v = 0)
    (hM : ∀ p ∈ v.support, M p.1 + 2 * (p.2 : ℤ) = M b - 1) :
    v = v (a, levelZero) • topCycle a c s t := by
  classical
  have hz : ∀ p : G × ↥(Iic (0 : ℤ)), M p.1 + 2 * (p.2 : ℤ) ≠ M b - 1 → v p = 0 := fun p hp =>
    by_contra fun h => hp (hM p (Finsupp.mem_support_iff.2 h))
  ext ⟨w, j⟩
  rcases h.eq_or w with rfl | rfl | rfl
  · by_cases hj : j = levelZero
    · simp [hj, topCycle, h.ne_ac.symm]
    · rw [hz]
      · simp [topCycle, h.ne_ac.symm, Ne.symm hj]
      · have : (j : ℤ) ≠ 0 := fun e => hj (Subtype.ext e)
        simp only
        omega
  · rw [hz]
    · simp [topCycle, h.ne_ab, h.ne_bc.symm]
    · simp only
      omega
  · by_cases hj : j = below levelZero
    · rw [hj, (apply_of_isCycle h hv levelZero).2]
      simp [topCycle, h.ne_ac, mul_comm]
    · rw [hz]
      · simp [topCycle, h.ne_ac, Ne.symm hj]
      · have : (j : ℤ) ≠ -1 := fun e => hj (Subtype.ext (by rw [coe_below, e]; rfl))
        simp only
        omega

/-- **The cycles of the highest class**: a cycle of one degree has no non-zero multiple that is a
boundary, generates the classes of its degree and has only boundaries as cycles above it exactly
when it is `[a, 0] - s t [c, -1]` or its negative. -/
theorem isTopCycle_iff {e : ℤ} (v : G × ↥(Iic (0 : ℤ)) →₀ ℤ) :
    ((∀ p ∈ v.support, M p.1 + 2 * (p.2 : ℤ) = e) ∧ δ v = 0 ∧
      (∀ k : ℤ, k • v ∈ LinearMap.range δ → k = 0) ∧
      (∀ w, (∀ p ∈ w.support, M p.1 + 2 * (p.2 : ℤ) = e) → δ w = 0 →
        ∃ k : ℤ, w - k • v ∈ LinearMap.range δ) ∧
      ∀ (e' : ℤ) (w), e < e' → (∀ p ∈ w.support, M p.1 + 2 * (p.2 : ℤ) = e') → δ w = 0 →
        w ∈ LinearMap.range δ) ↔
      e = M b - 1 ∧ (v = topCycle a c s t ∨ v = -topCycle a c s t) := by
  classical
  have htop : topCycle a c s t (a, levelZero) = 1 := by simp [topCycle, h.ne_ac.symm]
  have hdeg : ∀ p ∈ (topCycle a c s t).support, M p.1 + 2 * (p.2 : ℤ) = M b - 1 := by
    intro p hp
    rcases Finset.mem_union.1 (Finsupp.support_sub hp) with hp | hp <;>
      obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hp)
    · exact (add_zero _).trans ha
    · show M c + 2 * ((below levelZero : ↥(Iic (0 : ℤ))) : ℤ) = _
      rw [hc, coe_below]
      ring
  constructor
  · rintro ⟨hv, hcyc, hfree, hgen, hmax⟩
    obtain ⟨i, hi⟩ : ∃ i, v (a, i) ≠ 0 := by
      by_contra! h0
      refine one_ne_zero (hfree 1 ((one_smul ℤ v).symm ▸ (mem_range_iff h v).2 fun i => ⟨h0 i, ?_⟩))
      rcases eq_or_exists_below i with rfl | ⟨j, rfl⟩
      · exact (apply_of_isCycle h hcyc levelZero).1
      · rw [(apply_of_isCycle h hcyc j).2, h0, mul_zero, neg_zero]
    have he := hv _ (Finsupp.mem_support_iff.2 hi)
    have hi0 : (i : ℤ) ≤ 0 := i.2
    simp only at he
    obtain rfl : e = M b - 1 := by
      by_contra hne
      have h0 := (mem_range_iff h _).1 (hmax _ _ (by omega) hdeg (isCycle_topCycle h)) levelZero
      exact one_ne_zero (htop.symm.trans h0.1)
    have hv' := eq_smul_topCycle h ha hc hcyc hv
    obtain ⟨k, hk⟩ := hgen _ hdeg (isCycle_topCycle h)
    have h1 := ((mem_range_iff h _).1 hk levelZero).1
    rw [Finsupp.sub_apply, Finsupp.smul_apply, htop, smul_eq_mul, sub_eq_zero, mul_comm] at h1
    refine ⟨rfl, ?_⟩
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h1.symm with h1 | h1 <;> rw [h1] at hv'
    exacts [.inl (hv'.trans (one_smul _ _)), .inr (hv'.trans (neg_one_smul _ _))]
  · rintro ⟨rfl, hv⟩
    obtain ⟨r, hr, rfl⟩ : ∃ r : ℤ, r * r = 1 ∧ v = r • topCycle a c s t := by
      rcases hv with rfl | rfl
      exacts [⟨1, one_mul 1, (one_smul _ _).symm⟩, ⟨-1, by norm_num, (neg_one_smul _ _).symm⟩]
    refine ⟨fun p hp => hdeg p (Finsupp.support_smul hp), by rw [map_smul, isCycle_topCycle h,
      smul_zero], fun k hk => ?_, fun w hw hcyc => ⟨w (a, levelZero) * r, ?_⟩,
      fun e' w he hw hcyc => (mem_range_iff h w).2 fun i => ⟨?_, ?_⟩⟩
    · have h1 := ((mem_range_iff h _).1 hk levelZero).1
      rw [Finsupp.smul_apply, Finsupp.smul_apply, htop] at h1
      simp only [smul_eq_mul, mul_one] at h1
      linear_combination r * h1 - k * hr
    · rw [smul_smul, mul_assoc, hr, mul_one, ← eq_smul_topCycle h ha hc hcyc hw, sub_self]
      exact zero_mem _
    · by_contra h0
      have := hw _ (Finsupp.mem_support_iff.2 h0)
      have hi : (i : ℤ) ≤ 0 := i.2
      simp only at this
      omega
    · by_contra h0
      have := hw _ (Finsupp.mem_support_iff.2 h0)
      have hi : (i : ℤ) ≤ 0 := i.2
      simp only at this
      obtain rfl : i = levelZero := Subtype.ext (show (i : ℤ) = 0 by omega)
      exact h0 (apply_of_isCycle h hcyc levelZero).1

end Supplements.ThreeStepChains
