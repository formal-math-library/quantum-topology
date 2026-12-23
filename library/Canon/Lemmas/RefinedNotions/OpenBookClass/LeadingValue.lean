/-
The image of the leading cycle under a chain map that keeps the degrees.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.LeadingCycle
import Mathlib.Algebra.Module.Submodule.Range

/-!
# The image of the leading cycle

Let a chain map `Φ` keep the degrees and send the first generator `p` to a multiple of one generator
`c`, a cycle.  If every cycle in a degree lower than that of `p` by a multiple of `s` is a boundary,
then `Φ` sends the leading cycle to that multiple of `c`, up to boundaries.  Let now the generators
be of two kinds, of which `Φ` kills the second, with short arrows alone within the first kind and
from the second.  If `p` is up to generators of the second kind the boundary of a chain of the first
one, and its image is a boundary, then that of the leading cycle is a boundary, too.

## Main results

* `RefinedNotions.IsLed.exists_apply_eq`: the image, if the lower degrees are exact.
* `RefinedNotions.IsStepped.exists_apply_eq_of_boundary`: the image, if that of `p` is a boundary.
-/

open Finsupp

namespace RefinedNotions

variable {R X Y : Type*} [CommRing R] [Finite X] [Finite Y]

/-- **Cycles with exact parts.**  A cycle of a differential of degree minus one is a boundary, if
its parts in all degrees are. -/
theorem exists_eq_of_parts {D : (Y →₀ R) →ₗ[R] (Y →₀ R)} {deg : Y → ℤ}
    (hD : ∀ y y', D (single y 1) y' ≠ 0 → deg y' = deg y - 1) {w : Y →₀ R} (hw : D w = 0)
    (h : ∀ (v : Y →₀ R) (e : ℤ), D v = 0 → (∀ y, v y ≠ 0 → deg y = e ∧ w y ≠ 0) → ∃ b, D b = v) :
    ∃ b, D b = w := by
  classical
  have hpart : ∀ e, w.filter (fun y => deg y = e) ∈ LinearMap.range D := fun e => by
    refine h _ e (Finsupp.ext fun y => ?_) fun y hy => ?_
    · by_cases hd : deg y = e - 1
      · rw [← hw]
        refine apply_congr fun z => ?_
        by_cases hz : deg z = e
        · rw [filter_apply_pos (fun y => deg y = e) _ hz]
        · have h0 : D (single z 1) y = 0 := by_contra fun h0 => hz (by have := hD z y h0; omega)
          rw [filter_apply_neg (fun y => deg y = e) _ hz, h0, zero_mul, mul_zero]
      · refine apply_eq_zero fun z hz => by_contra fun h0 => hd ?_
        rw [hD z y h0, by_contra fun h1 => hz (filter_apply_neg (fun y => deg y = e) _ h1)]
    · have h1 : deg y = e := by_contra fun h1 => hy (filter_apply_neg (fun y => deg y = e) _ h1)
      exact ⟨h1, by rwa [filter_apply_pos (fun y => deg y = e) _ h1] at hy⟩
  have hsum : w = ∑ e ∈ w.support.image deg, w.filter fun y => deg y = e := Finsupp.ext fun y => by
    rw [Finsupp.finsetSum_apply]
    by_cases hy : w y = 0
    · rw [hy, Finset.sum_eq_zero fun e _ => ?_]
      rw [filter_apply, hy, ite_self]
    · rw [Finset.sum_eq_single (deg y)
        (fun e _ he => filter_apply_neg (fun y => deg y = e) _ he.symm)
        fun h0 => absurd (Finset.mem_image_of_mem deg (mem_support_iff.2 hy)) h0,
        filter_apply_pos (fun z => deg z = deg y) _ rfl]
  rw [hsum]
  exact sum_mem fun e _ => hpart e

variable {A B : (X →₀ R) →ₗ[R] (X →₀ R)} {deg : X → ℤ} {s : ℤ} {p q : X} {x : X →₀ R}
  {Φ : (X →₀ R) →ₗ[R] (Y →₀ R)} {D : (Y →₀ R) →ₗ[R] (Y →₀ R)} {deg' : Y → ℤ} {c : Y} {η : R}

/-- **The image of the leading cycle**, if the lower degrees are exact. -/
theorem IsLed.exists_apply_eq (hxp : IsLed deg s p x) (hx : A x = 0)
    (hΦ : ∀ v, Φ (A v) = D (Φ v)) (hdeg : ∀ y z, Φ (single y 1) z ≠ 0 → deg' z = deg y)
    (hp : Φ (single p 1) = single c η) (hc : D (single c 1) = 0)
    (hD : ∀ y y', D (single y 1) y' ≠ 0 → deg' y' = deg' y - 1)
    (h : ∀ (v : Y →₀ R) (e : ℤ), e < deg p → e ≡ deg p [ZMOD s] → D v = 0 →
      (∀ y, v y ≠ 0 → deg' y = e ∧ ∃ x, Φ (single x 1) y ≠ 0) → ∃ b, D b = v) :
    ∃ b, Φ x = single c η + D b := by
  have hcη : D (single c η) = 0 := by rw [← smul_single_one, map_smul, hc, smul_zero]
  have hlow : ∀ y, Φ (x - single p 1) y ≠ 0 → deg' y ≡ deg p [ZMOD s] ∧ deg' y < deg p :=
    fun y hy => by
      by_contra h0
      refine hy (apply_eq_zero fun z hz => by_contra fun h1 => h0 ?_)
      rw [hdeg z y h1]
      rcases eq_or_ne z p with rfl | hzp
      · rw [Finsupp.sub_apply, hxp.1, single_eq_same, sub_self] at hz
        exact absurd rfl hz
      · rw [Finsupp.sub_apply, single_eq_of_ne hzp, sub_zero] at hz
        exact hxp.2 z hzp hz
  obtain ⟨b, hb⟩ := exists_eq_of_parts (w := Φ (x - single p 1)) hD
    (by rw [map_sub, hp, map_sub, hcη, sub_zero, ← hΦ, hx, map_zero]) fun v e hv hve => by
      by_cases hv0 : ∃ y, v y ≠ 0
      · obtain ⟨y, hy⟩ := hv0
        obtain ⟨h1, h2⟩ := hve y hy
        refine h v e (h1 ▸ (hlow y h2).2) (h1 ▸ (hlow y h2).1) hv fun y hy => ⟨(hve y hy).1, ?_⟩
        by_contra! h0
        exact (hve y hy).2 (apply_eq_zero fun z _ => h0 z)
      · push Not at hv0
        exact ⟨0, by rw [map_zero]; exact (Finsupp.ext hv0).symm⟩
  exact ⟨b, by rw [hb, map_sub, hp, add_sub_cancel]⟩

omit [Finite Y] in
/-- **The image of the leading cycle**, if that of `p` is a boundary. -/
theorem IsStepped.exists_apply_eq_of_boundary (h : IsStepped A B deg s p q) (hs : 2 ≤ s)
    (hB : ∀ v, B (B v) = 0) (hx : A x = 0) (hxp : IsLed deg s p x)
    (hΦ : ∀ v, Φ (A v) = D (Φ v)) {T : Set X} (hT : ∀ y ∈ T, Φ (single y 1) = 0) (hq : q ∈ T)
    (hA : ∀ y ∈ T, ∀ z, A (single y 1) z ≠ 0 → deg z = deg y - 1)
    (hA' : ∀ y ∉ T, ∀ z ∉ T, A (single y 1) z ≠ 0 → deg z = deg y - 1)
    {t : X →₀ R} (ht : ∀ y ∈ T, t y = 0) (htA : ∀ y ∉ T, A t y = single p 1 y)
    (hp : ∃ b, Φ (single p 1) = D b) : ∃ b, Φ x = D b := by
  classical
  obtain ⟨ε, hε⟩ := h.map_first
  have hdq := h.degree_last
  -- the part in the degree before that of `p`
  let t₁ := t.filter fun y => deg y = deg p + 1
  have ht₁ : ∀ y, t₁ y ≠ 0 → deg y = deg p + 1 ∧ y ∉ T := fun y hy => by
    have h1 : deg y = deg p + 1 := by_contra fun h1 =>
      hy (filter_apply_neg (fun y => deg y = deg p + 1) _ h1)
    refine ⟨h1, fun hyT => hy ?_⟩
    rw [filter_apply_pos (fun y => deg y = deg p + 1) _ h1, ht y hyT]
  have h1 : ∀ z ∉ T, A t₁ z = single p 1 z := fun z hz => by
    by_cases hd : deg z = deg p
    · rw [← htA z hz]
      refine apply_congr fun y => ?_
      by_cases hy : deg y = deg p + 1
      · rw [filter_apply_pos (fun y => deg y = deg p + 1) _ hy]
      · rw [filter_apply_neg (fun y => deg y = deg p + 1) _ hy, zero_mul]
        by_cases hyT : y ∈ T
        · rw [ht y hyT, zero_mul]
        · have h0 : A (single y 1) z = 0 := by_contra fun h0 => hy (by
            have := hA' y hyT z hz h0
            omega)
          rw [h0, mul_zero]
    · rw [single_eq_of_ne fun e => hd (by rw [e])]
      refine apply_eq_zero fun y hy => by_contra fun h0 => hd ?_
      rw [hA' y (ht₁ y hy).2 z hz h0, (ht₁ y hy).1, add_sub_cancel_right]
  have h2 : ∀ z, A t₁ z ≠ 0 → deg z = deg p ∨ deg z = deg p - s := fun z hz => by
    by_contra h0
    refine hz (apply_eq_zero fun y hy => by_contra fun h1 => h0 ?_)
    have h2 := h.degree y z h1
    rw [(ht₁ y hy).1] at h2
    omega
  -- the rest in the degree of `p` is a cycle
  let r := (A t₁ - single p 1).filter fun y => deg y = deg p
  have hr : ∀ y, deg y = deg p → r y = A t₁ y - single p 1 y := fun y hy =>
    filter_apply_pos (fun y => deg y = deg p) _ hy
  have hr0 : ∀ y, deg y ≠ deg p → r y = 0 := fun y hy =>
    filter_apply_neg (fun y => deg y = deg p) _ hy
  have hrd : ∀ y, r y ≠ 0 → deg y = deg p ∧ y ∈ T := fun y hy => by
    have h3 : deg y = deg p := by_contra fun h3 => hy (hr0 y h3)
    refine ⟨h3, by_contra fun hyT => hy ?_⟩
    rw [hr y h3, h1 y hyT, sub_self]
  have hBt : B t₁ = single p 1 + r + single q (B t₁ q) := Finsupp.ext fun z => by
    rw [Finsupp.add_apply, Finsupp.add_apply]
    rcases eq_or_ne z q with rfl | hz
    · rw [single_eq_same, single_eq_of_ne h.ne.symm, hr0 z (by omega), zero_add, zero_add]
    · rw [single_eq_of_ne hz, add_zero]
      have hyq : ∀ y, t₁ y ≠ 0 → y ≠ q := fun y hy e => (ht₁ y hy).2 (e ▸ hq)
      by_cases hd : deg z = deg p
      · rw [hr z hd, add_sub_cancel]
        refine apply_congr fun y => ?_
        by_cases hy : t₁ y = 0
        · rw [hy, zero_mul, zero_mul]
        · rw [h.eq_of_degree y (hyq y hy) z hz (by have := (ht₁ y hy).1; omega)]
      · rw [hr0 z hd, single_eq_of_ne fun e => hd (by rw [e]), add_zero]
        exact apply_eq_zero fun y hy => h.eq_zero y (hyq y hy) z hz fun h3 => hd (by
          have := (ht₁ y hy).1
          omega)
  have hAr : A r = 0 := Finsupp.ext fun z => by
    by_cases hd : deg z = deg p - 1
    · have hz : z ≠ q := fun e => by
        rw [e] at hd
        omega
      have h3 := congrArg B hBt
      rw [hB, map_add, map_add, hε, ← smul_single_one q (B t₁ q), map_smul, h.map_last, smul_zero,
        add_zero] at h3
      have h4 := DFunLike.congr_fun h3 z
      rw [Finsupp.add_apply, single_eq_of_ne hz, zero_add] at h4
      rw [h4]
      refine apply_congr fun y => ?_
      by_cases hy : r y = 0
      · rw [hy, zero_mul, zero_mul]
      · have h5 := (hrd y hy).1
        rw [h.eq_of_degree y (fun e => by rw [e] at h5; omega) z hz (by omega)]
    · refine apply_eq_zero fun y hy => by_contra fun h0 => hd ?_
      rw [hA y (hrd y hy).2 z h0, (hrd y hy).1]
  -- another leading cycle
  have hx₁ : A (A t₁ - r) = 0 := by rw [map_sub, h.sq, hAr, sub_zero]
  have hl : IsLed deg s p (A t₁ - r) := by
    refine ⟨?_, fun y hy hne => ?_⟩
    · rw [Finsupp.sub_apply, hr p rfl, sub_sub_cancel, single_eq_same]
    · rw [Finsupp.sub_apply] at hne
      by_cases hd : deg y = deg p
      · rw [hr y hd, sub_sub_cancel, single_eq_of_ne hy] at hne
        exact absurd rfl hne
      · rw [hr0 y hd, sub_zero] at hne
        have h3 := (h2 y hne).resolve_left hd
        exact ⟨h3 ▸ Int.modEq_iff_dvd.2 ⟨1, by ring⟩, by omega⟩
  have hΦ₁ : Φ (A t₁ - r) = Φ (single p 1) := by
    rw [← sub_eq_zero, ← map_sub]
    refine Finsupp.ext fun z => apply_eq_zero fun y hy => ?_
    rw [hT y, Finsupp.zero_apply]
    by_contra hyT
    refine hy ?_
    rw [Finsupp.sub_apply, Finsupp.sub_apply, h1 y hyT, by_contra fun h3 => hyT (hrd y h3).2,
      sub_zero, sub_self]
  obtain ⟨u, b, -, hb⟩ := h.exists_eq_smul_add (by omega) hx₁ hl (e := deg p) (fun h3 => by
    have h4 := Int.le_of_dvd (by omega) h3.dvd
    omega) hx fun y hy => by
      rcases eq_or_ne y p with rfl | hyp
      · rfl
      · exact (hxp.2 y hyp hy).1
  obtain ⟨b', hb'⟩ := hp
  exact ⟨u • b' + Φ b, by rw [hb, map_add, map_smul, hΦ₁, hb', hΦ, map_add, map_smul]⟩

end RefinedNotions
