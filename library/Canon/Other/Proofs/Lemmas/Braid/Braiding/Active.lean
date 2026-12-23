import Canon.Other.Proofs.Lemmas.Braid.Braiding.Pieces
import Mathlib.Analysis.Calculus.DSlope

/-!
# The profiles near one or two parameters

Near one parameter, and at two neighbouring parameters, at most two profiles of a cutting are
non-zero, and two only at an end that their pieces share.
-/

noncomputable section

open scoped ContDiff
open Set Function

namespace Canon.Braiding

namespace Cutting

variable {L : Link} {ι : Type} {C : Cutting L ι} {e ℓ : ℝ}

theorem window_of_mem (C : Cutting L ι) {k : ι} {t : ℝ}
    (ht : t ∈ Icc (C.lo k) (C.hi k)) : t ∈ Icc (C.lo k - C.w) (C.hi k + C.w) :=
  ⟨by linarith [ht.1, C.w_pos], by linarith [ht.2, C.w_pos]⟩

theorem eq_of_hi_eq (C : Cutting L ι) {j k : ι} (hc : C.comp j = C.comp k)
    (hhi : C.hi j = C.hi k) : j = k := by
  by_contra hne
  have := C.w_pos; have := C.long j; have := C.long k
  obtain ⟨-, h | h⟩ := C.overlap j k hne hc (C.hi j) 0
    ⟨by linarith, by linarith⟩ ⟨by simp; linarith, by simp; linarith⟩ <;>
  · obtain ⟨h, -⟩ := h
    linarith

theorem turn_neg_of_join (C : Cutting L ι) {j k : ι} (hc : C.comp j = C.comp k)
    (hj : C.hi j = C.lo k) :
    L.turn (C.comp k) (C.lo k) < 0 ∧ L.turn (C.comp j) (C.hi j) < 0 := by
  have key : L.turn (C.comp k) (C.lo k) < 0 := by
    rcases C.lo_cases k with ⟨-, hpos⟩ | ⟨hneg, -⟩
    · have h1 := C.turn_neg j (C.lo k - C.w / 2)
        ⟨by linarith [C.long j, C.w_pos], by linarith [C.w_pos]⟩
      have h2 := hpos (C.lo k - C.w / 2) ⟨by linarith [C.w_pos], by linarith [C.w_pos]⟩
      rw [hc] at h1
      linarith
    · exact hneg
  exact ⟨key, by rwa [hc, hj]⟩

theorem lenLo_of_join (C : Cutting L ι) {j k : ι} (hc : C.comp j = C.comp k)
    (hj : C.hi j = C.lo k) : C.lenLo ℓ k = ℓ ∧ C.shiftLo k = 0 ∧ C.lenHi ℓ j = ℓ ∧
      C.shiftHi j = 0 := by
  obtain ⟨h₁, h₂⟩ := C.turn_neg_of_join hc hj
  simp [lenLo, shiftLo, lenHi, shiftHi, h₁.ne, h₂.ne]

variable (h : C.Admissible e ℓ)
include h

/-- The profiles of one component at two neighbouring parameters. -/
theorem Admissible.active_cases (i : Fin L.numComponents) {a b : ℝ}
    (hd : |a - b| ≤ C.w / 8) :
    (∀ k, C.comp k = i → C.profile e ℓ k a = 0 ∧ C.profile e ℓ k b = 0) ∨
    (∃ k, C.comp k = i ∧ (∃ m : ℤ, a - m ∈ Icc (C.lo k - C.w) (C.hi k + C.w) ∧
        b - m ∈ Icc (C.lo k - C.w) (C.hi k + C.w)) ∧
      ∀ l, C.comp l = i → l ≠ k → C.profile e ℓ l a = 0 ∧ C.profile e ℓ l b = 0) ∨
    (∃ j k, C.comp j = i ∧ C.comp k = i ∧ C.hi j = C.lo k ∧
      (∃ m : ℤ, |a - m - C.lo k| ≤ C.w ∧ |b - m - C.lo k| ≤ C.w) ∧
      (C.profile e ℓ j a ≠ 0 ∨ C.profile e ℓ j b ≠ 0) ∧
      (C.profile e ℓ k a ≠ 0 ∨ C.profile e ℓ k b ≠ 0) ∧
      ∀ l, C.comp l = i → l ≠ j → l ≠ k → C.profile e ℓ l a = 0 ∧ C.profile e ℓ l b = 0) := by
  let act (k : ι) : Prop := C.comp k = i ∧ (C.profile e ℓ k a ≠ 0 ∨ C.profile e ℓ k b ≠ 0)
  have hwin : ∀ k, act k → ∃ m : ℤ, a - m ∈ Icc (C.lo k - C.w) (C.hi k + C.w) ∧
      b - m ∈ Icc (C.lo k - C.w) (C.hi k + C.w) := by
    rintro k ⟨-, hk⟩
    have := abs_le.1 hd
    have := C.w_pos
    rcases hk with hk | hk <;> obtain ⟨m, hm⟩ := h.exists_of_profile_ne_zero hk <;>
      exact ⟨m, ⟨by linarith [hm.1], by linarith [hm.2]⟩, ⟨by linarith [hm.1], by linarith [hm.2]⟩⟩
  have hpair : ∀ j k, act j → act k → j ≠ k → ∀ m : ℤ,
      a - m ∈ Icc (C.lo j - C.w) (C.hi j + C.w) → b - m ∈ Icc (C.lo j - C.w) (C.hi j + C.w) →
      (C.hi j = C.lo k ∧ |a - m - C.lo k| ≤ C.w ∧ |b - m - C.lo k| ≤ C.w) ∨
      (C.hi k = C.lo j ∧ |a - m - C.lo j| ≤ C.w ∧ |b - m - C.lo j| ≤ C.w) := by
    intro j k hj hk hne m ha hb
    obtain ⟨m', ha', hb'⟩ := hwin k hk
    have ea : a - m + ((m - m' : ℤ) : ℝ) = a - m' := by push_cast; ring
    have eb : b - m + ((m - m' : ℤ) : ℝ) = b - m' := by push_cast; ring
    have hc := hj.1.trans hk.1.symm
    obtain ⟨-, h₁⟩ := C.overlap j k hne hc (a - m) (m - m') ha (ea ▸ ha')
    obtain ⟨-, h₂⟩ := C.overlap j k hne hc (b - m) (m - m') hb (eb ▸ hb')
    have := C.long j; have := C.long k; have := C.w_pos
    rcases h₁ with ⟨e₁, d₁⟩ | ⟨e₁, d₁⟩ <;> rcases h₂ with ⟨e₂, d₂⟩ | ⟨e₂, d₂⟩
    · exact Or.inl ⟨e₁, e₁ ▸ d₁, e₂ ▸ d₂⟩
    · linarith
    · linarith
    · exact Or.inr ⟨e₁, d₁, d₂⟩
  rcases Classical.em (∃ k, act k) with ⟨k, hk⟩ | hnone
  swap
  · refine Or.inl fun k hk => ?_
    by_contra hne
    rw [not_and_or] at hne
    exact hnone ⟨k, hk, hne⟩
  right
  rcases Classical.em (∃ j, act j ∧ j ≠ k) with ⟨j, hj, hne⟩ | hone
  swap
  · refine Or.inl ⟨k, hk.1, hwin k hk, fun l hl hlk => ?_⟩
    by_contra hne
    rw [not_and_or] at hne
    exact hone ⟨l, ⟨hl, hne⟩, hlk⟩
  right
  obtain ⟨m, ha, hb⟩ := hwin j hj
  obtain ⟨j', k', hj', hk', hjk, hca, hcb⟩ : ∃ j' k', act j' ∧ act k' ∧ C.hi j' = C.lo k' ∧
      |a - m - C.lo k'| ≤ C.w ∧ |b - m - C.lo k'| ≤ C.w := by
    rcases hpair j k hj hk hne m ha hb with ⟨e₁, d₁, d₂⟩ | ⟨e₁, d₁, d₂⟩
    exacts [⟨j, k, hj, hk, e₁, d₁, d₂⟩, ⟨k, j, hk, hj, e₁, d₁, d₂⟩]
  refine ⟨j', k', hj'.1, hk'.1, hjk, ⟨m, hca, hcb⟩, hj'.2, hk'.2, fun l hl hlj hlk => ?_⟩
  by_contra hne'
  rw [not_and_or] at hne'
  have hla : act l := ⟨hl, hne'⟩
  have := C.long k'; have := C.w_pos
  have hca' := abs_le.1 hca; have hcb' := abs_le.1 hcb
  rcases hpair k' l hk' hla (Ne.symm hlk) m ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ with ⟨e₁, d₁, -⟩ | ⟨e₁, -, -⟩
  · have := C.long l
    rw [← e₁] at d₁
    have := abs_le.1 d₁
    linarith
  · exact hlj (C.eq_of_hi_eq (hl.trans hj'.1.symm) (e₁.trans hjk.symm))

theorem Admissible.profile_eq_of_join {j k : ι} (hc : C.comp j = C.comp k)
    (hj : C.hi j = C.lo k) {t : ℝ} {m : ℤ} (ht : |t - m - C.lo k| ≤ C.w) :
    C.profile e ℓ j t = step e ((C.lo k - (t - m)) / ℓ) ∧
      C.profile e ℓ k t = step e ((t - m - C.lo k) / ℓ) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := C.lenLo_of_join (ℓ := ℓ) hc hj
  obtain ⟨ht₁, ht₂⟩ := abs_le.1 ht
  have := C.w_pos; have := C.long j; have := C.long k
  constructor
  · rw [C.profile_eq ⟨by linarith, by linarith⟩, h.bump_eq_fall (by linarith)]
    simp [fall, h₃, h₄, hj]
  · rw [C.profile_eq ⟨by linarith, by linarith⟩, h.bump_eq_rise (by linarith)]
    simp [rise, h₁, h₂]

theorem Admissible.fall_le_of_rise_ne_zero {j k : ι} (hc : C.comp j = C.comp k)
    (hj : C.hi j = C.lo k) {t : ℝ} {m : ℤ} (ht : |t - m - C.lo k| ≤ C.w)
    (hne : C.profile e ℓ k t ≠ 0) : C.profile e ℓ j t ≤ e := by
  obtain ⟨h₁, h₂⟩ := h.profile_eq_of_join hc hj ht
  rw [h₂] at hne
  rw [h₁]
  refine step_le_of_le h.e_pos (by linarith [h.e_le]) ?_
  by_contra hlt
  refine hne (step_eq_zero h.e_pos ?_)
  rw [show (C.lo k - (t - m)) / ℓ = -((t - m - C.lo k) / ℓ) by ring] at hlt
  linarith

theorem Admissible.rise_le_of_fall_ne_zero {j k : ι} (hc : C.comp j = C.comp k)
    (hj : C.hi j = C.lo k) {t : ℝ} {m : ℤ} (ht : |t - m - C.lo k| ≤ C.w)
    (hne : C.profile e ℓ j t ≠ 0) : C.profile e ℓ k t ≤ e := by
  obtain ⟨h₁, h₂⟩ := h.profile_eq_of_join hc hj ht
  rw [h₁] at hne
  rw [h₂]
  refine step_le_of_le h.e_pos (by linarith [h.e_le]) ?_
  by_contra hlt
  refine hne (step_eq_zero h.e_pos ?_)
  rw [show (C.lo k - (t - m)) / ℓ = -((t - m - C.lo k) / ℓ) by ring]
  linarith

end Cutting

end Canon.Braiding
