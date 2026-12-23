/-
Gaps of two classes that differ by no unit in a word of the orbit of a product of two powers.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.MeridianWord

/-!
# Gaps of two classes

Let a word of the orbit of `x ^ A * y ^ B` alternate in powers of `x` and powers of `y`, and let no
power of `y` be a unit modulo `R`, where `R` is at least three. Then the multiples of `R` among
these powers, with the empty gaps in longer powers of `x`, and the others cannot both occur twice:
all signs of `x` would agree and the gaps would lie within two of each other, so they would take
two values that differ by two.

## Main results

* `Manifold3.SeifertIsotopy.false_of_two_classes`
-/

open List

namespace Manifold3.SeifertIsotopy

open FreeGroup (of syllableProd syllableVal IsTight GapShape)

/-- The gaps of blocks are the last ones and the empty ones. -/
private theorem countP_blocks {α : Type*} (σ : α → Bool) (m : α → ℕ) (g : α → ℤ) (p : ℤ → Bool) :
    ∀ l : List α,
      ((l.flatMap fun a => replicate (m a) (σ a, 0) ++ [(σ a, g a)]).map Prod.snd).countP p =
        (l.map g).countP p + (bif p 0 then (l.map m).sum else 0)
  | [] => by simp
  | a :: l => by
    simp only [flatMap_cons, map_append, countP_append, map_replicate, countP_replicate, map_cons,
      map_nil, countP_cons, countP_nil, sum_cons, countP_blocks σ m g p l]
    cases p 0 <;> simp <;> omega

/-- **Two classes of gaps.** In the orbit of `x ^ A * y ^ B` the gaps that are multiples of `R`
and the others do not both occur twice, if no gap is a unit modulo `R`. -/
theorem false_of_two_classes {α : Type*} (φ : MulAut (FreeGroup (Fin 2))) (A B : ℤ) {R : ℤ}
    (hR : 3 ≤ R) (k g : α → ℤ) {w : List α} (hk : ∀ p ∈ w, k p ≠ 0)
    (hg : ∀ p ∈ w, g p ≠ 0 ∧ ¬R ∣ g p - 1 ∧ ¬R ∣ g p + 1)
    (h₀ : 2 ≤ ((w.map g).countP fun z => decide (R ∣ z)) + (w.map fun p => (k p).natAbs - 1).sum)
    (h₁ : 2 ≤ (w.map g).countP fun z => !decide (R ∣ z))
    (h : IsConj ((w.map fun p => of 0 ^ k p * of 1 ^ g p).prod) (φ (of 0 ^ A * of 1 ^ B))) :
    False := by
  set σ := fun p => decide (0 < k p)
  set s := w.flatMap fun p => replicate ((k p).natAbs - 1) (σ p, 0) ++ [(σ p, g p)] with hs
  have hprod : syllableProd s = (w.map fun p => of 0 ^ k p * of 1 ^ g p).prod := by
    rw [FreeGroup.syllableProd_flatMap]
    exact congrArg List.prod (map_congr_left fun p hp => syllableVal_replicate _ _ (hk p hp))
  have htight : IsTight s := by
    intro q hq h0
    rcases hl : s with - | ⟨b, l⟩
    · simp [hl, cyclicPairs] at hq
    · rw [hl, cyclicPairs, ← hl] at hq
      exact eq_of_succPairs_blocks σ _ g (fun p hp => (hg p hp).1) q hq h0
  have hshape : GapShape s := FreeGroup.gapShape_of_isConj φ A B htight (hprod ▸ h)
  have hunit : ∀ q ∈ s, ¬R ∣ q.2 - 1 ∧ ¬R ∣ q.2 + 1 := by
    intro q hq
    simp only [hs, mem_flatMap, mem_append, mem_replicate, mem_singleton] at hq
    obtain ⟨p, hp, ⟨-, rfl⟩ | rfl⟩ := hq
    · constructor <;> intro hd
      · have := Int.le_of_dvd one_pos ((dvd_neg).1 (by simpa using hd))
        omega
      · have := Int.le_of_dvd one_pos (by simpa using hd)
        omega
    · exact (hg p hp).2
  have hsign := FreeGroup.sign_eq_of_gapShape hshape fun q hq e => by
    rcases Int.natAbs_eq_iff.1 e with e | e
    · exact (hunit q hq).1 ⟨0, by rw [e]; simp⟩
    · exact (hunit q hq).2 ⟨0, by rw [e]; simp⟩
  have hc₀ : 2 ≤ (s.map Prod.snd).countP fun z => decide (R ∣ z) := by
    rw [hs, countP_blocks]
    simpa using h₀
  have hc₁ : 2 ≤ (s.map Prod.snd).countP fun z => !decide (R ∣ z) := by
    rw [hs, countP_blocks]
    simpa using h₁
  have hrange := (hshape.spread hsign).le_add_two (fun z => decide (R ∣ z)) hc₀ hc₁
  obtain ⟨_, hz₀, hd₀⟩ := countP_pos_iff.1 (Nat.lt_of_lt_of_le Nat.zero_lt_two hc₀)
  obtain ⟨_, hz₁, hd₁⟩ := countP_pos_iff.1 (Nat.lt_of_lt_of_le Nat.zero_lt_two hc₁)
  obtain ⟨q₀, hq₀, rfl⟩ := mem_map.1 hz₀
  obtain ⟨q₁, hq₁, rfl⟩ := mem_map.1 hz₁
  simp only [decide_eq_true_eq] at hd₀
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hd₁
  -- the gaps are two apart
  have hnear : ∀ q ∈ s, ∀ q' ∈ s, |q.2 - q'.2| ≤ 2 := fun q hq q' hq' => abs_le.2
    ⟨by linarith [hrange _ (mem_map_of_mem hq') _ (mem_map_of_mem hq)],
      by linarith [hrange _ (mem_map_of_mem hq) _ (mem_map_of_mem hq')]⟩
  have hzero : ∀ q ∈ s, R ∣ q.2 → q.2 = q₀.2 := fun q hq hd => by
    have := Int.eq_zero_of_abs_lt_dvd (dvd_sub hd hd₀)
      ((hnear q hq q₀ hq₀).trans_lt (by omega))
    omega
  have hfar : ∀ q ∈ s, ¬R ∣ q.2 → q.2 - q₀.2 = 2 ∨ q.2 - q₀.2 = -2 := fun q hq hd => by
    have h2 := abs_le.1 (hnear q hq q₀ hq₀)
    have hne : ∀ e : ℤ, e = 0 ∨ e = 1 ∨ e = -1 → q.2 - q₀.2 ≠ e := fun e he e' => by
      obtain ⟨c, hc⟩ := hd₀
      rcases he with rfl | rfl | rfl
      · exact hd ⟨c, by linarith⟩
      · exact (hunit q hq).1 ⟨c, by linarith⟩
      · exact (hunit q hq).2 ⟨c, by linarith⟩
    have := hne 0 (.inl rfl)
    have := hne 1 (.inr (.inl rfl))
    have := hne (-1) (.inr (.inr rfl))
    omega
  have hone : ∀ q ∈ s, ¬R ∣ q.2 → q.2 = q₁.2 := fun q hq hd => by
    have := abs_le.1 (hnear q hq q₁ hq₁)
    have := hfar q hq hd
    have := hfar q₁ hq₁ hd₁
    omega
  obtain ⟨ψ, hψ⟩ := FreeGroup.exists_mulAut_shift q₀.1 (decide (q₁.2 - q₀.2 = 2)) q₀.2
  refine FreeGroup.not_isConj_of_two_gaps (ψ * φ) A B (s.map fun q => !decide (R ∣ q.2)) ?_ ?_ ?_
  · rw [countP_map] at hc₁ ⊢
    exact hc₁
  · rw [countP_map] at hc₀ ⊢
    simpa [Function.comp_def] using hc₀
  · refine IsConj.trans ?_ (ψ.toMonoidHom.map_isConj (hprod ▸ h))
    refine (congrArg List.prod ?_).trans (map_list_prod ψ.toMonoidHom _).symm ▸ IsConj.refl _
    rw [map_map, map_map, map_map]
    refine map_congr_left fun q hq => ?_
    show syllableVal _ = ψ (syllableVal q)
    rw [show q = (q₀.1, q.2) from Prod.ext (hsign q hq q₀ hq₀) rfl, hψ]
    by_cases hd : R ∣ q.2
    · simp only [hd, decide_true, Bool.not_true, cond_false]
      congr 2
      rw [hzero q hq hd]
      cases decide (q₁.2 - q₀.2 = 2) <;> simp
    · simp only [hd, decide_false, Bool.not_false, cond_true]
      congr 2
      rw [hone q hq hd]
      rcases hfar q₁ hq₁ hd₁ with e | e <;> simp [e]
      omega

end Manifold3.SeifertIsotopy
