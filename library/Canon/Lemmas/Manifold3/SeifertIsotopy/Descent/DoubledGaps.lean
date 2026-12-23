/-
The gaps of a word of an orbit with a doubled letter.
-/
import Canon.Lemmas.GroupTheory.FreeGroup.RisingRun
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.MeridianWord

/-!
# A doubled letter

Let a word in `x` and `y` be a product of `x ^ k * y ^ g` with no exponent zero and with both
signs of `k`, in the orbit of the commutator of `x ^ n` and `y` or of `x ^ A * y ^ B`. If some
`|k|` is two or more, its syllables have an empty gap between equal signs. As the signed gaps
between equal signs take two adjacent values and those between opposite ones are `± 1`, all the
`g` are `± 1`.

## Main results

* `Manifold3.SeifertIsotopy.natAbs_eq_one_of_doubled`
-/

open List

namespace Manifold3.SeifertIsotopy

open FreeGroup (of syllableProd IsTight)

/-- Each syllable is the first of a pair. -/
private theorem exists_succPair : ∀ {l : List (Bool × ℤ)} {r p : Bool × ℤ}, p ∈ l →
    ∃ u, (p, u) ∈ l.succPairs r
  | [a], r, p, hp => ⟨r, by simp_all [succPairs]⟩
  | a :: b :: l, r, p, hp => by
    rcases mem_cons.1 hp with rfl | hp'
    · exact ⟨b, by simp [succPairs]⟩
    · obtain ⟨u, hu⟩ := exists_succPair (r := r) hp'
      exact ⟨u, by simp [succPairs, hu]⟩

/-- **A doubled letter makes the gaps units.** -/
theorem natAbs_eq_one_of_doubled {ι : Type*} (φ : MulAut (FreeGroup (Fin 2))) (k g : ι → ℤ)
    {w : List ι} (hk : ∀ p ∈ w, k p ≠ 0) (hg : ∀ p ∈ w, g p ≠ 0)
    (htwo : ∃ p ∈ w, 2 ≤ (k p).natAbs) (hpos : ∃ p ∈ w, 0 < k p) (hneg : ∃ p ∈ w, k p < 0)
    (h : (∃ n : ℤ, IsConj (w.map fun p => of 0 ^ k p * of 1 ^ g p).prod
        (φ (of 0 ^ n * of 1 * (of 0 ^ n)⁻¹ * (of 1)⁻¹))) ∨
      ∃ A B : ℤ, IsConj (w.map fun p => of 0 ^ k p * of 1 ^ g p).prod
        (φ (of 0 ^ A * of 1 ^ B))) :
    ∀ p ∈ w, (g p).natAbs = 1 := by
  set σ := fun p => decide (0 < k p) with hσ
  set s := w.flatMap fun p => replicate ((k p).natAbs - 1) (σ p, 0) ++ [(σ p, g p)] with hs
  have hprod : syllableProd s = (w.map fun p => of 0 ^ k p * of 1 ^ g p).prod := by
    rw [FreeGroup.syllableProd_flatMap]
    exact congrArg List.prod (map_congr_left fun p hp => syllableVal_replicate _ _ (hk p hp))
  have htight : IsTight s := by
    intro q hq h0
    rcases hl : s with - | ⟨b, l⟩
    · simp [hl, cyclicPairs] at hq
    · rw [hl, cyclicPairs, ← hl] at hq
      exact eq_of_succPairs_blocks σ _ g hg q hq h0
  have hmem : ∀ p ∈ w, (σ p, g p) ∈ s := fun p hp =>
    mem_flatMap.2 ⟨p, hp, mem_append_right _ (mem_singleton_self _)⟩
  obtain ⟨p₀, hp₀, hp₀2⟩ := htwo
  have hmem₀ : (σ p₀, (0 : ℤ)) ∈ s :=
    mem_flatMap.2 ⟨p₀, hp₀, mem_append_left _ (mem_replicate.2 ⟨by omega, rfl⟩)⟩
  have hfirst : ∀ q ∈ s, ∃ u, (q, u) ∈ s.cyclicPairs := by
    intro q hq
    obtain ⟨b, l, hl⟩ : ∃ b l, s = b :: l := exists_cons_of_ne_nil (ne_nil_of_mem hq)
    rw [hl, cyclicPairs, ← hl]
    exact exists_succPair hq
  obtain ⟨K, hgap⟩ : ∃ K : ℤ, ∀ q ∈ s.cyclicPairs,
      (q.1.1 ≠ q.2.1 → q.1.2.natAbs = 1) ∧ (q.1.1 = q.2.1 →
        (bif q.1.1 then q.1.2 else -q.1.2) = K ∨ (bif q.1.1 then q.1.2 else -q.1.2) = K + 1) := by
    obtain ⟨pp, hpp, hpp0⟩ := hpos
    obtain ⟨pn, hpn, hpn0⟩ := hneg
    have hshape : ∀ A B : ℤ, IsConj (syllableProd s) (φ (of 0 ^ A * of 1 ^ B)) →
        ∃ K : ℤ, ∀ q ∈ s.cyclicPairs, (q.1.1 ≠ q.2.1 → q.1.2.natAbs = 1) ∧ (q.1.1 = q.2.1 →
          (bif q.1.1 then q.1.2 else -q.1.2) = K ∨
            (bif q.1.1 then q.1.2 else -q.1.2) = K + 1) := fun A B hc => by
      have hG := FreeGroup.gapShape_of_isConj φ A B htight hc
      obtain ⟨K, hK⟩ := hG.window ⟨_, hmem _ hpp, by simp [hσ, hpp0]⟩
        ⟨_, hmem _ hpn, by simp [hσ, hpn0.le]⟩
      exact ⟨K, fun q hq => ⟨hG.opposite q hq, hK q hq⟩⟩
    rcases h with ⟨n, hn⟩ | ⟨A, B, hAB⟩
    · rcases eq_or_ne n 0 with rfl | hn0
      · exact hshape 0 0 (by simpa [hprod] using hn)
      have hlen : 3 ≤ s.length := by
        have hsum : s.length = (w.map fun p => (k p).natAbs - 1 + 1).sum := by
          simp [hs, length_flatMap]
        obtain ⟨p₁, hp₁, hne⟩ : ∃ p₁ ∈ w, p₁ ≠ p₀ := by
          rcases lt_or_gt_of_ne (hk p₀ hp₀) with h0 | h0
          · exact ⟨pp, hpp, fun e => by subst e; omega⟩
          · exact ⟨pn, hpn, fun e => by subst e; omega⟩
        obtain ⟨u, v, rfl⟩ := append_of_mem hp₀
        have hp₁' : p₁ ∈ u ++ v := by
          simp only [mem_append, mem_cons] at hp₁ ⊢
          tauto
        have h1 := List.single_le_sum (l := (u ++ v).map fun p => (k p).natAbs - 1 + 1)
          (fun x _ => Nat.zero_le x) _ (mem_map.2 ⟨p₁, hp₁', rfl⟩)
        simp only [map_append, map_cons, sum_append, sum_cons] at hsum h1
        omega
      obtain ⟨K, τ, hτ, hK⟩ := FreeGroup.exists_signedGap_of_isConj_commutator φ hn0 htight
        (hprod ▸ hn) hlen
      refine ⟨K, fun q hq => ⟨fun hne => ?_, (hK q hq).1⟩⟩
      have := (hK q hq).2 hne
      cases hb : q.1.1 <;> simp [hb] at this <;> omega
    · exact hshape A B (hprod ▸ hAB)
  -- the empty gap puts the two values next to zero
  obtain ⟨u₀, hu₀⟩ := hfirst _ hmem₀
  have hK0 : K = 0 ∨ K + 1 = 0 := by
    have := (hgap _ hu₀).2 (htight _ hu₀ rfl)
    rcases hb : σ p₀ <;> simp [hb] at this <;> omega
  intro p hp
  obtain ⟨u, hu⟩ := hfirst _ (hmem p hp)
  have := hg p hp
  by_cases he : σ p = u.1
  · have hv := (hgap _ hu).2 he
    rcases hb : σ p <;> simp [hb] at hv <;> omega
  · exact (hgap _ hu).1 he

end Manifold3.SeifertIsotopy
