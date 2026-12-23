/-
The letters beside a wide gap of a word in the orbit of the commutator.
-/
import Canon.Lemmas.GroupTheory.FreeGroup.RisingRun
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.MeridianWord

/-!
# The letters beside a wide gap

Let a product of three or more factors `x ^ k * y ^ g`, with no exponent zero, be in the orbit of
the commutator of `x ^ n` and `y`. Where some `|g|` is two or more, the letters beside it are of
one sign, as the gaps between opposite signs are units. Neither of the two powers of `x` is a
double letter, as then zero would be one of the two values of the gaps between equal signs.

## Main results

* `Manifold3.SeifertIsotopy.unit_neighbours_of_wide_gap`
-/

open List

namespace Manifold3.SeifertIsotopy

open FreeGroup (of syllableProd IsTight)

/-- A block goes on with an empty gap or is one syllable. -/
private theorem exists_head_block (m : ℕ) (b : Bool) (x : ℤ) :
    ∃ z t, replicate m (b, (0 : ℤ)) ++ [(b, x)] = (b, z) :: t ∧ (0 < m → z = 0) := by
  rcases m with - | m
  · exact ⟨x, [], rfl, fun h => absurd h (lt_irrefl 0)⟩
  · exact ⟨0, replicate m (b, 0) ++ [(b, x)], rfl, fun _ => rfl⟩

/-- **Beside a wide gap.** In a word of the orbit of the commutator, the last factor's gap being
two or more, the powers of `x` of the last factor and of the first are one unit. -/
theorem unit_neighbours_of_wide_gap {ι : Type*} (φ : MulAut (FreeGroup (Fin 2))) {n : ℤ}
    (k g : ι → ℤ) {v u : ι} {l : List ι} (hl : l ≠ [])
    (hk : ∀ p ∈ v :: (l ++ [u]), k p ≠ 0) (hg : ∀ p ∈ v :: (l ++ [u]), g p ≠ 0)
    (h : IsConj ((v :: (l ++ [u])).map fun p => of 0 ^ k p * of 1 ^ g p).prod
      (φ (of 0 ^ n * of 1 * (of 0 ^ n)⁻¹ * (of 1)⁻¹)))
    (hwide : 2 ≤ (g u).natAbs) : k u = k v ∧ (k u = 1 ∨ k u = -1) := by
  set σ := fun p => decide (0 < k p) with hσ
  set block := fun p => replicate ((k p).natAbs - 1) (σ p, (0 : ℤ)) ++ [(σ p, g p)] with hblock
  set s := (v :: (l ++ [u])).flatMap block with hs
  have hprod : syllableProd s =
      ((v :: (l ++ [u])).map fun p => of 0 ^ k p * of 1 ^ g p).prod := by
    rw [FreeGroup.syllableProd_flatMap]
    exact congrArg List.prod (map_congr_left fun p hp => syllableVal_replicate _ _ (hk p hp))
  have htight : IsTight s := by
    intro q hq h0
    rcases hl' : s with - | ⟨b, l'⟩
    · simp [hl', cyclicPairs] at hq
    · rw [hl', cyclicPairs, ← hl'] at hq
      exact eq_of_succPairs_blocks σ _ g hg q hq h0
  rw [← hprod] at h
  have hne : s ≠ [] := by simp [hs, hblock]
  have hn : n ≠ 0 := by
    rintro rfl
    simp only [zpow_zero, one_mul, inv_one, mul_one, mul_inv_cancel, _root_.map_one] at h
    exact hne (FreeGroup.eq_nil_of_isConj_zpow htight (n := 0) (by simpa using h))
  have hlen : 3 ≤ s.length := by
    obtain ⟨a, l', rfl⟩ := exists_cons_of_ne_nil hl
    simp [hs, hblock, length_flatMap]
    omega
  obtain ⟨K, τ, hτ, hgap⟩ :=
    FreeGroup.exists_signedGap_of_isConj_commutator φ hn htight h hlen
  -- the last syllable and the first follow one another
  obtain ⟨z, t, hz, hz0⟩ := exists_head_block ((k v).natAbs - 1) (σ v) (g v)
  have hsz : s = (σ v, z) :: (t ++ l.flatMap block ++ block u) := by
    simp [hs, hblock, hz, flatMap_append]
  have hmem : ((σ u, g u), (σ v, z)) ∈ s.cyclicPairs := by
    rw [hsz, cyclicPairs, show (σ v, z) :: (t ++ l.flatMap block ++ block u) =
      ((σ v, z) :: (t ++ l.flatMap block ++ replicate ((k u).natAbs - 1) (σ u, 0))) ++
        [(σ u, g u)] by simp [hblock], succPairs_append]
    simp [succPairs]
  obtain ⟨h₁, h₂⟩ := hgap _ hmem
  have hsame : σ u = σ v := by
    by_contra hne'
    have := h₂ hne'
    cases hb : σ u <;> simp [hb] at this <;> omega
  have hK := h₁ hsame
  -- a double letter puts the empty gap among the two values
  have hsingle : ∀ p, (p = u ∨ p = v) → (k p).natAbs = 1 := by
    intro p hp
    by_contra hne'
    have hp' : p ∈ v :: (l ++ [u]) := by rcases hp with rfl | rfl <;> simp
    have := hk p hp'
    have h0 : ((σ p, (0 : ℤ)) : Bool × ℤ) ∈ s :=
      mem_flatMap.2 ⟨p, hp', mem_append_left _ (mem_replicate.2 ⟨by omega, rfl⟩)⟩
    obtain ⟨x, hx⟩ : ∃ x, ((σ p, (0 : ℤ)), x) ∈ s.cyclicPairs := by
      obtain ⟨i, j, hij⟩ := append_of_mem h0
      have hperm := cyclicPairs_perm_of_isRotated
        (isRotated_append (l := i) (l' := (σ p, (0 : ℤ)) :: j))
      obtain ⟨x, hx⟩ : ∃ x, ((σ p, (0 : ℤ)), x) ∈
          ((σ p, (0 : ℤ)) :: (j ++ i)).cyclicPairs := by
        cases hw : j ++ i <;> simp [cyclicPairs, succPairs]
      exact ⟨x, hij ▸ hperm.mem_iff.1 hx⟩
    have hzero := (hgap _ hx).1 (htight _ hx rfl)
    cases hb : σ u <;> cases hc : σ p <;> simp [hb, hc] at hK hzero <;> omega
  have hu := hsingle u (.inl rfl)
  have hv := hsingle v (.inr rfl)
  simp only [hσ, decide_eq_decide] at hsame
  omega

end Manifold3.SeifertIsotopy
