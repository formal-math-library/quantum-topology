/-
The exceptional Seifert symbols in terms of their base orbifolds.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.BaseTypes

/-!
# The bases of exceptional symbols

The six kinds of exceptional symbols are given by their bases.  These bases are the closed
orbifolds with cone points whose orbifold characteristic is not negative, apart from the torus and
from six spheres with three cone points.

## Main results

* `NormalSurfaces.SeifertClass.isExceptional_iff`
-/

open Manifold3

namespace NormalSurfaces.SeifertClass

/-- An exceptional symbol has a base of characteristic at least zero. -/
theorem baseChar_nonneg_of_isExceptional {I : SeifertSymbol} (h : I.IsExceptional) :
    0 ≤ baseChar I := by
  have hle : ∀ s : Multiset (ℕ × ℤ), (s.map fun x => 1 - (x.1 : ℚ)⁻¹).sum ≤ Multiset.card s :=
    fun s => by
      refine (Multiset.sum_map_le_sum_map _ (fun _ => (1 : ℚ)) fun x _ => ?_).trans_eq (by simp)
      simp
  have htwo : ∀ s : Multiset (ℕ × ℤ), (∀ x ∈ s, x.1 = 2) →
      (s.map fun x => 1 - (x.1 : ℚ)⁻¹).sum = Multiset.card s / 2 := fun s hs => by
    rw [Multiset.map_congr rfl fun x hx => by rw [hs x hx]]
    simp
    ring
  obtain ⟨b, o, g, s⟩ := I
  rcases h with ⟨ho, hg, hc⟩ | ⟨ho, hg, hc, h2⟩ | ⟨ho, hg, hc⟩ | ⟨ho, hg, hc, h2⟩ |
    ⟨ho, hg, hc, h2⟩ | ⟨ho, hg, hc⟩ <;> simp only at ho hg hc <;> subst ho hg <;>
    simp only [baseChar]
  · have : (Multiset.card s : ℚ) ≤ 2 := by exact_mod_cast hc
    have := hle s
    simp only [if_true, Nat.cast_zero]
    linarith
  · obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.1 (Multiset.le_count_iff_replicate_le.1 h2)
    have hsum : (s.map fun x => 1 - (x.1 : ℚ)⁻¹).sum =
        ((s.map Prod.fst).map fun n : ℕ => 1 - (n : ℚ)⁻¹).sum := by
      rw [Multiset.map_map]
      rfl
    have hct : Multiset.card t = 1 := by
      have := congrArg Multiset.card ht
      simp only [Multiset.card_map, Multiset.card_add, Multiset.card_replicate] at this
      omega
    obtain ⟨n, rfl⟩ := Multiset.card_eq_one.1 hct
    rw [hsum, ht]
    simp only [Multiset.map_add, Multiset.map_replicate, Multiset.map_singleton, Multiset.sum_add,
      Multiset.sum_replicate, Multiset.sum_singleton]
    have : (0 : ℚ) ≤ (n : ℚ)⁻¹ := by positivity
    norm_num
    linarith
  · have : (Multiset.card s : ℚ) ≤ 1 := by exact_mod_cast hc
    have := hle s
    simp only [Bool.false_eq_true, if_false, Nat.cast_one]
    linarith
  · rw [htwo s h2, hc]
    norm_num
  · rw [htwo s h2, hc]
    norm_num
  · rw [Multiset.card_eq_zero.1 hc]
    norm_num

/-- **The exceptional symbols are given by the characteristic of the base**: a normalised symbol is
exceptional if and only if the orbifold characteristic of its base is not negative and the base is
neither the torus without cone points nor a sphere with three cone points of the orders `2, 3, 3`,
`2, 3, 4`, `2, 3, 5`, `2, 3, 6`, `2, 4, 4` or `3, 3, 3`. -/
theorem isExceptional_iff {I : SeifertSymbol} (hI : I.IsNormalised)
    (hg : I.orientableBase = false → I.genus ≠ 0) :
    I.IsExceptional ↔ 0 ≤ baseChar I ∧
      ¬ (I.orientableBase = true ∧ I.genus = 1 ∧ I.pairs = 0) ∧
      ¬ (I.orientableBase = true ∧ I.genus = 0 ∧ I.pairs.map Prod.fst ∈ rigidTriples) := by
  refine ⟨fun h => ⟨baseChar_nonneg_of_isExceptional h, fun ⟨ho, hg, hp⟩ => ?_,
    fun ⟨ho, _, hp⟩ => ?_⟩, fun ⟨h0, h1, h2⟩ => ?_⟩
  · simp [SeifertSymbol.IsExceptional, ho, hg] at h
  · have key : ∀ t ∈ rigidTriples, Multiset.card t = 3 ∧ Multiset.count 2 t ≤ 1 := by decide
    obtain ⟨hc, h2⟩ := key _ hp
    exact not_isExceptional_of_triple ho (by simpa using hc) h2 h
  · by_contra hX
    rcases baseChar_cases hI hX hg with h | h | h
    exacts [absurd h0 (not_le.2 h), h1 h, h2 h]

end NormalSurfaces.SeifertClass
