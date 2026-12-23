/-
A gap between a real number and finitely many arithmetic progressions.
-/
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Gaps above a level

The actions of the generators of the complexes of a plug lie in finitely many classes modulo one. So
above each level there is a gap.

## Main result

* `SeibergWitten.HeegaardPlug.exists_gap_above`
-/

open Filter Set Topology

namespace SeibergWitten.HeegaardPlug

/-- **A gap above a level**: if `a` is less than `L`, no number `b j + k` lies between `a` and
`a + η`, for a small `η`. -/
theorem exists_gap_above {J : Type*} [Finite J] (b : J → ℝ) {a L η₀ : ℝ} (haL : a < L)
    (hη₀ : 0 < η₀) :
    ∃ η > 0, η ≤ η₀ ∧ η ≤ 1 ∧ a + η ≤ L ∧ ∀ (j : J) (k : ℕ), b j + k ≤ a ∨ a + η < b j + k := by
  have h1 (j : J) : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ k : ℕ, b j + k ≤ a ∨ a + t < b j + k := by
    obtain h0 | h0 := lt_or_ge a (b j)
    · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 h0)] with t ht k
      exact .inr (by linarith [ht.2, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    have h1 := Nat.lt_floor_add_one (a - b j)
    filter_upwards [Ioo_mem_nhdsGT (show 0 < b j + (⌊a - b j⌋₊ + 1) - a by linarith)] with t ht k
    refine (le_or_gt _ _).imp_right fun h => ?_
    have h2 : (⌊a - b j⌋₊ : ℝ) + 1 ≤ k := by
      exact_mod_cast (Nat.floor_lt (sub_nonneg.2 h0)).2 (by linarith : _ < (k : ℝ))
    linarith [ht.2]
  obtain ⟨η, h2, h3, h4⟩ := ((eventually_all.2 h1).and
    (Ioc_mem_nhdsGT (lt_min hη₀ (lt_min one_pos (sub_pos.2 haL))))).exists
  obtain ⟨h4, h5, h6⟩ : η ≤ η₀ ∧ η ≤ 1 ∧ η ≤ L - a := by simpa using h4
  exact ⟨η, h3, h4, h5, by linarith, h2⟩

end SeibergWitten.HeegaardPlug
