import Canon.Lemmas.SymplecticKhovanov.Potential.Basic

/-!
# Existence of potentials on the slice

## Main results

* `SymplecticKhovanov.exists_isSummand`
* `SymplecticKhovanov.exists_isSlicePotential`
-/

namespace SymplecticKhovanov

/-- There are summands for every exponent, which depend only on the modulus. -/
theorem exists_isSummand {β : ℝ} (hβ : 1 < β) : ∃ φ, IsSummand β φ ∧ ∀ z, φ z = φ ‖z‖ := by
  obtain ⟨φ, h0, h1, h2, h3⟩ := exists_smoothing_norm (one_pos.trans hβ)
  exact ⟨φ, ⟨hβ, h1, h2, h3⟩, h0⟩

/-- There are asymptotically homogeneous potentials for every exponent above `n`, which depend only
on the moduli of the entries. -/
theorem exists_isSlicePotential_norm {n : ℕ} {α : ℝ} (h : n < α) :
    ∃ φ, IsSlicePotential n α φ ∧ ∀ i z, φ i z = φ i ‖z‖ := by
  have h1 : ∀ i : Fin n, 1 < α / (i + 1) := fun i => by
    have h1 : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    rw [one_lt_div (by positivity)]
    exact h1.trans_lt h
  choose φ hφ hn using fun i => exists_isSummand (h1 i)
  refine ⟨fun i => if hi : i < n then φ ⟨i, hi⟩ else 0, ⟨h, fun i hi => ?_, fun i hi => ?_,
    fun i hi => ?_⟩, fun i z => ?_⟩
  · simpa only [hi, dif_pos] using (hφ _).contDiff
  · simpa only [hi, dif_pos] using (hφ ⟨i, hi⟩).hasCompactSupport
  · simpa only [hi, dif_pos] using (hφ _).laplacian_pos
  · by_cases hi : i < n
    · simpa only [hi, dif_pos] using hn ⟨i, hi⟩ z
    · simp only [hi, dif_neg, not_false_eq_true, Pi.zero_apply]

theorem exists_isSlicePotential {n : ℕ} {α : ℝ} (h : n < α) : ∃ φ, IsSlicePotential n α φ :=
  (exists_isSlicePotential_norm h).imp fun _ h => h.1

end SymplecticKhovanov
