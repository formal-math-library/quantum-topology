/-
Families of complexes whose levels differ little.
-/
import Canon.Lemmas.MonopoleFloer.Levels.LogClose

/-!
# Families of complexes whose levels differ little

If the complexes of one family belong to another one after a small change of their levels, then the
levels of the two families agree up to factors near one.

## Main result

* `MonopoleFloer.LevelComplex.AreLogClose.of_withLevel_mem`
-/

open Filter

namespace MonopoleFloer.LevelComplex

variable {N : ℕ} {R : Type*} [CommRing R] {D D' : ℝ → ℝ → Set (LevelComplex N R)}

/-- **Slightly different levels** agree up to factors near one. -/
theorem AreLogClose.of_withLevel_mem (h : AreLogClose D D 0 0) (h' : AreLogClose D' D' 0 0)
    (hD : ∀ r, Monotone (D r)) (hD' : ∀ r, Monotone (D' r))
    (hD₀ : ∀ η > 0, ∀ᶠ r in atTop, ∀ δ > 0, ∃ δ' > 0, ∀ K ∈ D' r δ',
      ∃ t, |t| ≤ η ∧ K.withLevel (· + t) ∈ D r δ) : AreLogClose D D' 0 0 := by
  intro S hS a B ε hB hε
  filter_upwards [h S hS a B (ε / 2) hB (half_pos hε), h' S hS a B ε hB hε,
    hD₀ (min (1 / 2) (ε / 4)) (by positivity)] with r h1 h2 h3
  obtain ⟨δ₁, hδ₁, h1⟩ := h1
  obtain ⟨δ₂, hδ₂, h2⟩ := h2
  obtain ⟨δ₃, hδ₃, h3⟩ := h3 δ₁ hδ₁
  refine ⟨min δ₁ (min δ₂ δ₃), by positivity, fun K hK K' hK' => ?_⟩
  replace hK := hD r (min_le_left _ _) hK
  have h4 := hD' r ((min_le_right _ _).trans (min_le_left _ _)) hK'
  obtain ⟨t, ht, hK''⟩ := h3 K' (hD' r ((min_le_right _ _).trans (min_le_right _ _)) hK')
  obtain ⟨h5, -, h6⟩ := h1 K hK _ hK''
  obtain ⟨h7, -, -⟩ := h2 K' h4 K' h4
  refine ⟨h5, h7, ?_⟩
  have hlog {u v : ℝ} (hu : 1 / 2 ≤ u) (hv : 1 / 2 ≤ v) :
      Real.log u - Real.log v ≤ 2 * |u - v| := by
    have hv0 : 0 < v := by linarith
    rw [← Real.log_div (by linarith) hv0.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one hv0.ne', div_le_iff₀ hv0]
    nlinarith [le_abs_self (u - v), abs_nonneg (u - v)]
  refine (h6.of_abs_level_sub_le (l := fun x k => Real.log (K'.level x k + B) - 0)
    (half_pos hε).le fun k hk x hx => ?_).mono subset_rfl le_rfl (by linarith)
  have h8 := h7 k hk x hx
  change |Real.log (K'.level x k + B) - 0 - (Real.log (K'.level x k + t + B) - 0)| ≤ ε / 2
  have h9 := abs_le.1 (ht.trans (min_le_left _ _))
  have h10 : 2 * |t| ≤ ε / 2 := by linarith [ht.trans (min_le_right _ _)]
  have h11 := hlog (u := K'.level x k + B) (v := K'.level x k + t + B) (by linarith) (by linarith)
  have h12 := hlog (u := K'.level x k + t + B) (v := K'.level x k + B) (by linarith) (by linarith)
  rw [show K'.level x k + B - (K'.level x k + t + B) = -t by ring, abs_neg] at h11
  rw [show K'.level x k + t + B - (K'.level x k + B) = t by ring] at h12
  exact abs_le.2 ⟨by linarith, by linarith⟩

end MonopoleFloer.LevelComplex
