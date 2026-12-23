import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Exchange

/-!
# High and low discs which meet only on the knot

A high and a low disc at one level which meet only on the knot meet only in common ends. A thin
knot other than the unknot has no such discs at a regular level.

## Main results

* `Canon.ThinPosition.IsThin.not_subset_sphereImage`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.ThinPosition

/-- A critical time of the height on a knot is congruent to one in the first turn, at the same
height. -/
theorem exists_mem_critical {K : Knot} {u : ℝ} (h0 : deriv (height K) u = 0) :
    ∃ s ∈ critical K, height K s = height K u := by
  have hd : Periodic (deriv (height K)) 1 := fun x => by
    rw [← deriv_comp_add_const _ (1 : ℝ) x, funext (periodic_height K)]
  obtain ⟨s, hs, e⟩ := Periodic.exists_mem_Ico₀ (f := fun x => (height K x, deriv (height K) x))
    (fun x => Prod.ext (periodic_height K x) (hd x)) one_pos u
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
  exact ⟨s, ⟨hs, e₂.symm.trans h0⟩, e₁.symm⟩

/-- A high and a low disc which meet only on the knot meet only in common ends. -/
theorem LevelDisc.disc_inter_disc_subset {K : Knot} {r : ℝ} {D D' : LevelDisc K r} (hD : D.IsHigh)
    (hD' : D'.IsLow) (h : D.disc ∩ D'.disc ⊆ K.1.sphereImage) :
    D.disc ∩ D'.disc ⊆ D.ends ∩ D'.ends := by
  rintro x ⟨hx, hx'⟩
  have hxK := h ⟨hx, hx'⟩
  obtain ⟨z, ⟨hz, hzi⟩, rfl⟩ := D.disc_inter_sphereImage.subset ⟨hx, hxK⟩
  obtain ⟨w, ⟨hw, hwi⟩, hwe⟩ := D'.disc_inter_sphereImage.subset ⟨hx', hxK⟩
  simp only at hwe ⊢
  have hr : ∀ {E : LevelDisc K r} {z : ℂ}, ‖z‖ = 1 → z.im = 0 → E.thick (z, 0) ∈ E.ends := by
    intro E z hz hzi
    have hz' : z = (z.re : ℂ) := Complex.ext rfl (by simp [hzi])
    rw [hz', Complex.norm_real, Real.norm_eq_abs, abs_eq zero_le_one] at hz
    rcases hz with h | h <;> rw [hz', h] <;> simp [LevelDisc.ends]
  rcases hzi.eq_or_lt with hz0 | hz0
  · refine ⟨hr hz hz0.symm, ?_⟩
    rcases hwi.eq_or_lt with hw0 | hw0
    · exact hwe ▸ hr hw hw0.symm
    · have := hD' w ⟨hw, hwi⟩ hw0
      rw [hwe, D.height_ends (hr hz hz0.symm)] at this
      exact absurd this (lt_irrefl r)
  · exfalso
    have h₁ := hD z ⟨hz, hzi⟩ hz0
    rcases hwi.eq_or_lt with hw0 | hw0
    · rw [← hwe, D'.height_ends (hr hw hw0.symm)] at h₁
      exact lt_irrefl r h₁
    · exact (hwe ▸ hD' w ⟨hw, hwi⟩ hw0).not_gt h₁

/-- A thin knot other than the unknot has no high and low disc at a regular level which meet only
on the knot. -/
theorem IsThin.not_subset_sphereImage {K : Knot} {r : ℝ} (hK : IsThin K)
    (hunk : ¬IsUnknotInSphere K.1.sphereImage) (hr : r ∉ height K '' critical K)
    {D D' : LevelDisc K r} (hD : D.IsHigh) (hD' : D'.IsLow) :
    ¬D.disc ∩ D'.disc ⊆ K.1.sphereImage := fun h => by
  refine hunk (hK.isUnknotInSphere (fun t ht h0 => hr ?_) hD hD'
    (LevelDisc.disc_inter_disc_subset hD hD' h))
  obtain ⟨s, hs, hse⟩ := exists_mem_critical h0
  exact ⟨s, hs, hse.trans ht⟩

end Canon.ThinPosition

end
