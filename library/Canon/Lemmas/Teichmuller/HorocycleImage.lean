/-
A horocycle about a cusp of a surface as a set of points.
-/
import Canon.Lemmas.Teichmuller.ArcCusps
import Canon.Lemmas.Teichmuller.Penner.SignedLengthUnique

/-!
# Horocycles on the surface

A horocycle about a cusp is given by its length, through a lift to the upper half-plane.  Its image
is a set of points of the surface, which does not depend on the coordinate at the cusp.  The image
of a long horocycle crosses itself, but horocycles of different lengths are always different sets.

## Main results

* `Teichmuller.IsCuspCoordinate.image_liftedHorocycle_eq`: the horocycle of a given length.
* `Teichmuller.IsCuspCoordinate.eq_of_image_liftedHorocycle_eq`: its length.
-/

open UpperHalfPlane Topology Filter Set
open scoped MatrixGroups

noncomputable section

namespace Teichmuller

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}
  {p : ℍ → S} {q : Puncture ι} {c c' : SL(2, ℝ)} {h h' : ℝ}

/-- The horocycle of a given length about a cusp does not depend on the coordinate. -/
theorem IsCuspCoordinate.image_liftedHorocycle_eq (hS : Surface.IsPuncturedSurface ι g n)
    (hp : IsFiniteAreaUniformization p) (hc : IsCuspCoordinate ι p q c)
    (hc' : IsCuspCoordinate ι p q c') (h : ℝ) :
    p '' liftedHorocycle c h = p '' liftedHorocycle c' h := by
  obtain ⟨Δ, hΔ⟩ := id hp.1
  have := t2Space_of_isPuncturedSurface hS
  have key : ∀ {c c' : SL(2, ℝ)}, IsCuspCoordinate ι p q c → IsCuspCoordinate ι p q c' →
      p '' liftedHorocycle c' h ⊆ p '' liftedHorocycle c h := by
    rintro c c' hc hc' _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨γ, hγ, b, hb⟩ := (hc.isCuspChart hΔ hS hp).exists_eq_smul_trans
      (hc'.isCuspChart hΔ hS hp) (comp_ne_of_notMem_range q.2)
      (hΔ.exists_smul_of_comp_eq hS.2.1.injective) fun γ hγ u => hΔ.comp_smul hγ u
    exact ⟨c • trans b • w, ⟨trans b • w, (trans_smul_im b w).trans hw, rfl⟩,
      ((congrArg p (hb w)).trans (hΔ.apply_smul hγ _)).symm⟩
  exact (key hc' hc).antisymm (key hc hc')

/-- A matrix that moves uncountably many points of a horizontal line to one height fixes
infinity. -/
theorem lower_left_eq_zero_of_not_countable {M : SL(2, ℝ)} {y r : ℝ} (hy : 0 < y)
    (hM : ¬ {t : ℝ | (M • (⟨⟨t, y⟩, hy⟩ : ℍ)).im = r}.Countable) : M 1 0 = 0 := by
  by_contra h0
  set s := √(y / r - (M 1 0 * y) ^ 2)
  refine hM (((Set.toFinite {s, -s}).preimage fun t _ t' _ e => mul_left_cancel₀ h0
    (add_right_cancel e)).subset (s := (fun t => M 1 0 * t + M 1 1) ⁻¹' {s, -s})
      fun t ht => ?_).countable
  have h1 : y / ((M 1 0 * t + M 1 1) ^ 2 + (M 1 0 * y) ^ 2) = r :=
    (sl2_smul_im M ⟨⟨t, y⟩, hy⟩).symm.trans ht
  have h2 : |M 1 0 * t + M 1 1| = √(y / r - (M 1 0 * y) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs, ← h1, div_div_cancel₀ hy.ne', add_sub_cancel_right]
  exact (abs_eq (Real.sqrt_nonneg _)).1 h2

/-- **The length of a horocycle can be read on the surface**: horocycles of different lengths about
a cusp are different sets. -/
theorem IsCuspCoordinate.eq_of_image_liftedHorocycle_eq (hS : Surface.IsPuncturedSurface ι g n)
    (hp : IsFiniteAreaUniformization p) (hc : IsCuspCoordinate ι p q c) (hh' : 0 < h')
    (e : p '' liftedHorocycle c h = p '' liftedHorocycle c h') : h = h' := by
  obtain ⟨Δ, hΔ⟩ := id hp.1
  have := hΔ.countable
  have hy := one_div_pos.2 hh'
  -- some element of the group moves uncountably many points of the second line to the first one
  obtain ⟨γ, hγ⟩ : ∃ γ : Δ, ¬ {t : ℝ | ((c⁻¹ * γ * c) • (⟨⟨t, 1 / h'⟩, hy⟩ : ℍ)).im =
      1 / h}.Countable := by
    by_contra! hall
    refine Cardinal.not_countable_real ((countable_iUnion hall).mono fun t _ => mem_iUnion.2 ?_)
    obtain ⟨u, hu, hpu⟩ : p (c • (⟨⟨t, 1 / h'⟩, hy⟩ : ℍ)) ∈ p '' liftedHorocycle c h :=
      e ▸ mem_image_of_mem p ⟨_, rfl, rfl⟩
    obtain ⟨γ, hγ, hγu⟩ := (hΔ.2.2.2 _ _).1 hpu.symm
    refine ⟨⟨γ, hγ⟩, ?_⟩
    rw [mem_ofPred_eq, mul_smul, mul_smul, hγu]
    exact mem_liftedHorocycle_iff.1 hu
  -- it fixes the cusp, so it is a translation
  have h0 := lower_left_eq_zero_of_not_countable hy hγ
  obtain ⟨t, ht⟩ : {t : ℝ | ((c⁻¹ * γ * c) • (⟨⟨t, 1 / h'⟩, hy⟩ : ℍ)).im = 1 / h}.Nonempty := by
    by_contra hne
    exact hγ (not_nonempty_iff_eq_empty.1 hne ▸ countable_empty)
  obtain ⟨Y, hY, hheight⟩ := (hc.isCuspChart hΔ hS hp).exists_height
  obtain ⟨w, hw, hw'⟩ := ((tendsto_smul_atImInfty h0).eventually ((atImInfty_mem _).2
    ⟨Y + 1, fun w hw => (lt_add_one Y).trans_le hw⟩)).and ((atImInfty_mem _).2
      ⟨Y + 1, fun w hw => (lt_add_one Y).trans_le hw⟩) |>.exists
  obtain ⟨m, hm⟩ := hheight γ γ.2 w _ hw' hw (by simp [mul_smul])
  rw [mem_ofPred_eq, mul_smul, mul_smul, hm, inv_smul_smul, trans_smul_im] at ht
  exact (inv_injective (by simpa using ht)).symm

end Teichmuller
