/-
The circles of the regular levels of a function on an annulus.
-/
import Canon.Lemmas.Analysis.Sard
import Canon.Lemmas.Jordan.SmoothDisc
import Canon.Lemmas.Jordan.Theta

/-!
# The regular levels of a function on an annulus

A smooth function near the closed annulus `1 ≤ ‖z‖ ≤ 2` that is low on both rims meets each
regular value above them in finitely many disjoint Jordan curves in the open annulus. The regular
values are dense.

## Main results

* `Manifold3.SeifertIsotopy.exists_circles_of_regular`
* `Manifold3.SeifertIsotopy.exists_regular_mem_Ioo`

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric MeasureTheory
open scoped ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The values of `g` on the closed annulus at which its differential does not vanish. -/
def annulusRegular (g : ℂ → ℝ) : Set ℝ :=
  {t | ∀ z ∈ closedBall (0 : ℂ) 2 \ ball 0 1, g z = t → fderiv ℝ g z ≠ 0}

variable {U : Set ℂ} {g : ℂ → ℝ}

/-- The regular values are dense. -/
theorem exists_regular_mem_Ioo (hU : IsOpen U) (hAU : closedBall (0 : ℂ) 2 \ ball 0 1 ⊆ U)
    (hg : ContDiffOn ℝ ∞ g U) {u v : ℝ} (huv : u < v) :
    (annulusRegular g ∩ Ioo u v).Nonempty := by
  by_contra h
  have hsub : Ioo u v ⊆ g '' {x | x ∈ U ∧ fderiv ℝ g x = 0} := fun t ht => by
    by_contra ht'
    exact h ⟨t, fun z hz hzt hd => ht' ⟨z, ⟨hAU hz, hd⟩, hzt⟩, ht⟩
  have h0 := measure_mono_null (μ := volume) hsub (Sard.volume_image_setOf_fderiv_eq_zero hU hg)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0
  linarith

/-- **The circles of a regular level.** -/
theorem exists_circles_of_regular (hAU : closedBall (0 : ℂ) 2 \ ball 0 1 ⊆ U)
    (hg : ContDiffOn ℝ ∞ g U) {t : ℝ} (ht : t ∈ annulusRegular g)
    (hrims : ∀ z ∈ sphere (0 : ℂ) 1 ∪ sphere 0 2, g z ≠ t) :
    ∃ 𝒞 : Set (Set ℂ), 𝒞.Finite ∧ (∀ C ∈ 𝒞, Jordan.IsJordanCurve C) ∧ 𝒞.PairwiseDisjoint id ∧
      (∀ C ∈ 𝒞, C ⊆ ball 0 2 \ closedBall 0 1) ∧
      ⋃₀ 𝒞 = {z ∈ ball (0 : ℂ) 2 \ closedBall 0 1 | g z = t} := by
  set X := {z ∈ ball (0 : ℂ) 2 \ closedBall 0 1 | g z = t}
  have hX : X = (closedBall (0 : ℂ) 2 \ ball 0 1) ∩ g ⁻¹' {t} := by
    ext z
    refine ⟨fun ⟨⟨h2, h1⟩, hz⟩ => ⟨⟨ball_subset_closedBall h2,
      fun h => h1 (ball_subset_closedBall h)⟩, hz⟩, fun ⟨⟨h2, h1⟩, hz⟩ => ⟨⟨?_, ?_⟩, hz⟩⟩
    · exact mem_ball.2 <| (mem_closedBall.1 h2).lt_of_ne fun e => hrims z (Or.inr e) hz
    · exact fun h => h1 <| mem_ball.2 <| (mem_closedBall.1 h).lt_of_ne fun e =>
        hrims z (Or.inl e) hz
  have hAc : IsCompact (closedBall (0 : ℂ) 2 \ ball 0 1) :=
    (isCompact_closedBall _ _).diff isOpen_ball
  have hXc : IsCompact X := by
    rw [hX]
    exact hAc.of_isClosed_subset
      ((hg.continuousOn.mono hAU).preimage_isClosed_of_isClosed hAc.isClosed isClosed_singleton)
      inter_subset_left
  have hXA : X ⊆ closedBall (0 : ℂ) 2 \ ball 0 1 := fun z hz =>
    ⟨ball_subset_closedBall hz.1.1, fun h => hz.1.2 (ball_subset_closedBall h)⟩
  obtain ⟨𝒞, hfin, hcup, hdisj, h𝒞⟩ := PlaneCurve.exists_circles hXc fun p hp => by
    refine ⟨ball 0 2 \ closedBall 0 1, fun z => g z - t, isOpen_ball.sdiff isClosed_closedBall,
      hp.1, (hg.mono fun z hz => hAU ⟨ball_subset_closedBall hz.1,
        fun h => hz.2 (ball_subset_closedBall h)⟩).sub contDiffOn_const, ?_, ?_⟩
    · rw [fderiv_sub_const]
      exact ht p (hXA hp) hp.2
    · ext z
      simp only [X, mem_inter_iff, mem_ofPred_eq, sub_eq_zero]
      tauto
  refine ⟨𝒞, hfin, fun C hC => ?_, hdisj,
    fun C hC z hz => (hcup.subset ⟨C, hC, hz⟩).1, hcup⟩
  obtain ⟨γ, hγ, hinj, hr⟩ := (h𝒞 C hC).1
  exact ⟨γ, hγ, hinj, hr⟩

end Manifold3.SeifertIsotopy
