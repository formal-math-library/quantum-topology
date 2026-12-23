import Canon.Lemmas.Skein.MullerMirror
import Canon.Lemmas.Skein.VerticalArcLift
import Canon.Lemmas.Skein.VerticalLoopLift
import Canon.Skein.Muller.QuantumBracelet

/-!
# The mirror image of a vertical band

The mirror image in the height of a vertical band over a curve is the vertical band over the same
curve at the opposite heights.  The two ends of an arc that returns to its starting point are at
different heights.

## Main statements

* `Skein.MullerSkein.isBandOver_reflect`: the mirror image of a vertical band.
* `Skein.MullerSkein.height_ne_of_isBandOver`: the heights of the two ends of a returning band.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*}

omit [TopologicalSpace S] in
/-- The mirrored vertical band over a curve is the vertical band at the opposite heights. -/
theorem mirroredBand_verticalBand (γ : ℝ → S) (η : ℝ → ℝ) (r : ℝ) :
    mirroredBand (verticalBand γ η r) = verticalBand γ (fun t => -η t) r := by
  funext ⟨t, s⟩
  simp only [mirroredBand_apply, verticalBand, Prod.mk.injEq, true_and]
  ring

namespace MullerSkein

/-- The mirror image of a vertical band over a curve is the vertical band over this curve at the
opposite heights, of the same half-width. -/
theorem isBandOver_reflect {T : StatedTangle I X L} {γ : ℝ → S} {η : ℝ → ℝ} {r : ℝ}
    (h : IsQuantumBracelet.IsBandOver T γ η r) :
    IsQuantumBracelet.IsBandOver T.reflect γ (fun t => -η t) r := by
  obtain ⟨hr, hinj, hT, hp⟩ := h
  refine ⟨hr, hinj, ?_, ?_⟩
  · rw [StatedTangle.reflect_fst, hT, ← image_mirroredBand_bandRect, mirroredBand_verticalBand]
  · rcases hp with hp | hp
    · have h' := isTangleParam_mirroredBand hp
      simp only [mirroredBand_verticalBand] at h'
      exact Or.inl (by convert h' using 1)
    · have h' := isTangleParam_mirroredBand hp
      simp only [mirroredBand_verticalBand] at h'
      exact Or.inr (by convert h' using 1)

/-- When the two ends of a band over a curve are one point of an end locus on the boundary, they
are at different heights. -/
theorem height_ne_of_isBandOver (hXb : X ⊆ I.boundary S) {T : StatedTangle I X L} {γ : ℝ → S}
    {η : ℝ → ℝ} {r : ℝ} (h : IsQuantumBracelet.IsBandOver T γ η r) (h0 : γ 0 ∈ X)
    (h1 : γ 1 = γ 0) : η 0 ≠ η 1 := by
  obtain ⟨-, -, -, hloop | harc⟩ := h
  · exact absurd (hXb h0) ((I.isInteriorPoint_iff_not_isBoundaryPoint _).1
      (VerticalBandFamily.isInteriorPoint_curve hloop.1.1 0))
  · intro e
    have := harc.1.2.2.2.1 0 0 (0, 0) ⟨⟨le_rfl, zero_le_one⟩, by norm_num, by norm_num⟩
      (1, 0) ⟨⟨zero_le_one, le_rfl⟩, by norm_num, by norm_num⟩
      (by simp [verticalBand, h1, e])
    simp at this

end MullerSkein

end Skein
