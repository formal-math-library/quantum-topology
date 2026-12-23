/-
Functions on a wide strip that are cut off.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.EdgeCutoffs
import Canon.Lemmas.SeibergWitten.VortexSurface.WideLift

/-!
# Cut functions on a wide strip

Functions on a wide strip are cut off near the points where they are no normal fields of the curve,
and behind the edges.

## Main results

* `SeibergWitten.VortexSurface.tsupport_cutoff_subset`,
  `SeibergWitten.VortexSurface.isPlaneTest_cutStrip`: the supports of such functions.
* `SeibergWitten.VortexSurface.isStripTest_cutStrip`: they are zero on the edges.
* `SeibergWitten.VortexSurface.cutStrip_cutStrip`: a wider cut-off does not change them.
-/

open Complex FloerAnalysis Set
open SeibergWitten.DiscSurface
open scoped ContDiff

noncomputable section

namespace SeibergWitten.VortexSurface

variable {g : ℕ} {α β r : ℝ} {Z : Set ℂ} {q' : Fin g → Bool → ℝ} {η η₂ : Fin g → ℝ → ℝ}
  {τ τ₂ : ℂ → ℝ} {a : ℂ → EuclideanSpace ℂ (Fin g)}

private theorem contDiff_apply (ha : ContDiff ℝ ∞ a) (j : Fin g) : ContDiff ℝ ∞ fun z => a z j :=
  (contDiff_piLp 2).1 ha j

private theorem contDiff_cutStrip_apply (hη : ∀ j, ContDiff ℝ ∞ (η j)) (hτ : ContDiff ℝ ∞ τ)
    (ha : ContDiff ℝ ∞ a) (j : Fin g) : ContDiff ℝ ∞ fun z => cutStrip η τ a z j :=
  (((hη j).comp reCLM.contDiff).mul hτ).smul (contDiff_apply ha j)

/-- The cut-off functions have supports in the parts of the strip. -/
theorem tsupport_cutoff_subset (hr : 0 < r)
    (hη0 : ∀ j, ∀ s ∉ Icc (q' j false - r / 2) (q' j true + r / 2), η j s = 0)
    (hτZ : Disjoint (tsupport τ) Z) (j : Fin g) :
    tsupport (fun z : ℂ => η j z.re * τ z) ⊆ stripPart r Z q' j := fun z hz => by
  have h1 : tsupport (fun z : ℂ => η j z.re * τ z) ⊆
      tsupport τ ∩ re ⁻¹' Icc (q' j false - r / 2) (q' j true + r / 2) := by
    refine closure_minimal (fun z hz => ⟨subset_tsupport _ (right_ne_zero_of_mul hz), ?_⟩)
      ((isClosed_tsupport τ).inter (isClosed_Icc.preimage continuous_re))
    by_contra h
    exact left_ne_zero_of_mul hz (hη0 j _ h)
  obtain ⟨h2, h3, h4⟩ := h1 hz
  exact ⟨disjoint_left.1 hτZ h2, by linarith, by linarith⟩

/-- Functions that are cut off have components with supports in the parts of the strip. -/
theorem isPlaneTest_cutStrip (hr : 0 < r) (hη : ∀ j, ContDiff ℝ ∞ (η j))
    (hη0 : ∀ j, ∀ s ∉ Icc (q' j false - r / 2) (q' j true + r / 2), η j s = 0)
    (hτ : ContDiff ℝ ∞ τ) (hτZ : Disjoint (tsupport τ) Z) (ha : ContDiff ℝ ∞ a)
    (hac : HasCompactSupport a) (j : Fin g) :
    IsPlaneTest (stripPart r Z q' j) fun z => cutStrip η τ a z j where
  contDiff := contDiff_cutStrip_apply hη hτ ha j
  hasCompactSupport := hac.mono fun z hz h => hz (by
    simp [cutStrip, h])
  tsupport_subset := (closure_mono (Function.support_smul_subset_left _ _)).trans
    (tsupport_cutoff_subset hr hη0 hτZ j)

/-- Functions that are cut off are zero on the edges. -/
theorem isStripTest_cutStrip (hη : ∀ j, ContDiff ℝ ∞ (η j)) (hη0 : ∀ j, η j α = 0 ∧ η j β = 0)
    (hτ : ContDiff ℝ ∞ τ) (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a) :
    IsStripTest α β (cutStrip η τ a) where
  contDiff := (contDiff_piLp 2).2 (contDiff_cutStrip_apply hη hτ ha)
  hasCompactSupport := hac.mono fun z hz h => hz (by
    ext j
    simp [cutStrip, h])
  left t := by
    have h : cutStrip η τ a ⟨α, t⟩ = 0 := by
      ext j
      simp [cutStrip, (hη0 j).1]
    rw [h, map_zero]
  right t := by
    have h : cutStrip η τ a ⟨β, t⟩ = 0 := by
      ext j
      simp [cutStrip, (hη0 j).2]
    rw [h, map_zero]

/-- A wider cut-off does not change functions that are cut off. -/
theorem cutStrip_cutStrip (hη : ∀ j s, η j s ≠ 0 → η₂ j s = 1) (hτ : ∀ z, τ z ≠ 0 → τ₂ z = 1)
    (a : ℂ → EuclideanSpace ℂ (Fin g)) : cutStrip η₂ τ₂ (cutStrip η τ a) = cutStrip η τ a := by
  ext z j
  by_cases h : η j z.re * τ z = 0
  · rcases mul_eq_zero.1 h with h | h <;> simp [cutStrip, h]
  · simp [cutStrip, hη j z.re (left_ne_zero_of_mul h), hτ z (right_ne_zero_of_mul h)]

end SeibergWitten.VortexSurface
