/-
Families of moving one-forms whose solutions with given fluxes form regions.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.RegionLine

/-!
# Families of lines with regions of solutions

A line is an exact one-form that moves for a bounded time. Two lines with the same beginning are
joined by a family of lines. If each of them has a region of solutions, as in
`Canon.Lemmas.SeibergWitten.VortexSurface.RegionLine`, and the given fluxes are continuous, the
numbers of solutions in the regions at both ends of the family are compared in short steps.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegionFamily`
-/

open MonopoleFloer Set
open SeibergWitten.VortexSurface

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable (D : SliceDatum) {Λ : Type*} {A : Λ → ℝ}

/-- The lines with the primitives `Ξ s` have regions for all `s` in `[0, 1]`. They begin at one
one-form, and their fluxes `φ s` are continuous. -/
structure IsRegionFamily (lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice))
    (l : GradedLabel A) (R E₀ h a ε E C v α v' S : ℝ) (Ξ : ℝ → ℝ → D.Slice → Fin 3 → ℝ)
    (φ : ℝ → ℝ) : Prop where
  isSmooth : IsSmoothFunctionFamily fun p : ℝ × ℝ => Ξ p.1 p.2
  continuous : Continuous φ
  eq_left (s : ℝ) {t : ℝ} : t ≤ -S → Ξ s t = Ξ 0 (-S)
  eq_right (s : ℝ) {t : ℝ} : S ≤ t → Ξ s t = Ξ s S
  isRegionLine {s : ℝ} : s ∈ Icc (0 : ℝ) 1 →
    D.IsRegionLine lab l R E₀ h a ε E C v α v' S (Ξ s) (φ s)

variable {D} {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {l : GradedLabel A}
  {R E₀ h a ε E C v α v' S : ℝ} {Ξ : ℝ → ℝ → D.Slice → Fin 3 → ℝ} {φ : ℝ → ℝ}

/-- The interval in which the one-forms move may be any larger one. -/
theorem IsRegionFamily.mono (H : D.IsRegionFamily lab l R E₀ h a ε E C v α v' S Ξ φ) {S' : ℝ}
    (hS : S ≤ S') : D.IsRegionFamily lab l R E₀ h a ε E C v α v' S' Ξ φ where
  __ := H
  eq_left s _ ht := by rw [H.eq_left s (by linarith), H.eq_left 0 (by linarith : -S' ≤ -S)]
  eq_right s _ ht := by rw [H.eq_right s (hS.trans ht), H.eq_right s hS]
  isRegionLine hs := (H.isRegionLine hs).mono hS

end FurtherProofs.MonopoleKnot.SliceDatum
