/-
The strip of a strand with a good plan in a triangular cell.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.CellPlanSlide

/-!
# The strip of a strand with a good plan

A one-strand move of a picture in the standard cube happens in a triangular cell
`γ = φ ∘ triangularChart R G`.  A strand `σ` of the cube with a good plan in the cell
(`Skein.KCF.IsPlanStrand`) is the image of a strip of the cell, and this strip is joined to the
flat strip of the cell; so the strips over two such strands are joined to each other.

## Main statements

* `Skein.KCF.IsPlanStrand.exists_strip`: a strand with a good plan is, in the coordinates of
  the cell, a strip which is joined to the flat strip.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.KCF

open Skein.StripSurgery

variable {R : ℝ × ℝ → ℝ × ℝ} {G : EuclideanSpace ℝ (Fin 3) → ℝ}

/-- **CELLPLAN.**  A strand of the cube with a good plan in a triangular cell is, in the
coordinates of the cell, a strip which is joined to the flat strip. -/
theorem IsPlanStrand.exists_strip (hR : ContDiff ℝ ∞ R) (hG : ContDiff ℝ ∞ G)
    (hRinj : Function.Injective R)
    (hRdet : ∀ q, 0 < (fderiv ℝ R q (1, 0)).1 * (fderiv ℝ R q (0, 1)).2 -
      (fderiv ℝ R q (1, 0)).2 * (fderiv ℝ R q (0, 1)).1)
    (hGz : ∀ p, 0 < fderiv ℝ G p (EuclideanSpace.single 2 1))
    {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {δ : ℝ} (hσ : IsPlanStrand R G σ δ)
    (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    ∃ S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3), IsStripOn 1 S ℓ ∧
      (∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, triangularChart R G (S (t, s)) = σ (t, s)) ∧
      StripIsotopic S ℓ (fun q => (!₂[q.1, q.2 / 4, 0] : EuclideanSpace ℝ (Fin 3))) ℓ := by
  obtain ⟨S, η, hη, hS, h⟩ := hσ.exists_isStripOn hR hG hRinj hRdet hGz ℓ
  have hΓ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      triangularChart R G (S (t, s)) = σ (t, s) := fun t ht s hs =>
    h t s (abs_le.2 ht) (by linarith [abs_le.2 hs])
  exact ⟨S, hS, hΓ, hσ.stripIsotopic_flat hR hRdet hS hΓ⟩

end Skein.KCF
