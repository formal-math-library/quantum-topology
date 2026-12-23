import Canon.Other.Proofs.Lemmas.Manifold.LevelSurfaceEuler
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Sheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Basic

/-!
# The Euler characteristic of a sheet

A sheet is a compact transversal level part in the piece, so in an orientable manifold it has an
Euler characteristic, with the bounds by components of such parts.

## Main results

* `Canon.Sutured.Piece.IsSheet.exists_hasEulerChar`
* `Canon.Sutured.Piece.IsSheet.exists_hasEulerChar_component`
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ}

theorem IsSheet.isCompact_sheet (hφ : P.IsSheet φ) : IsCompact (P.sheet φ) :=
  P.isCompact_side.inter_right (isClosed_eq hφ.contMDiff.continuous continuous_const)

/-- A sheet is the part of the level of the imaginary part where the real part is positive. -/
theorem IsSheet.sheet_eq (hφ : P.IsSheet φ) :
    P.sheet φ = {x | x ∈ {y | 0 < (φ y).re} ∧ 0 ≤ P.height x ∧ (φ x).im = 0} := by
  ext x
  exact ⟨fun h => ⟨by simp [h.2], h.1, by simp [h.2]⟩,
    fun h => ⟨h.2.1, hφ.eq_one_of_im_eq_zero h.2.1 h.2.2 h.1.le⟩⟩

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- A component of a sheet has an Euler characteristic at most two, at most one when it meets the
edge; off the edge it is not positive unless it is a sphere. -/
theorem IsSheet.exists_hasEulerChar_component (hN : IsOrientableManifold 3 N) (hφ : P.IsSheet φ)
    (x : P.sheet φ) :
    ∃ χ, HasEulerChar (connectedComponent x) χ ∧ χ ≤ 2 ∧
      ((∃ y ∈ connectedComponent x, P.height y.1 = 0) → χ ≤ 1) ∧
      ((∀ y ∈ connectedComponent x, P.height y.1 ≠ 0) →
        IsEmpty (connectedComponent x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → χ ≤ 0) :=
  exists_hasEulerChar_component_levelPart hN P.isCompactSide hφ.contMDiff_im
    (isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous)) hφ.sheet_eq
    hφ.isCompact_sheet (fun x hx => hφ.regular x hx.1 hx.2)
    (fun x hx h0 => surjective_mfderiv_swap_pair (hφ.contMDiff_im.mdifferentiableAt (by simp))
      (P.isCompactSide.contMDiff.mdifferentiableAt (by simp))
      (hφ.transverse x h0 hx.2)) x

/-- A sheet has an Euler characteristic. -/
theorem IsSheet.exists_hasEulerChar (hN : IsOrientableManifold 3 N) (hφ : P.IsSheet φ) :
    ∃ χ, HasEulerChar (P.sheet φ) χ :=
  let ⟨_, χ, hχ, _⟩ := exists_hasEulerChar_levelPart hN P.isCompactSide hφ.contMDiff_im
    (isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous)) hφ.sheet_eq
    hφ.isCompact_sheet (fun x hx => hφ.regular x hx.1 hx.2)
    (fun x hx h0 => surjective_mfderiv_swap_pair (hφ.contMDiff_im.mdifferentiableAt (by simp))
      (P.isCompactSide.contMDiff.mdifferentiableAt (by simp))
      (hφ.transverse x h0 hx.2))
  ⟨χ, hχ⟩

end Canon.Sutured.Piece

end
