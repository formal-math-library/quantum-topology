/-
Shifted turned starts on a piece.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.PieceTurn.Shift
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.ZeroSignRepresentative

/-!
# Shifted turned starts

The sign of a configuration of a piece against an outward field is read as well from segments
whose turned start is shifted by a small multiple of the fourfold scaling of the function.  All
but countably many small shifts make the start injective, and all keep one gap.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.PreData.exists_turnedShift`: these shifts.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal RealInnerProductSpace Matrix
open Set Filter Quaternion Manifold MeasureTheory Module

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold.PreData

open Cylinder

private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H}

/-- **The shifts of the turned start** of an adapted configuration. -/
theorem exists_turnedShift (d : P.PreData b) (Q : P.OutwardField) {u : P.Field}
    {f : P.carrier → C₇} (hu : IsEndField d.isFrame d.endField u)
    (hdu : ∀ x, 1 < d.exhaustion x → direction d.isFrame u x = direction d.isFrame d.endField x)
    (hfc : Continuous f)
    (hf : Tendsto (fun x => f x - d.reference x) (comap d.exhaustion atTop) (𝓝 0)) :
    ∃ (ε₀ : ℝ) (S : Set ℝ) (g : ℝ), 0 < ε₀ ∧ S.Countable ∧ 0 < g ∧
      ∀ ε : ℝ, |ε| ≤ ε₀ → ε ∉ S →
        ∀ (hρ : MemLp (linearizationField d.isFrame u (d.turnedConfiguration Q)) ∞
            (frameVolume d.frame))
          (hfm : MemLp (linearizationField d.isFrame u f) ∞ (frameVolume d.frame))
          (hA : MemLp (fun x => defectTerm d.isFrame (direction d.isFrame (d.turnedField Q)) x +
            ε • tripleScale 4) ∞ (frameVolume d.frame)),
          (∀ s ∈ Icc (0 : ℝ) 1, SpectralFlow.GapResolvent (tripleIncl d.isFrame)
            (perturbedSegment hρ hfm hA s) g) ∧
          Function.Injective (perturbedSegment hρ hfm hA 0) ∧
          (SpectralFlow.segmentFlow (tripleIncl d.isFrame)
            (perturbedSegment hρ hfm hA) 0 1).negOnePow = d.pieceSign Q u f := by
  set s := 2 * Real.sqrt d.strength
  have hs : s ≠ 0 := (mul_pos two_pos (Real.sqrt_pos.2 d.strength_pos)).ne'
  have hev : ∀ᶠ x in comap d.exhaustion atTop, d.reference x = ((s : ℍ[ℝ]), 0) :=
    ((eventually_gt_atTop (0 : ℝ)).comap d.exhaustion).mono fun x hx => d.reference_eq hx
  have hfl : Tendsto f (comap d.exhaustion atTop) (𝓝 ((s : ℍ[ℝ]), 0)) :=
    tendsto_sub_nhds_zero_iff.1 (hf.congr' (hev.mono fun x hx => by rw [hx]))
  have hρl := d.tendsto_turnedConfiguration Q
  have hρm := d.memLp_top_linearizationField_of_tendsto hdu hu
    (d.continuous_turnedConfiguration Q) hρl
  have hfm := d.memLp_top_linearizationField_of_tendsto hdu hu hfc hfl
  have hD := d.memLp_defectTerm_turnedField Q
  have hq := d.contMDiff_direction_turnedField Q
  have hq1 : ∀ x, direction d.isFrame (d.turnedField Q) x ⬝ᵥ
      direction d.isFrame (d.turnedField Q) x = 1 := fun x =>
    dotProduct_direction_self d.isFrame _ (d.turnedField_ne_zero Q x)
  have hR : ∀ x, turnDepth Q + 1 - max 1 0 < d.exhaustion x - max 1 0 →
      defectTerm d.isFrame (direction d.isFrame (d.turnedField Q)) x = 0 :=
    fun x hx => d.defectTerm_turnedField_eq_zero Q (by linarith)
  obtain ⟨B₁, hB₁⟩ := d.exists_bound_frameDeriv_direction_of_eq hdu hu
  obtain ⟨B₂, hB₂⟩ := d.exists_bound_frameDeriv_direction_of_eq
    (fun x hx => d.direction_turnedField Q (show turnDepth Q + 1 < d.exhaustion x from hx))
    (d.isEndField_turnedField Q)
  have hcomap := d.comap_exhaustion_sub (max 1 0)
  obtain ⟨ε₀, hε₀, g, hg, hshift⟩ := exists_pieceParity_shift (d.isCylindricalEnd hdu)
    ⟨hu.contMDiff, hu.ne_zero⟩ hq hq1 (B := max B₁ B₂)
    (fun i x => (hB₁ x i).trans (le_max_left _ _)) (fun i x => (hB₂ x i).trans (le_max_right _ _))
    hD hR hs hρm hfm (by rw [hcomap]; exact hρl) (by rw [hcomap]; exact hfl)
    (d.isTurnedPiece_turnedConfiguration Q hdu)
  have h0 := (hshift 0 (by simpa using hε₀.le)
    (memLp_add_smul_tripleScale hD 0)).1 0 (left_mem_Icc.2 zero_le_one)
  have hsymm : ∀ a c, ⟪perturbedSegment hρm hfm hD 0 a, tripleIncl d.isFrame c⟫ =
      ⟪tripleIncl d.isFrame a, perturbedSegment hρm hfm hD 0 c⟫ := by
    have e : perturbedSegment hρm hfm (memLp_add_smul_tripleScale hD 0) 0 =
        perturbedSegment hρm hfm hD 0 := by
      rw [perturbedSegment_shift hρm hfm hD 0]
      simp [perturbedSegment]
    exact e ▸ h0.symm
  refine ⟨ε₀, _, g, hε₀, countable_setOf_not_injective_shift hρm hfm hD hsymm, hg,
    fun ε hε hεS hρ hfm' hA => ?_⟩
  obtain ⟨hgap, hpar⟩ := hshift ε hε hA
  refine ⟨hgap, not_not.1 hεS, ?_⟩
  rw [pieceSign, ← hpar, pieceParity_eq hρ hfm' hA]

end SeibergWitten.TorsionSide.TorusManifold.PreData

end
