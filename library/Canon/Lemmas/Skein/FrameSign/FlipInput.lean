/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.FrameSign.CrossingCutManifold
import Canon.Lemmas.Skein.Bridge.Norm
import Canon.Lemmas.Skein.StripSurgery

/-!
# The three links of a skein triple on one cut

The three links of a skein triple coincide outside a coordinate ball and are, inside it, the
standard crossing and its two smoothings.  This file reads all three on one decomposition of the
outside of the box of the crossing (`Skein.KauffmanSphere.IsCrossingCutM`): each link is swept
out by the bands which miss the box, the two strips of the cut between their ends, and its own
picture in the box.

## Main results

* `Skein.IsSkeinTriple.exists_isCrossingCutM`: the three links of a skein triple on one cut.
-/

open scoped Manifold ContDiff

open Set Function

noncomputable section

namespace Skein

open KauffmanSphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **The three links of a skein triple on one cut.**  For a skein triple `(L₊, L₀, L∞)` there
are an oriented coordinate ball `φ` and a decomposition of the outside of its box into bands
`bZ` which miss the box and two strips `Λ k` joining the faces of the box, such that each of the
three links is swept out by the bands `bZ`, the two strips between their ends and its own
picture in the box: the standard crossing for `L₊`, the standard `0`-smoothing for `L₀` and the
standard `∞`-smoothing for `L∞`. -/
theorem IsSkeinTriple.exists_isCrossingCutM [T2Space M] [FiniteDimensional ℝ E]
    {o : Manifold.Orientation I M} {Lp L0 Li : FramedLink I M} (h : IsSkeinTriple o Lp L0 Li) :
    ∃ (φ : E3 → M) (m : ℕ) (bZ : Fin m → ℝ × ℝ → M) (Λ : Fin 2 → ℝ × ℝ → M)
      (len lS lE : Fin 2 → ℝ) (dS dE : Fin 2 → Fin 4),
      IsOrientedBall o φ ∧ IsCrossingCutM I φ bZ Λ len lS lE dS dE ∧
      (Lp : Set M) = bandSet bZ ∪ (⋃ k, Λ k '' (Ioo 0 (len k) ×ˢ Icc (-1) 1)) ∪
        φ '' (crossingTangle ∩ crossBox) ∧
      (L0 : Set M) = bandSet bZ ∪ (⋃ k, Λ k '' (Ioo 0 (len k) ×ˢ Icc (-1) 1)) ∪
        φ '' (zeroSmoothing ∩ crossBox) ∧
      (Li : Set M) = bandSet bZ ∪ (⋃ k, Λ k '' (Ioo 0 (len k) ×ˢ Icc (-1) 1)) ∪
        φ '' (inftySmoothing ∩ crossBox) := by
  obtain ⟨φ, hφ, hL0, hLi, n, b, i₁, i₂, t₁, c₁, e₁, t₂, c₂, e₂, hb, hLp, hc₁, hc₂, he₁, he₂,
    hover, hunder, hinter, hside⟩ := h.exists_bands_same_side
  have hinj : InjOn φ standardBall := hφ.2.2
  obtain ⟨m, bZ, Λ, len, lS, lE, dS, dE, hcut, hset, -, -⟩ :=
    KauffmanSphere.exists_isCrossingCutM hb hφ.1.continuous hinj
      (fun p _ => StripSurgery.isInteriorPoint_of_isOrientedBall hφ p) hc₁ hc₂ he₁ he₂ hover
      hunder hinter fun _ => hside
  -- the bands, the strips and a picture in the box which is the flat cross outside the box
  have key : ∀ T : Set E3, (∀ p, p ∉ crossBox → (p ∈ T ↔ p ∈ flatCross)) →
      bandSet bZ ∪ (⋃ k, Λ k '' (Ioo 0 (len k) ×ˢ Icc (-1) 1)) ∪ φ '' (T ∩ crossBox) =
        (bandSet b \ φ '' standardBall) ∪ φ '' (T ∩ standardBall) := by
    intro T hTflat
    rw [← hset, ← sdiff_union_inter ((bandSet b \ φ '' crossBox) ∪ φ '' (T ∩ crossBox))
        (φ '' standardBall), refill_diff_image_standardBall,
      refill_inter_image_standardBall hinj hinter hTflat]
  refine ⟨φ, m, bZ, Λ, len, lS, lE, dS, dE, hφ, hcut, ?_, ?_, ?_⟩
  · rw [key crossingTangle fun _ => mem_crossingTangle_iff_of_notMem_crossBox, ← hinter,
      sdiff_union_inter, hLp]
  · rw [key zeroSmoothing fun _ => mem_zeroSmoothing_iff_of_notMem_crossBox, hL0, hLp]
  · rw [key inftySmoothing fun _ => mem_inftySmoothing_iff_of_notMem_crossBox, hLi, hLp]

end Skein
