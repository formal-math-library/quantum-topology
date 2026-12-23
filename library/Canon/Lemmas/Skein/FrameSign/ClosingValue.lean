/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.FrameSign.StrandFaceValue
import Canon.Lemmas.Skein.FrameSign.SmoothingFaceValue
import Canon.Lemmas.Skein.StripSurgery

/-!
# The closing strips of a cut crossing and their signs

A cut of a crossing of a family of bands in a parallelized three-manifold
(`Skein.KauffmanSphere.IsCrossingCutM`) is closed up, in the box of the crossing, by the two
strands of the crossing or by the two strips of one of its smoothings.  This file provides the
closing strips in one shape for the three closings: the pieces form a system of pieces which
continue each other, they sweep out the bands away from the crossing, the strips of the cut and
the picture in the box, and the sign of each closing strip is the product of the values of the
potential of the box at the two faces which it joins (`Skein.FrameSign.Flip.closeVal`).

## Main results

* `Skein.KauffmanSphere.IsCrossingCutM.exists_closing_crossing`: closing by the strands of the
  crossing, for a cut whose strips end opposite to the faces on which strips begin.
* `Skein.KauffmanSphere.exists_closing_smoothing`: closing by the strips of a smoothing, for the
  cuts whose strips end on faces paired by the smoothing with faces on which strips begin.
-/

open scoped Manifold ContDiff

open Set Function

noncomputable section

namespace Skein

namespace KauffmanSphere

open FrameSign

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] {τ : TangentBundle J M → Fin 3 → ℝ} {φ : E3 → M}
  {o : Manifold.Orientation J M}

/-- **The strands of the crossing close a cut.**  Let every strip of a cut of a crossing end on
the face of the box opposite to a face on which a strip begins.  Then there are two closing
strips which form, with the bands away from the crossing and the strips of the cut, a system of
pieces which continue each other; the pieces sweep out the bands away from the crossing, the
strips of the cut between their ends and the standard crossing in the box; and the sign of each
closing strip is the product of the values of the potential of the box at its two ends. -/
theorem IsCrossingCutM.exists_closing_crossing (hτ : IsParallelization J τ) {m : ℕ}
    {bZ : Fin m → ℝ × ℝ → M} {Λ : Fin 2 → ℝ × ℝ → M} {len lS lE : Fin 2 → ℝ}
    {dS dE : Fin 2 → Fin 4} (hcut : IsCrossingCutM J φ bZ Λ len lS lE dS dE)
    (hφ : IsOrientedBall o φ) (π : Equiv.Perm (Fin 2))
    (hπ : ∀ k, dS (π k) = Flip.crossPairing (dE k)) :
    ∃ (S : Fin 2 → ℝ × ℝ → M) (Lc : Fin 2 → ℝ),
      IsPieceSystem J (closingPiece bZ Λ S) (closingLength m len Lc) (closingPerm m π) ∧
      ⋃ p, closingPiece bZ Λ S p '' (Icc 0 (closingLength m len Lc p) ×ˢ Icc (-1) 1) =
        bandSet bZ ∪ (⋃ k, Λ k '' (Ioo 0 (len k) ×ˢ Icc (-1) 1)) ∪
          φ '' (crossingTangle ∩ crossBox) ∧
      ∀ k, seg (fun x => bandFrame J τ (S k) (x, 0)) 0 (Lc k) =
        Flip.closeVal (faceValue J τ φ) (dE k) (dS (π k)) := by
  have hder : ∀ p ∈ standardBall, Injective (mfderiv 𝓘(ℝ, E3) J φ p) :=
    fun p _ => (StripSurgery.bijective_mfderiv_of_isOrientedBall hφ p).1
  have hint : ∀ p ∈ standardBall, J.IsInteriorPoint (φ p) :=
    fun p _ => StripSurgery.isInteriorPoint_of_isOrientedBall hφ p
  have hex : ∀ k, ∃ θ : ℝ → ℝ, IsSpeedChange θ (lE k) (lS (π k)) := fun k => by
    obtain ⟨θ, h1, h2, h3, h4⟩ := exists_speedChange (hcut.lE_pos k) (hcut.lS_pos (π k))
    exact ⟨θ, ⟨h1, h2, h3, h4⟩⟩
  choose θ hθ using hex
  obtain ⟨hP, hU⟩ := hcut.closing_boxStrand hφ.1 hφ.2.2 hder hint π hπ hθ
  refine ⟨_, _, hP, hU, fun k => ?_⟩
  rw [hπ k]
  exact hτ.seg_bandFrame_chartStripM_boxStrand_eq_closeVal hφ.1 hder (dE k) (hθ k)
    (hcut.lE_pos k) (hcut.lS_pos (π k))

/-- **The strips of a smoothing close a cut.**  For each of the two smoothings there is a
pairing `μ` of the four faces of the box, each face being paired with a neighbour, such that for
every cut of the crossing whose strips end on faces paired with the faces on which strips begin
there are two closing strips which form, with the bands away from the crossing and the strips of
the cut, a system of pieces which continue each other; the pieces sweep out the bands away from
the crossing, the strips of the cut between their ends and the smoothing in the box; and the
sign of each closing strip is the product of the values of the potential of the box at its two
ends. -/
theorem exists_closing_smoothing (hτ : IsParallelization J τ) (hφ : IsOrientedBall o φ)
    {T C : Set E3}
    (hT : (T = zeroSmoothing ∧ C = zeroArcs) ∨ (T = inftySmoothing ∧ C = inftyArcs)) :
    ∃ μ : Fin 4 → Fin 4, (∀ d, μ (μ d) = d) ∧ (∀ d, μ d = d + 1 ∨ μ d = d + 3) ∧
      ∀ {m : ℕ} {bZ : Fin m → ℝ × ℝ → M} {Λ : Fin 2 → ℝ × ℝ → M} {len lS lE : Fin 2 → ℝ}
        {dS dE : Fin 2 → Fin 4}, IsCrossingCutM J φ bZ Λ len lS lE dS dE →
        ∀ π : Equiv.Perm (Fin 2), (∀ k, dS (π k) = μ (dE k)) →
        ∃ (S : Fin 2 → ℝ × ℝ → M) (Lc : Fin 2 → ℝ),
          IsPieceSystem J (closingPiece bZ Λ S) (closingLength m len Lc) (closingPerm m π) ∧
          ⋃ p, closingPiece bZ Λ S p '' (Icc 0 (closingLength m len Lc p) ×ˢ Icc (-1) 1) =
            bandSet bZ ∪ (⋃ k, Λ k '' (Ioo 0 (len k) ×ˢ Icc (-1) 1)) ∪ φ '' (T ∩ crossBox) ∧
          ∀ k, seg (fun x => bandFrame J τ (S k) (x, 0)) 0 (Lc k) =
            Flip.closeVal (faceValue J τ φ) (dE k) (dS (π k)) := by
  have hder : ∀ p ∈ standardBall, Injective (mfderiv 𝓘(ℝ, E3) J φ p) :=
    fun p _ => (StripSurgery.bijective_mfderiv_of_isOrientedBall hφ p).1
  have hint : ∀ p ∈ standardBall, J.IsInteriorPoint (φ p) :=
    fun p _ => StripSurgery.isInteriorPoint_of_isOrientedBall hφ p
  obtain ⟨μ, hμμ, hμ, hpair⟩ := exists_pairing_of_smoothing hT
  refine ⟨μ, hμμ, hμ, fun {m bZ Λ len lS lE dS dE} hcut π hπ => ?_⟩
  have hex : ∀ k, ∃ θ : ℝ → ℝ, IsSpeedChange θ (lE k) (lS (π k)) := fun k => by
    obtain ⟨θ, h1, h2, h3, h4⟩ := exists_speedChange (hcut.lE_pos k) (hcut.lS_pos (π k))
    exact ⟨θ, ⟨h1, h2, h3, h4⟩⟩
  choose θ hθ using hex
  obtain ⟨hP, hU⟩ := hcut.closing_smoothing hφ.1 hφ.2.2 hder hint π hμ hpair hπ hθ
  refine ⟨_, _, hP, hU, fun k => ?_⟩
  exact hτ.seg_bandFrame_chartStripM_smoothingStrip_eq_closeVal hφ.1 hder
    (by rw [hπ k]; exact hμ _) (hθ k) (hcut.lE_pos k) (hcut.lS_pos (π k))

end KauffmanSphere

end Skein
