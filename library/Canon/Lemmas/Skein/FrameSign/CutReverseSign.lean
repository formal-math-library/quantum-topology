/-
The sign of the reversed strip of a cut of a crossing.
-/
import Canon.Lemmas.Skein.CrossingChange
import Canon.Lemmas.Skein.FrameSign.BoxPieces
import Canon.Lemmas.Skein.FrameSign.CutEnds
import Canon.Lemmas.Skein.FrameSign.Reverse

/-!
# The reversed strip of a cut

In the reversed cut of a crossing (`Skein.KauffmanSphere.IsCrossingCutM.reverse`) the second
strip is run backwards and turned over.  The sign of its curve of frames is the sign of the
curve of frames of the strip itself, times the signs of the half turns of its frames at its two
ends (`Skein.FrameSign.seg_bandFrame_reverse`).  At its ends the strip is a flat band through the
centre of a face of the box of the crossing, so these two signs are given by the potential of the
flat bands (`Skein.FrameSign.boxPotential`) at the two faces.

## Main results

* `Skein.KauffmanSphere.IsCrossingCutM.seg_rot_bandFrame_start`,
  `Skein.KauffmanSphere.IsCrossingCutM.seg_rot_bandFrame_finish`: the signs of the half turns of
  the frames of a strip of a cut at its beginning and at its end.
* `Skein.KauffmanSphere.IsCrossingCutM.seg_bandFrame_reverse_boxPotential`: the sign of the
  curve of frames of the second strip run backwards and turned over.
* `Skein.KauffmanSphere.IsCrossingCutM.seg_bandFrame_reverse`: the same sign, with the four
  factors written as the values `Skein.FrameSign.faceValue` at the faces of the box.
-/

open Set Function

open scoped Manifold ContDiff

noncomputable section

namespace Skein

namespace KauffmanSphere

open FrameSign

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] {τ : TangentBundle J M → Fin 3 → ℝ} {φ : E3 → M} {m : ℕ}
  {bZ : Fin m → ℝ × ℝ → M} {Λ : Fin 2 → ℝ × ℝ → M} {len lS lE : Fin 2 → ℝ}
  {dS dE : Fin 2 → Fin 4} {o : Manifold.Orientation J M}

/-- The sign of the half turn of the frame of a strip of a cut at its beginning: the product of
the values of the potential of the flat bands at the centre of the face of the box on which the
strip begins, for the direction of the strip and for the opposite direction. -/
theorem IsCrossingCutM.seg_rot_bandFrame_start
    (hcut : IsCrossingCutM J φ bZ Λ len lS lE dS dE) (hτ : IsParallelization J τ)
    (hφ : IsOrientedBall o φ) (k : Fin 2) :
    seg (rot (bandFrame J τ (Λ k) (0, 0)) 0 1 (by decide)) 0 Real.pi =
      boxPotential J τ φ (flatEnd (axis (dS k)) (5 / 2) 0, ((dS k : ℕ) : ℝ) * (Real.pi / 2)) *
        boxPotential J τ φ
          (flatEnd (axis (dS k)) (5 / 2) 0, ((dS k : ℕ) : ℝ) * (Real.pi / 2) + Real.pi) := by
  rw [hcut.bandFrame_start hτ k (hφ.1.mdifferentiableAt (by simp))]
  exact seg_rot_planarFrame hτ hφ.1 convex_univ (mem_univ _)
    (fun p _ => (hφ.bijective_mfderiv p).1) (mem_univ _) _

/-- The sign of the half turn of the frame of a strip of a cut at its end: the product of the
values of the potential of the flat bands at the centre of the face of the box on which the
strip ends, for the direction of the strip and for the opposite direction. -/
theorem IsCrossingCutM.seg_rot_bandFrame_finish
    (hcut : IsCrossingCutM J φ bZ Λ len lS lE dS dE) (hτ : IsParallelization J τ)
    (hφ : IsOrientedBall o φ) (k : Fin 2) :
    seg (rot (bandFrame J τ (Λ k) (len k, 0)) 0 1 (by decide)) 0 Real.pi =
      boxPotential J τ φ
          (flatEnd (axis (dE k)) (5 / 2) 0, (((dE k : ℕ) : ℝ) + 2) * (Real.pi / 2)) *
        boxPotential J τ φ
          (flatEnd (axis (dE k)) (5 / 2) 0,
            (((dE k : ℕ) : ℝ) + 2) * (Real.pi / 2) + Real.pi) := by
  rw [hcut.bandFrame_finish hτ k (hφ.1.mdifferentiableAt (by simp))]
  exact seg_rot_planarFrame hτ hφ.1 convex_univ (mem_univ _)
    (fun p _ => (hφ.bijective_mfderiv p).1) (mem_univ _) _

/-- **The reversed strip of a cut.**  The sign of the curve of frames of the second strip of a
cut, run backwards and turned over, is the sign of the curve of frames of the strip, times the
values of the potential of the flat bands at the face of the box on which the strip begins and
at the face on which it ends, each for the direction of the strip and for the opposite
direction. -/
theorem IsCrossingCutM.seg_bandFrame_reverse_boxPotential
    (hcut : IsCrossingCutM J φ bZ Λ len lS lE dS dE) (hτ : IsParallelization J τ)
    (hφ : IsOrientedBall o φ) :
    seg (fun x => bandFrame J τ (fun q : ℝ × ℝ => Λ 1 (len 1 - q.1, -q.2)) (x, 0)) 0 (len 1) =
      seg (fun x => bandFrame J τ (Λ 1) (x, 0)) 0 (len 1) *
        (boxPotential J τ φ
            (flatEnd (axis (dS 1)) (5 / 2) 0, ((dS 1 : ℕ) : ℝ) * (Real.pi / 2)) *
          boxPotential J τ φ
            (flatEnd (axis (dS 1)) (5 / 2) 0, ((dS 1 : ℕ) : ℝ) * (Real.pi / 2) + Real.pi)) *
        (boxPotential J τ φ
            (flatEnd (axis (dE 1)) (5 / 2) 0, (((dE 1 : ℕ) : ℝ) + 2) * (Real.pi / 2)) *
          boxPotential J τ φ
            (flatEnd (axis (dE 1)) (5 / 2) 0,
              (((dE 1 : ℕ) : ℝ) + 2) * (Real.pi / 2) + Real.pi)) := by
  rw [← hcut.seg_rot_bandFrame_start hτ hφ 1, ← hcut.seg_rot_bandFrame_finish hτ hφ 1]
  refine FrameSign.seg_bandFrame_reverse hτ (hcut.contMDiff 1) fun x hx => ?_
  rw [uIcc_of_le (hcut.len_pos 1).le] at hx
  exact hcut.injective_mfderiv 1 x 0 hx.1 hx.2 (by simp)

/-- **The reversed strip of a cut, by the values at the faces.**  The sign of the curve of frames
of the second strip of a cut, run backwards and turned over, is the sign of the curve of frames
of the strip, times the values of the flat bands at the face of the box on which the strip
begins, for the directions at `d` and `d + 2` quarter turns, and at the face on which it ends,
for the directions at `d' + 2` and `d' + 4` quarter turns, `d` and `d'` being the numbers of the
two faces. -/
theorem IsCrossingCutM.seg_bandFrame_reverse (hτ : IsParallelization J τ)
    (hcut : IsCrossingCutM J φ bZ Λ len lS lE dS dE) (hφ : IsOrientedBall o φ) :
    seg (fun x => bandFrame J τ (fun q : ℝ × ℝ => Λ 1 (len 1 - q.1, -q.2)) (x, 0)) 0 (len 1) =
      seg (fun x => bandFrame J τ (Λ 1) (x, 0)) 0 (len 1) *
        (faceValue J τ φ (dS 1) ((dS 1).val : ℤ) * faceValue J τ φ (dS 1) ((dS 1).val + 2)) *
        (faceValue J τ φ (dE 1) ((dE 1).val + 2) * faceValue J τ φ (dE 1) ((dE 1).val + 4)) := by
  have e1 : (((dS 1).val : ℤ) : ℝ) * (Real.pi / 2) = ((dS 1 : ℕ) : ℝ) * (Real.pi / 2) := by
    push_cast
    rfl
  have e2 : ((((dS 1).val : ℤ) + 2 : ℤ) : ℝ) * (Real.pi / 2) =
      ((dS 1 : ℕ) : ℝ) * (Real.pi / 2) + Real.pi := by
    push_cast
    ring
  have e3 : ((((dE 1).val : ℤ) + 2 : ℤ) : ℝ) * (Real.pi / 2) =
      (((dE 1 : ℕ) : ℝ) + 2) * (Real.pi / 2) := by
    push_cast
    rfl
  have e4 : ((((dE 1).val : ℤ) + 4 : ℤ) : ℝ) * (Real.pi / 2) =
      (((dE 1 : ℕ) : ℝ) + 2) * (Real.pi / 2) + Real.pi := by
    push_cast
    ring
  unfold faceValue faceCentre
  rw [e1, e2, e3, e4]
  exact hcut.seg_bandFrame_reverse_boxPotential hτ hφ

end KauffmanSphere

end Skein
