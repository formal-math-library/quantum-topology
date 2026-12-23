/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.FrameSign.BoxPieces
import Canon.Lemmas.Skein.FrameSign.StrandValue
import Canon.Lemmas.Skein.FrameSign.FlipTable

/-!
# The sign of a strand closing a cut of a crossing

A cut of a crossing of a framed link in a parallelized manifold is closed up again, inside the
box of the crossing, by the two strands of the crossing.  Along such a strand the frames have
the sign of the frames of the flat band over the straight segment from the face through which
the strand enters the box to the opposite face (`Skein.FrameSign.StrandValue`), and this is the
product of the values of the potential of the flat bands at the centres of the two faces, in the
direction of the strand: the sign `Skein.FrameSign.Flip.closeVal` of a strip which makes no
turn.

## Main result

* `Skein.FrameSign.IsParallelization.seg_bandFrame_chartStripM_boxStrand_eq_closeVal`: the sign
  of the frames of a strand of the crossing closing a cut, in terms of the values of the
  potential at the faces of the box.
-/

open scoped Manifold ContDiff
open Matrix Set Real Function

noncomputable section

namespace Skein.FrameSign

open KauffmanSphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] {τ : TangentBundle J M → Fin 3 → ℝ} {φ : E3 → M}

/-- **The sign of a strand closing a cut.**  Let `φ` be a smooth map of `ℝ³` into a parallelized
manifold whose differential is injective on the standard ball.  The piece of a closed cut of a
crossing which is the strand of the crossing through the face `d`, seen through `φ` and run
through with a change of speed, has along its core the sign of a strip inside the box from the
face `d` to the opposite face which makes no turn: the product of the values of the potential of
the flat bands at the centres of the two faces, in the direction of the strand. -/
theorem IsParallelization.seg_bandFrame_chartStripM_boxStrand_eq_closeVal
    (hτ : IsParallelization J τ) (hφ : ContMDiff 𝓘(ℝ, E3) J ∞ φ)
    (hder : ∀ p ∈ standardBall, Injective (mfderiv 𝓘(ℝ, E3) J φ p)) (d : Fin 4) {θ : ℝ → ℝ}
    {l l' : ℝ} (hθ : IsSpeedChange θ l l') (hl : 0 < l) (hl' : 0 < l') :
    seg (fun x => bandFrame J τ
        (chartStripM φ (fun q : ℝ × ℝ => boxStrand d (strandShift q.1, q.2)) θ) (x, 0))
        0 (9 * (l + l') / 4) = Flip.closeVal (faceValue J τ φ) d (d + 2) := by
  rw [hτ.seg_bandFrame_chartStripM_boxStrand hφ hder d hθ hl hl']
  have hL : (0 : ℝ) ≤ 9 * (l + l') / 4 := by positivity
  have hc : ContinuousOn (fun x : ℝ => ((flatEnd (axis d) (-strandShift (θ x)) 0,
      (((d : ℕ) : ℝ) + 2) * (π / 2)) : E3 × ℝ)) (uIcc 0 (9 * (l + l') / 4)) := by
    have h1 : Continuous fun x : ℝ => strandShift (θ x) :=
      contDiff_strandShift.continuous.comp hθ.contDiff.continuous
    have h2 : Continuous fun x : ℝ => flatEnd (axis d) (-strandShift (θ x)) 0 := by
      unfold flatEnd
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact (h1.neg.mul continuous_const).sub continuous_const
      · exact (h1.neg.mul continuous_const).add continuous_const
      · exact continuous_const
    exact (h2.prodMk continuous_const).continuousOn
  have hm : ∀ x ∈ uIcc 0 (9 * (l + l') / 4),
      flatEnd (axis d) (-strandShift (θ x)) 0 ∈ standardBall := by
    intro x hx
    rw [uIcc_of_le hL] at hx
    have h1 : |θ x| ≤ 9 / 4 := abs_le.2 ((hθ.image_Icc hl hl').subset ⟨x, hx, rfl⟩)
    have h2 := abs_strandShift_le h1
    exact flatEnd_mem_standardBall d (by rw [abs_neg]; linarith) (by simp)
  have h := seg_planarFrame hτ hφ convex_standardBall zero_mem_standardBall hder hc hm
  have hq : ∀ d : Fin 4, Flip.quarterTurn d (d + 2) = 0 := by decide
  have h0 : strandShift (θ 0) = -(5 / 2) := by
    rw [hθ.apply_zero hl, strandShift_of_le (by norm_num)]
    norm_num
  have h1 : strandShift (θ (9 * (l + l') / 4)) = 5 / 2 := by
    rw [hθ.apply_length hl', strandShift_of_ge (by norm_num)]
    norm_num
  have hcast : ((((d.val : ℤ) + 2 : ℤ) : ℝ)) = ((d : ℕ) : ℝ) + 2 := by
    push_cast
    rfl
  rw [Flip.closeVal, hq d, add_zero, faceValue, faceValue, faceCentre, faceCentre, hcast,
    flatEnd_axis_add_two, neg_zero]
  simp only [planarFrame] at h
  rw [h, h0, h1, neg_neg]

end Skein.FrameSign
