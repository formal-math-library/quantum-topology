/-
Whitney rectangles: the published notion and that of the proofs agree.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.OrbitShift
import Canon.Lemmas.FloerAnalysis.TRI.RectangleEnds
import Canon.Lemmas.FloerAnalysis.TRI.RectangleOfStrip
import Canon.Published5.HolomorphicRectangle

/-!
# Whitney rectangles

The published Whitney rectangles of height `h` are the rectangles of the proofs whose left vertices
have the heights `0` and `tanh (π h)`.

## Main results

* `Links5.isWhitneyRectangle_iff`: the same rectangles.
-/

open Complex Metric Set FloerAnalysis HeegaardFloer
open scoped Real

noncomputable section

namespace Links5

/-- The fourth vertex is the point of the left side at the height `h`. -/
theorem fourthVertex_eq (h : ℝ) : Published5.fourthVertex h = (heightPoint h : ℂ) := by
  rw [Published5.fourthVertex, FloerAnalysis.Orientation.stripPoint_eq_stripMap]
  simp [heightPoint]

/-- The point of the left side at the height `h` is on the circle, on its left half, and has the
imaginary part `tanh (π h)`. -/
theorem heightPoint_spec (h : ℝ) : ‖(heightPoint h : ℂ)‖ = 1 ∧ (heightPoint h : ℂ).re < 0 ∧
    (heightPoint h : ℂ).im = Real.tanh (π * h) :=
  ⟨norm_stripMap_of_re_eq_zero (by simp), re_stripMap_neg_of_re_eq_zero (by simp),
    im_stripMap_mul_I h⟩

/-- A point of the left half of the circle is determined by its imaginary part. -/
theorem eq_of_im_eq {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hzr : z.re ≤ 0) (hwr : w.re ≤ 0)
    (h : z.im = w.im) : z = w := by
  refine Complex.ext ?_ h
  have h1 : z.re * z.re + z.im * z.im = w.re * w.re + w.im * w.im := by
    rw [← normSq_apply, ← normSq_apply, normSq_eq_norm_sq, normSq_eq_norm_sq, hz, hw]
  rw [h] at h1
  rcases mul_self_eq_mul_self_iff.1 (add_right_cancel h1) with h2 | h2
  · exact h2
  · linarith

variable {X : Type*} [TopologicalSpace X] {Ta Tb Tc Td : Set X} {x y z v : X}

/-- **The published Whitney rectangles are those of the proofs.** -/
theorem isWhitneyRectangle_iff {h : ℝ} {u : C(closedBall (0 : ℂ) 1, X)} :
    Published5.IsWhitneyRectangle h Ta Tb Tc Td x y z v u ↔
      0 < h ∧ BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h)) Ta Tb Tc Td x y z v) u := by
  obtain ⟨hn, hr, hi⟩ := heightPoint_spec h
  rw [Published5.IsWhitneyRectangle, fourthVertex_eq, hi]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨⟨h₁, h₂, h₃, h₄⟩, h₅, h₆⟩ ζ hζ
    refine ⟨h₁ ζ, fun hre him => h₂ ζ ?_, fun hre him => h₃ ζ ?_, h₄ ζ, h₅ ζ hζ,
      fun hre => (h₆ ζ hζ hre).1, fun hre => (h₆ ζ hζ hre).2.1, fun hre => (h₆ ζ hζ hre).2.2⟩
    · exact eq_of_im_eq hζ (by simp) hre (by simp) (by simpa using him)
    · exact eq_of_im_eq hζ hn hre hr.le (him.trans hi.symm)
  · intro H
    refine ⟨⟨fun ζ hζ => (H ζ (by simp [hζ])).1 hζ, fun ζ hζ => ?_, fun ζ hζ => ?_,
      fun ζ hζ => (H ζ (by simp [hζ])).2.2.2.1 hζ⟩, fun ζ hζ => (H ζ hζ).2.2.2.2.1,
      fun ζ hζ hre => ⟨(H ζ hζ).2.2.2.2.2.1 hre, (H ζ hζ).2.2.2.2.2.2.1 hre,
        (H ζ hζ).2.2.2.2.2.2.2 hre⟩⟩
    · exact (H ζ (by simp [hζ])).2.1 (by simp [hζ]) (by simp [hζ])
    · exact (H ζ (by rw [hζ, hn])).2.2.1 (by rw [hζ]; exact hr.le) (by rw [hζ, hi])

end Links5

end
