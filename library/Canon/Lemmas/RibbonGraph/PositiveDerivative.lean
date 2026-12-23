/-
Maps of space that preserve its orientation.
-/
import Canon.Lemmas.RibbonGraph.SpaceDrawing

/-!
# Maps of space that preserve its orientation
-/

open Set Metric
open scoped ContDiff Manifold Topology

noncomputable section

namespace RibbonGraphB

/-- A map of space that preserves the orientation of space at a point has there a derivative of
positive determinant. -/
theorem det3_fderiv_pos_of_preservesAt_space {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {q : ℝ × ℝ × ℝ}
    (h : spaceManifoldOrientation.PreservesAt spaceManifoldOrientation f q) :
    0 < det3 (fderiv ℝ f q (1, 0, 0)) (fderiv ℝ f q (0, 1, 0)) (fderiv ℝ f q (0, 0, 1)) := by
  rcases lt_trichotomy
    (det3 (fderiv ℝ f q (1, 0, 0)) (fderiv ℝ f q (0, 1, 0)) (fderiv ℝ f q (0, 0, 1))) 0 with
    hlt | heq | hgt
  · exact absurd h (not_preservesAt_space_of_det3_neg hlt)
  · exfalso
    obtain ⟨A, hA, -⟩ := h
    have hsurj : Function.Surjective (fderiv ℝ f q) := by
      intro v
      obtain ⟨x, hx⟩ := A.surjective v
      refine ⟨x, ?_⟩
      have h1 := hA x
      rw [mfderiv_eq_fderiv] at h1
      exact h1.symm.trans hx
    obtain ⟨x, hx⟩ := hsurj (1, 0, 0)
    obtain ⟨y, hy⟩ := hsurj (0, 1, 0)
    obtain ⟨z, hz⟩ := hsurj (0, 0, 1)
    have h2 := det3_map (fderiv ℝ f q) x y z
    rw [hx, hy, hz, heq] at h2
    simp [det3] at h2
  · exact hgt

end RibbonGraphB
