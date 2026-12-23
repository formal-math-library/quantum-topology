/-
The standard doubly pointed Heegaard diagram of genus one and the round unknot through the
Clifford torus.
-/
import Canon.Lemmas.Knot.CliffordUnknot
import Canon.Lemmas.Manifold3.HeegaardCode
import Canon.Lemmas.Manifold3.PointedCliffordSphere
import Canon.Lemmas.Manifold3.PushedArc

/-!
# The standard doubly pointed diagram of the unknot

On the Clifford torus of the three-sphere the circles `u ↦ (u / √2, -1 / √2)` and
`u ↦ (-1 / √2, u / √2)` form the standard Heegaard diagram of genus one.  With the two
basepoints `w = (1 / √2, -i / √2)` and `z = (i / √2, 1 / √2)` it is compatible with the unknot
`Knot.cliffordUnknot`, a round circle which crosses the torus in these two points.

## Main results

* `Manifold3.isKnotDiagram_cliffordUnknot`: the standard diagram of genus one with the
  basepoints `w` and `z` is compatible with this knot.
* `Manifold3.not_isKnotDiagram_cliffordUnknot_swap`: with the two basepoints exchanged it is
  not: the knot would have to pass from the upper to the lower handlebody at `w`.
-/

open Real Metric Set Knot
open scoped Manifold ContDiff

namespace Manifold3

/-- **The standard doubly pointed Heegaard diagram of genus one is compatible with the unknot.**
On the Clifford torus of the three-sphere, with the lower circle `u ↦ (u / √2, -1 / √2)`, the
upper circle `u ↦ (-1 / √2, u / √2)` and the basepoints `w = (1 / √2, -i / √2)` and
`z = (i / √2, 1 / √2)`, the diagram is compatible with the knot `cliffordUnknot`: the knot runs
from `z` to `w` inside the handlebody where the second coordinate is the larger one, and back
inside the other handlebody. -/
theorem isKnotDiagram_cliffordUnknot
    {α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hα : ∀ i u, (α i u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0])
    (hβ : ∀ j u, (β j u : EuclideanSpace ℝ (Fin 4)) =
      !₂[-1 / √2, 0, (u : ℂ).re / √2, (u : ℂ).im / √2])
    {w z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hw : (w : EuclideanSpace ℝ (Fin 4)) = !₂[1 / √2, 0, 0, -1 / √2])
    (hz : (z : EuclideanSpace ℝ (Fin 4)) = !₂[0, 1 / √2, 1 / √2, 0]) :
    IsKnotDiagram 1 1
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
      α β ![w] ![z] cliffordUnknot := by
  have hπ := pi_pos
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have hinv : (0 : ℝ) < 1 / √2 := by positivity
  have hneg : -1 / √2 < (0 : ℝ) := by
    rw [neg_div]
    linarith
  have hw0 : (w : EuclideanSpace ℝ (Fin 4)) 0 = 1 / √2 := by rw [hw]; rfl
  have hw1 : (w : EuclideanSpace ℝ (Fin 4)) 1 = 0 := by rw [hw]; rfl
  have hw2 : (w : EuclideanSpace ℝ (Fin 4)) 2 = 0 := by rw [hw]; rfl
  have hw3 : (w : EuclideanSpace ℝ (Fin 4)) 3 = -1 / √2 := by rw [hw]; rfl
  have hz0 : (z : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by rw [hz]; rfl
  have hz1 : (z : EuclideanSpace ℝ (Fin 4)) 1 = 1 / √2 := by rw [hz]; rfl
  have hz2 : (z : EuclideanSpace ℝ (Fin 4)) 2 = 1 / √2 := by rw [hz]; rfl
  have hz3 : (z : EuclideanSpace ℝ (Fin 4)) 3 = 0 := by rw [hz]; rfl
  have hα2 : ∀ i u, (α i u : EuclideanSpace ℝ (Fin 4)) 2 = -1 / √2 := fun i u => by
    rw [hα]; rfl
  have hα3 : ∀ i u, (α i u : EuclideanSpace ℝ (Fin 4)) 3 = 0 := fun i u => by rw [hα]; rfl
  have hβ0 : ∀ j u, (β j u : EuclideanSpace ℝ (Fin 4)) 0 = -1 / √2 := fun j u => by
    rw [hβ]; rfl
  have hzero : cliffordUnknot 0 0 = z :=
    Subtype.ext (by rw [coe_cliffordUnknot, hz, cliffordCircle_zero])
  have hpi : cliffordUnknot 0 π = w :=
    Subtype.ext (by rw [coe_cliffordUnknot, hw, cliffordCircle_pi])
  refine isKnotDiagram_one_of_isPushedArc
    (isHeegaardCode_clifford_exp_pi hα hβ (X := Fin 1)).1
    (exists_isCrossingChart_clifford_sphere hα hβ) ?_ ?_ ?_ hπ (by linarith) hzero hpi ?_ ?_
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [mem_ofPred_eq, hw0, hw1, hw2, hw3]
      apply le_of_eq
      ring
    · rw [mem_ofPred_eq, hw0, hw1, hw2, hw3]
      apply le_of_eq
      ring
    · rintro (h | h)
      · obtain ⟨i, u, hu⟩ := mem_iUnion.1 h
        have h3 := hα3 i u
        rw [hu, hw3] at h3
        linarith
      · obtain ⟨j, u, hu⟩ := mem_iUnion.1 h
        have h0 := hβ0 j u
        rw [hu, hw0] at h0
        linarith
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [mem_ofPred_eq, hz0, hz1, hz2, hz3]
      apply le_of_eq
      ring
    · rw [mem_ofPred_eq, hz0, hz1, hz2, hz3]
      apply le_of_eq
      ring
    · rintro (h | h)
      · obtain ⟨i, u, hu⟩ := mem_iUnion.1 h
        have h2 := hα2 i u
        rw [hu, hz2] at h2
        linarith
      · obtain ⟨j, u, hu⟩ := mem_iUnion.1 h
        have h0 := hβ0 j u
        rw [hu, hz0] at h0
        linarith
  · intro h
    have h0 := hw0
    rw [h, hz0] at h0
    linarith
  · refine ⟨cliffordHalfDisc 1, (continuous_cliffordHalfDisc 1).continuousOn,
      (injective_cliffordHalfDisc one_ne_zero).injOn, ?_, fun u hu => ?_,
      cliffordHalfDisc_one_neg_one.trans hzero, cliffordHalfDisc_one_one.trans hpi,
      cliffordHalfDisc_one_image, fun u hu him h => ?_⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact cliffordHalfDisc_one_mem_fst_le hu.2
    · exact cliffordHalfDisc_one_mem_snd_le_iff hu.2
    · obtain ⟨i, u', hu'⟩ := mem_iUnion.1 h
      have h2 := hα2 i u'
      rw [hu'] at h2
      have h3 := cliffordHalfDisc_one_apply_two_nonneg hu.1 him
      linarith
  · refine ⟨cliffordHalfDisc (-1), (continuous_cliffordHalfDisc (-1)).continuousOn,
      (injective_cliffordHalfDisc (neg_ne_zero.2 one_ne_zero)).injOn, ?_, fun u hu => ?_,
      cliffordHalfDisc_neg_one_neg_one.trans hpi, cliffordHalfDisc_neg_one_one.trans hzero,
      cliffordHalfDisc_neg_one_image, fun u hu him h => ?_⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact cliffordHalfDisc_neg_one_mem_snd_le hu.2
    · exact cliffordHalfDisc_neg_one_mem_fst_le_iff hu.2
    · obtain ⟨j, u', hu'⟩ := mem_iUnion.1 h
      have h0 := hβ0 j u'
      rw [hu'] at h0
      have h3 := cliffordHalfDisc_neg_one_apply_zero_nonneg hu.1 him
      linarith

/-- **The basepoints cannot be exchanged.**  The standard diagram of genus one with the
basepoints `w = (1 / √2, -i / √2)` and `z = (i / √2, 1 / √2)` exchanged is not compatible with
the knot `cliffordUnknot`: right after passing through `w` the knot lies in the upper
handlebody, while it would have to pass from the upper to the lower handlebody there. -/
theorem not_isKnotDiagram_cliffordUnknot_swap
    {α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {w z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hw : (w : EuclideanSpace ℝ (Fin 4)) = !₂[1 / √2, 0, 0, -1 / √2]) :
    ¬ IsKnotDiagram 1 1
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
      α β ![z] ![w] cliffordUnknot := by
  have hπ := pi_pos
  intro h
  obtain ⟨s, t, ε, hε, -, hKt, hu⟩ := h.crosses 0
  have htw : cliffordCircle t = cliffordCircle π := by
    have h2 := congrArg Subtype.val hKt
    rw [coe_cliffordUnknot, Matrix.cons_val_fin_one, hw, ← cliffordCircle_pi] at h2
    exact h2
  obtain ⟨k, hk⟩ := cliffordCircle_eq_iff htw
  have hδ1 : 0 < min ε π / 2 := by positivity
  have hδ2 : min ε π / 2 < π := by linarith [min_le_right ε π]
  have hδ3 : min ε π / 2 < ε := by linarith [min_le_left ε π]
  refine (hu (min ε π / 2) ⟨hδ1, hδ3⟩).2.2.2 ?_
  rw [mem_ofPred_eq, coe_cliffordUnknot]
  have hsin : sin (t + min ε π / 2) = -sin (min ε π / 2) := by
    have h3 : t + min ε π / 2 = min ε π / 2 + π + k * (2 * π) := by linarith
    rw [h3, sin_add_int_mul_two_pi, sin_add_pi]
  have h5 : 0 < sin (min ε π / 2) := sin_pos_of_pos_of_lt_pi hδ1 hδ2
  have h6 := cliffordCircle_sq_sub (t + min ε π / 2)
  linarith

end Manifold3
