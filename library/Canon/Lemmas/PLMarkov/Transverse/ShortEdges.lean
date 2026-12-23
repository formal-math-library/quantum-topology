/-
The transverse Markov theorem for polygonal links: short edges.
-/
import Canon.Lemmas.PLMarkov.Transverse.Steps

/-!
# Links with short edges

If the edges of a transverse link are short compared with their mutual distances, then an edge
that shades another is nearer to the axis, so the negative edges can be ranked by their distance
from the axis.

* `PolyLink.ShortEdges.acyclic`: a transverse link with short edges is acyclic.
-/

open Set Knot

namespace PolyLink

variable {n : ℕ}

/-- The distance from the axis changes at most as fast as the point. -/
private theorem abs_norm_sub_axisPt (p q : R3) :
    |‖p - axisPt (p 2)‖ - ‖q - axisPt (q 2)‖| ≤ dist p q := by
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [dist_eq_norm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  simp only [Fin.sum_univ_three, PiLp.sub_apply, axisPt_zero, axisPt_one, axisPt_two,
    Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (p 2 - q 2)]

/-- A point that coincides radially with `p` is nearer to the axis by their distance. -/
private theorem norm_sub_axisPt_of_coincides {p x : R3} {σ : ℝ} (hσ : σ ∈ Ico (0 : ℝ) 1)
    (h : Coincides p x σ) :
    ‖x - axisPt (x 2)‖ + dist x p = ‖p - axisPt (p 2)‖ := by
  obtain ⟨h2, h0, h1⟩ := h
  have e1 : x - axisPt (x 2) = σ • (p - axisPt (p 2)) := ext3 (by simp [h0]) (by simp [h1])
    (by simp)
  have e2 : x - p = (σ - 1) • (p - axisPt (p 2)) :=
    ext3 (by simp [h0]; ring) (by simp [h1]; ring) (by simp [h2])
  rw [dist_eq_norm, e1, e2, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hσ.1, abs_of_nonpos (by linarith [hσ.2])]
  ring

/-- A point of a segment is no farther from an end than the other end. -/
private theorem dist_le_of_mem_segment {A B x : R3} (hx : x ∈ segment ℝ A B) :
    dist A x ≤ dist A B := by
  have := segment_subset_closedBall_left A B hx
  rwa [Metric.mem_closedBall, dist_comm] at this

/-- **A transverse link with short edges is acyclic.** -/
theorem ShortEdges.acyclic {Q : PolyLink n} (hT : Q.Transverse) (h : Q.ShortEdges) :
    Q.Acyclic := by
  refine ⟨fun e => ‖e.1 - axisPt (e.1 2)‖, fun U hU V hV hVU => ?_⟩
  have hzU := hT.height_lt hU
  have hzV := hT.height_lt hV
  have hne : U ≠ V := by
    rintro rfl
    exact not_shades_self hU.2.ne hzU hVU
  rcases h U hU.1 V hV.1 hne hU.2.le hV.2.le with h1 | h1 | h1 | h1 | h1
  · exact absurd hVU (not_shades_of_below hU.2.ne hzU hzV (Or.inl h1))
  · exact absurd hVU (not_shades_of_above hU.2.ne hzU hzV (Or.inl h1))
  · exact absurd hVU (not_shades_of_below hU.2.ne hzU hzV (Or.inr h1))
  · exact absurd hVU (not_shades_of_above hU.2.ne hzU hzV (Or.inr h1))
  obtain ⟨t, ht, σ, hσ, x, hx, hco⟩ := hVU
  have hp : (AffineMap.lineMap U.1 U.2 t : R3) ∈ segment ℝ U.1 U.2 :=
    lineMap_mem_segment ℝ _ _ ht
  have e := norm_sub_axisPt_of_coincides hσ hco
  have d1 := h1 _ hp _ hx
  rw [dist_comm (AffineMap.lineMap U.1 U.2 t : R3)] at d1
  have a1 := abs_le.1 (abs_norm_sub_axisPt V.1 x)
  have a2 := abs_le.1 (abs_norm_sub_axisPt U.1 (AffineMap.lineMap U.1 U.2 t))
  have b1 := dist_le_of_mem_segment hx
  have b2 := dist_le_of_mem_segment hp
  simp only
  linarith [a1.2, a2.1]

end PolyLink
