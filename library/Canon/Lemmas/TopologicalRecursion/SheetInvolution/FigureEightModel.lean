/-
The curve of the figure-eight knot as a smooth model of its equation.
-/
import Canon.Lemmas.TopologicalRecursion.SheetInvolution.FigureEightRoot

/-!
# The curve of the figure-eight knot

The geometric component of the A-polynomial of the figure-eight knot is one of the elliptic curves
of p.45 of Borot and Eynard, so that
`TopologicalRecursion.PalindromicCurve.isRamifiedRoot_iff_constants` applies to it.

## Main result

* `FurtherTheory.FigureEightCurve.isModel`
-/

open Set Published2.Hyperelliptic Polynomial Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

namespace FurtherTheory.FigureEightCurve

/-- The points of the first piece that lie in the second one. -/
theorem mem_piece_true_iff {r : Surface} (hr : r ∈ piece false) :
    r ∈ piece true ↔ meridianSq r ≠ 0 := by
  obtain ⟨c, hc, rfl⟩ := exists_point hr
  rw [meridianSq_point]
  refine ⟨fun h h0 => h ?_, fun h0 => ?_⟩
  · rw [pieceMap, cond_true, proj_flip, proj_point, h0, sphereInv_zero]
  · change proj (flip (point c hc)) ≠ ∞
    rw [flip_point h0]
    exact OnePoint.coe_ne_infty _

/-- **The curve of the figure-eight knot** is the elliptic curve
`y² = (x² + x + 1) (x² - 3 x + 1)` with `x = m²`. -/
theorem isModel : IsModel (⟨curve, separable_curve, Or.inr natDegree_curve⟩ : Equation 1)
    (piece false) (piece true) meridianSq (fun r => (coords false r).2)
    (fun r => (coords true r).1) fun r => -(coords true r).2 := by
  have h1 : curve.reflect (2 * 1 + 2) = curve := by
    have h := reverse_curve
    rwa [reverse, natDegree_curve] at h
  have h2 (f : Surface → ℂ) {r : Surface}
      (h : AnalyticAt ℂ (fun z => f ((chartAt ℂ r).symm z)) (chartAt ℂ r r)) :
      MDifferentiableWithinAt 𝓘(ℂ) 𝓘(ℂ) f (piece true) r :=
    (mdifferentiableAt_of_mem_atlas (chart_mem_atlas ℂ r) (mem_chart_source ℂ r)
      h.differentiableAt).mdifferentiableWithinAt
  refine ⟨isAffinePiece, ?_, ?_, fun r => mem_piece_true_iff, fun r hr => ?_⟩
  · change IsAffinePiece (curvePolynomial (curve.reflect (2 * 1 + 2))) _ _ _
    rw [h1]
    refine isAffinePiece_curvePolynomial_iff.2 ⟨separable_curve, isOpen_piece true,
      fun r hr => h2 (fun r => (coords true r).1) (analyticAt_coords hr).1,
      fun r hr => h2 (fun r => -(coords true r).2) (analyticAt_coords hr).2.1.neg,
      fun r hr => ?_, fun r hr r' hr' h => ?_, fun c hc => ?_⟩
    · exact (neg_sq _).trans ((coords_sq hr).trans (eval_curve _).symm)
    · obtain ⟨e1, e2⟩ := Prod.mk.inj h
      exact eq_of_coords_eq hr hr' (Prod.ext e1 (neg_injective e2))
    · have hc' : (c.1, -c.2).2 ^ 2 = poly (c.1, -c.2).1 :=
        (neg_sq _).trans (Eq.trans hc (eval_curve _))
      have h3 : coords true (flip (point (c.1, -c.2) hc')) = (c.1, -c.2) := by
        rw [coords, pieceMap, cond_true, flip_flip, affine_point]
      refine ⟨flip (point (c.1, -c.2) hc'), ?_, ?_⟩
      · change proj (flip (flip _)) ≠ ∞
        rw [flip_flip]
        exact OnePoint.coe_ne_infty _
      · simp only [h3, neg_neg]
  · refine eq_univ_of_forall fun r => ?_
    obtain ⟨k, hk⟩ := exists_mem_piece r
    cases k
    exacts [Or.inl hk, Or.inr hk]
  · obtain ⟨h3, h4⟩ := meridianSq_of_mem_true hr.2
    have h5 := (mem_piece_true_iff hr.1).1 hr.2
    have h6 : (coords true r).1 ≠ 0 := fun h => h5 (by rw [h3, h, inv_zero])
    refine ⟨by rw [h3, inv_inv], ?_⟩
    beta_reduce
    rw [h4 h6, glue]
    field_simp

end FurtherTheory.FigureEightCurve
