/-
Coordinates on thin half-annuli.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.ThinStrip

/-!
# Coordinates on thin half-annuli

The radius and the angle are coordinates on the half-annulus of a strip. They are continued to the
plane, so that every strip is the image of a map of the plane, which lifts to covers.

## Main definitions

* `StatementNotions.OpenModuli.stripPoint`: the point with given coordinates.
-/

open Set Topology TopologicalSpace Manifold HalfPlanePolar
open scoped ContDiff unitInterval

noncomputable section

namespace StatementNotions.OpenModuli

/-- The point of the half-annulus with the radius `3 + δ z.1` and the angle `π z.2`. -/
def stripPoint (δ : I) (z : ℝ × ℝ) : halfAnnulus :=
  ⟨⟨point (projIcc (0 : ℝ) 1 zero_le_one z.2, 3 + δ * projIcc (-1 : ℝ) 1 (by norm_num) z.1), by
    have h' := (projIcc (-1 : ℝ) 1 (by norm_num) z.1).2
    have h0 := δ.2
    exact point_nonneg (projIcc (0 : ℝ) 1 zero_le_one z.2).2
      (by simp only; nlinarith [h'.1, h0.1, h0.2])⟩, by
    have h' := (projIcc (-1 : ℝ) 1 (by norm_num) z.1).2
    have h0 := δ.2
    show 1 < ‖_‖ ∧ ‖_‖ < 8
    rw [norm_point (projIcc (0 : ℝ) 1 zero_le_one z.2).2
      (by simp only; nlinarith [h'.1, h0.1, h0.2])]
    constructor <;> simp only <;> nlinarith [h'.1, h'.2, h0.1, h0.2]⟩

theorem continuous_stripPoint (δ : I) : Continuous (stripPoint δ) := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  exact contDiff_point.continuous.comp (by fun_prop)

theorem norm_stripPoint (δ : I) (z : ℝ × ℝ) :
    ‖(stripPoint δ z).1.1‖ = 3 + δ * projIcc (-1 : ℝ) 1 (by norm_num) z.1 := by
  have h' := (projIcc (-1 : ℝ) 1 (by norm_num) z.1).2
  have h0 := δ.2
  exact norm_point (projIcc (0 : ℝ) 1 zero_le_one z.2).2
    (by simp only; nlinarith [h'.1, h0.1, h0.2])

/-- The middle line of the coordinates is the half-circle of radius `3`. -/
theorem stripPoint_zero (δ : I) (t : ℝ) :
    stripPoint δ (0, t) = middlePoint (projIcc 0 1 zero_le_one t) := by
  have h : ((projIcc (-1 : ℝ) 1 (by norm_num) 0 : Icc (-1 : ℝ) 1) : ℝ) = 0 := by
    rw [projIcc_of_mem _ (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Icc (-1 : ℝ) 1)]
  refine Subtype.ext (Subtype.ext ?_)
  simp [stripPoint, middlePoint, point, h]

theorem injOn_stripPoint {δ : I} (hδ : δ ≠ 0) : InjOn (stripPoint δ) (Icc (-1) 1 ×ˢ Icc 0 1) := by
  intro z hz w hw h
  have hδ' : (0 : ℝ) < δ := unitInterval.pos_iff_ne_zero.2 hδ
  have h0 : ∀ u ∈ Icc (-1 : ℝ) 1, 0 < 3 + (δ : ℝ) * u := fun u hu => by
    nlinarith [hu.1, δ.2.1, δ.2.2]
  have h1 : point (z.2, 3 + δ * z.1) = point (w.2, 3 + δ * w.1) := by
    have := congrArg (fun x : halfAnnulus => x.1.1) h
    simpa only [stripPoint, projIcc_of_mem _ hz.1, projIcc_of_mem _ hw.1, projIcc_of_mem _ hz.2,
      projIcc_of_mem _ hw.2] using this
  have h2 := congrArg polar h1
  rw [polar_point hz.2 (h0 _ hz.1), polar_point hw.2 (h0 _ hw.1)] at h2
  exact Prod.ext (mul_left_cancel₀ hδ'.ne' (add_left_cancel (congrArg Prod.snd h2)))
    (congrArg Prod.fst h2)

theorem stripPoint_mem_boundary_iff (δ : I) {z : ℝ × ℝ} (hz : z.2 ∈ Icc (0 : ℝ) 1) :
    stripPoint δ z ∈ (𝓡∂ 2).boundary halfAnnulus ↔ z.2 = 0 ∨ z.2 = 1 := by
  have h' := (projIcc (-1 : ℝ) 1 (by norm_num) z.1).2
  have h5 : 0 < 3 + (δ : ℝ) * projIcc (-1 : ℝ) 1 (by norm_num) z.1 := by
    nlinarith [h'.1, δ.2.1, δ.2.2]
  simp only [ModelWithCorners.boundary_open, mem_preimage, euclideanHalfSpace_mem_boundary_iff]
  have h1 : (stripPoint δ z).1.1 0 = (3 + δ * projIcc (-1 : ℝ) 1 (by norm_num) z.1) *
      Real.sin (Real.pi * z.2) := by
    simp [stripPoint, point, projIcc_of_mem _ hz]
  rw [h1, mul_eq_zero, or_iff_right h5.ne']
  constructor
  · intro h
    by_contra hc
    push Not at hc
    refine (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (hz.1.lt_of_ne hc.1.symm)) ?_).ne' h
    exact mul_lt_of_lt_one_right Real.pi_pos (hz.2.lt_of_ne hc.2)
  · rintro (h | h) <;> simp [h]

end StatementNotions.OpenModuli
