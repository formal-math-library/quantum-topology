/-
The linearised equation at the ends of the lines behind an edge.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgePage
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuideEnd

/-!
# The ends of the lines

At the ends of the lines behind an edge the surface is flat, and its linearised equation has no term
of order zero.
-/

open Complex Set Topology

noncomputable section

namespace SeibergWitten.HeegaardPlug

namespace IsEdgeField

variable {σ K κ ℓ η k d δ w c μ D : ℝ} {ν : ℂ × ℝ → ℂ} {r h : ℝ → ℝ} {X : ℂ → ℂ} {ξ : ℝ × ℝ → ℂ}
  {V U : ℝ × ℂ × ℝ → ℂ × ℝ} {W : Set (ℝ × ℂ × ℝ)} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {z : ℂ}
  (N : IsEdgeField σ K κ ℓ η k d δ c μ D ν r h X ξ V U W J) (H : IsSqueezedStrip w δ k d ν r)

include N H

/-- The frame at the end of the lines. -/
theorem guideFrame_end (hq : (edgeTime c z).2 ∈ Ioo (D - μ) D) :
    guideField ξ U (edgeTime c z) = (0, 1) ∧ guidePart (stripTurn μ ν h) ξ U (edgeTime c z) = 0 ∧
      ∀ b, guideFrame σ (stripTurn μ ν h) ξ U (edgeTime c z) b = b.re / μ + μ * b.im * I := by
  have hμ := N.isStripHeight.pos
  have h1 : (edgeTime c z).2 ∈ Ioo 0 D := ⟨by linarith [N.length_pos H, hq.1], hq.2⟩
  have h2 : guideField ξ U (edgeTime c z) = (0, 1) := by
    rw [N.guideField_eq h1, N.toIsSqueezedGuide.guideField_eq_end H hq]
  have h3 : guidePart (stripTurn μ ν h) ξ U (edgeTime c z) = 0 := by rw [guidePart, h2, map_zero]
  refine ⟨h2, h3, fun b => ?_⟩
  have h4 : guideTurn (stripTurn μ ν h) ξ (edgeTime c z) = μ ^ 2 * I :=
    H.stripTurn_eq_sq N.isStripHeight (by nlinarith [H.one_le, hq.1]) _
  have h5 : √(μ ^ 2 * I : ℂ).im = μ := by
    rw [← ofReal_pow, im_ofReal_mul, I_im, mul_one, Real.sqrt_sq hμ.le]
  rw [guideFrame, h2, h3, h4, ContinuousLinearMap.comp_apply, turnFrame_apply, h5]
  simp [graphShear, graphFrame_apply]
  field_simp

/-- The term of order zero at the end of the lines. -/
theorem edgeTerm_end (hℓ : 0 < ℓ) (hz : z ∈ edgeStrip ℓ c μ D)
    (hq : (edgeTime c z).2 ∈ Ioo (D - μ) D) : edgeTerm σ c (stripTurn μ ν h) ξ U J z = 0 := by
  have hμ := N.isStripHeight.pos
  have hG := N.toIsSqueezedGuide
  have h1 : (edgeTime c z).2 ∈ Ioo 0 D := ⟨by linarith [N.length_pos H, hq.1], hq.2⟩
  have h2 : (edgeTime c z).2 ∈ Ioo μ D := ⟨by nlinarith [N.isStripHeight.lt, hq.1, H.one_le], hq.2⟩
  obtain ⟨h3, h4, h5⟩ := N.guideFrame_end H hq
  have h6 : (fun z => guideFrame σ (stripTurn μ ν h) ξ U (edgeTime c z)) =ᶠ[𝓝 z]
      fun _ => guideFrame σ (stripTurn μ ν h) ξ U (edgeTime c z) := by
    filter_upwards [eventually_edgeTime_mem hq] with x hx
    refine ContinuousLinearMap.ext fun b => ?_
    rw [h5, (N.guideFrame_end H hx).2.2]
  have h7 (a b : ℂ) : fderiv ℝ (fun z => guideFrame σ (stripTurn μ ν h) ξ U (edgeTime c z)) z a b =
      turnFrame (guideTurn (stripTurn μ ν h) ξ (edgeTime c z)) 0 := by
    rw [h6.fderiv_eq]
    simp
  have h8 : (guideField ξ V (edgeTime c z)).2 ≠ 0 := by
    rw [hG.guideField_eq_end H hq]
    simp
  have h9 : (fderiv ℝ V ((edgeTime c z).1, ξ (edgeTime c z), (edgeTime c z).2) (0, 0, 1)).2 =
      0 := by
    have e1 := hG.fderiv_guideField H hℓ h1 (0, 1)
    rw [(hG.fderiv_eq_zero hq).2] at e1
    refine e1.symm.trans ?_
    have e2 : (fun q => (guideField ξ V q).2) =ᶠ[𝓝 (edgeTime c z)] fun _ => 1 := by
      filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds hq] with x hx
      rw [hG.guideField_eq_end H hx]
    rw [e2.fderiv_eq]
    simp
  refine ContinuousLinearMap.ext fun b => ?_
  rw [N.edgeTerm_apply H hz h1 (h7 1 b) (h7 I b)]
  simp [hG.fderiv_field H h2 h8, h9, H.fderiv_stripTurn_right N.isStripHeight _ h2.1, turnRate,
    graphTurn, graphTerm]

end IsEdgeField

end SeibergWitten.HeegaardPlug
