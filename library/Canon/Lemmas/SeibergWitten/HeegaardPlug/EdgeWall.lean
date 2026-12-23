/-
The coefficients of the wall behind an edge.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuideEnd
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripRate
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Coefficients of walls

We define the coefficients of the wall behind an edge. They are zero over the page and at the end of
the lines. Between the edge and the neck the wall is high.

## Main definitions

* `SeibergWitten.HeegaardPlug.edgeMass`: the height of the wall.
* `SeibergWitten.HeegaardPlug.edgeShear`: the shear of the wall.
-/

open Complex Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The coefficient of the wall behind an edge. -/
def edgeMass (c d μ D : ℝ) (ν : ℂ × ℝ → ℂ) (ξ : ℝ × ℝ → ℂ) (U : ℝ × ℂ × ℝ → ℂ × ℝ) (z : ℂ) : ℝ :=
  -(c / 2) * (stripRate ν (ξ (edgeTime c z), (edgeTime c z).2)).im +
    Real.smoothTransition (((edgeTime c z).2 - D) / μ + d + 1) *
      (fderiv ℝ (fun z => (guideField ξ U (edgeTime c z)).2) z 1 /
        (guideField ξ U (edgeTime c z)).2)

/-- The shear of the wall behind an edge. -/
def edgeShear (c : ℝ) (ν : ℂ × ℝ → ℂ) (ξ : ℝ × ℝ → ℂ) (z : ℂ) : ℝ :=
  -(c / 2) * (stripRate ν (ξ (edgeTime c z), (edgeTime c z).2)).re

namespace IsEdgeField

variable {σ K κ ℓ η k d δ w c μ D : ℝ} {ν : ℂ × ℝ → ℂ} {r h : ℝ → ℝ} {X : ℂ → ℂ} {ξ : ℝ × ℝ → ℂ}
  {V U : ℝ × ℂ × ℝ → ℂ × ℝ} {W : Set (ℝ × ℂ × ℝ)} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {z : ℂ}
  (N : IsEdgeField σ K κ ℓ η k d δ c μ D ν r h X ξ V U W J)

include N

theorem contDiffOn_edgeRate (H : IsSqueezedStrip w δ k d ν r) : ContDiffOn ℝ ∞
    (fun z => stripRate (stripTurn μ ν h) (ξ (edgeTime c z), (edgeTime c z).2))
    (edgeStrip ℓ c μ D) :=
  (contDiffOn_stripRate (isOpen_strip δ) (H.contDiffOn_stripTurn N.isStripHeight) fun p hp =>
    H.stripTurn_pos N.isStripHeight hp.1 p.2).comp ((N.contDiffOn H).1.prodMk
      (contDiff_edgeTime c).contDiffOn.snd) fun _ hz =>
        ⟨N.im_lt _ (N.mem _ _ (N.edgeTime_mem hz)), trivial⟩

theorem contDiffOn_edgeMass (H : IsSqueezedStrip w δ k d ν r)
    (hU : ∀ z ∈ edgeStrip ℓ c μ D, (guideField ξ U (edgeTime c z)).2 ≠ 0) :
    ContDiffOn ℝ ∞ (edgeMass c d μ D (stripTurn μ ν h) ξ U) (edgeStrip ℓ c μ D) ∧
      ContDiffOn ℝ ∞ (edgeShear c (stripTurn μ ν h) ξ) (edgeStrip ℓ c μ D) := by
  have h1 := N.contDiffOn_edgeRate H
  obtain ⟨-, -, h2, -⟩ := N.contDiffOn H
  have h3 : ContDiff ℝ ∞ fun z : ℂ => Real.smoothTransition (((edgeTime c z).2 - D) / μ + d + 1) :=
    Real.smoothTransition.contDiff.comp (((((contDiff_edgeTime c).snd.sub contDiff_const).div_const
      μ).add contDiff_const).add contDiff_const)
  exact ⟨(contDiffOn_const.mul (imCLM.contDiff.comp_contDiffOn h1)).add (h3.contDiffOn.mul
    (((h2.fderiv_of_isOpen (isOpen_edgeStrip ℓ c μ D) (m := ∞) (by simp)).clm_apply
      contDiffOn_const).div h2 hU)), contDiffOn_const.mul (reCLM.contDiff.comp_contDiffOn h1)⟩

/-- There is no wall in the page. -/
theorem edgeMass_page (H : IsSqueezedStrip w δ k d ν r) (hz : z ∈ edgeStrip ℓ c μ D)
    (hz' : 0 ≤ z.re) :
    edgeMass c d μ D (stripTurn μ ν h) ξ U z = 0 ∧ edgeShear c (stripTurn μ ν h) ξ z = 0 := by
  have h1 := N.isStripHeight
  have hμ := h1.pos
  have ht := N.edgeTime_nonpos hz'
  have h2 : |(ξ (edgeTime c z)).im| < δ := N.im_lt _ (N.mem _ _ (N.edgeTime_mem hz))
  have h3 : stripRate (stripTurn μ ν h) (ξ (edgeTime c z), (edgeTime c z).2) = 0 := by
    rw [H.stripRate_left h1 h2 (by linarith [h1.lt]), H.stripRate_page h2 ?_, mul_zero]
    exact (div_nonpos_of_nonpos_of_nonneg ht hμ.le).trans_lt (by norm_num)
  have h4 : ((edgeTime c z).2 - D) / μ + d + 1 ≤ 0 := by
    rw [add_assoc, ← le_neg_iff_add_nonpos_right, div_le_iff₀ hμ]
    linarith [h1.lt]
  simp [edgeMass, edgeShear, h3, Real.smoothTransition.zero_of_nonpos h4]

/-- Between the edge and the neck the wall is high. -/
theorem edgeMass_eq (H : IsSqueezedStrip w δ k d ν r)
    (ht : (edgeTime c z).2 ∈ Ioo μ (D - μ * (d + 1))) :
    edgeMass c d μ D (stripTurn μ ν h) ξ U z = c / μ ∧ edgeShear c (stripTurn μ ν h) ξ z = 0 := by
  have h1 := N.isStripHeight
  have hμ := h1.pos
  have h4 : ((edgeTime c z).2 - D) / μ + d + 1 ≤ 0 := by
    rw [add_assoc, ← le_neg_iff_add_nonpos_right, div_le_iff₀ hμ]
    linarith [ht.2]
  constructor
  · simp [edgeMass, H.stripRate_eq_exp h1 ht, Real.smoothTransition.zero_of_nonpos h4]
    ring
  · simp [edgeShear, H.stripRate_eq_exp h1 ht]

/-- There is no wall at the end. -/
theorem edgeMass_end (H : IsSqueezedStrip w δ k d ν r) (ht : (edgeTime c z).2 ∈ Ioo (D - μ) D) :
    edgeMass c d μ D (stripTurn μ ν h) ξ U z = 0 ∧ edgeShear c (stripTurn μ ν h) ξ z = 0 := by
  have h1 := N.isStripHeight
  have hμ := h1.pos
  have h2 : h =ᶠ[𝓝 (edgeTime c z).2] fun _ => μ ^ 2 := by
    filter_upwards [lt_mem_nhds ht.1] with s hs using H.height_eq_sq h1 (by nlinarith [H.one_le])
  have h3 : stripRate (stripTurn μ ν h) (ξ (edgeTime c z), (edgeTime c z).2) = 0 := by
    rw [H.stripRate_right h1 (by nlinarith [h1.lt, ht.1, H.one_le]), h2.deriv_eq]
    simp
  have h4 : (fun z => (guideField ξ U (edgeTime c z)).2) =ᶠ[𝓝 z] fun _ => 1 := by
    filter_upwards [eventually_edgeTime_mem ht] with x hx
    rw [N.guideField_eq ⟨by linarith [hx.1, N.length_pos H], hx.2⟩,
      N.toIsSqueezedGuide.guideField_eq_end H hx]
  simp [edgeMass, edgeShear, h3, h4.fderiv_eq]

end IsEdgeField

end SeibergWitten.HeegaardPlug
