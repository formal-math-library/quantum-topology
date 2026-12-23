/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallArc.Sign
import Canon.Lemmas.Skein.BigonWallExchange.Form

/-!
# The direction of a chart of the strip along the wall

An orientation-preserving chart `ψ` of the strip `[0, 1] × ℝ` at a boundary point
(`Skein.IsOrientedHalfDisc`) carries the boundary line of the half-plane into one wall of the
strip.  Along this line the second coordinate of the chart is strictly monotone: it decreases
at the right wall and increases at the left wall.

## Main statements

* `Skein.Bigon.strictAnti_snd_halfPlanePt`: at the right wall the second coordinate of the
  chart decreases along the boundary line.
* `Skein.Bigon.snd_halfPlanePt_lt`: the order of the second coordinates of two points of the
  boundary line, at the right and at the left wall.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.Bigon

open HalfPlaneBoundary Manifold

variable {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ}

/-- **The second coordinate along the boundary line at the right wall.**  For a chart of the
strip at a point of the right wall, the second coordinate decreases strictly along the boundary
line of the half-plane. -/
theorem strictAnti_snd_halfPlanePt (hψ : IsOrientedHalfDisc orientation ψ)
    (h1 : ((ψ 0).1 : ℝ) = 1) : StrictAnti fun u : ℝ => (ψ (halfPlanePt 0 u)).2 := by
  have hder : ∀ u : ℝ, HasDerivAt (fun u : ℝ => (ψ (halfPlanePt 0 u)).2)
      (fderivWithin ℝ (fun z : EuclideanSpace ℝ (Fin 2) => (ψ ((𝓡∂ 2).symm z)).2)
        (range (𝓡∂ 2)) ((𝓡∂ 2) (bpt u)) (EuclideanSpace.single 1 1)) u := by
    intro u
    have hγ : HasDerivAt (fun v : ℝ => v • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) u := by
      simpa using (hasDerivAt_id u).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    have hmem : ∀ v : ℝ, v • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ range (𝓡∂ 2) := by
      intro v
      rw [← model_bpt]
      exact mem_range_self _
    have hG : HasFDerivWithinAt (fun z : EuclideanSpace ℝ (Fin 2) => (ψ ((𝓡∂ 2).symm z)).2)
        (fderivWithin ℝ (fun z : EuclideanSpace ℝ (Fin 2) => (ψ ((𝓡∂ 2).symm z)).2)
          (range (𝓡∂ 2)) (u • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) (range (𝓡∂ 2))
        (u • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) :=
      (((contDiffOn_snd_model hψ).differentiableOn (by simp)) _ (hmem u)).hasFDerivWithinAt
    have hcomp := hG.comp_hasDerivWithinAt u hγ.hasDerivWithinAt
      (fun v _ => hmem v : MapsTo _ univ _)
    rw [hasDerivWithinAt_univ] at hcomp
    rw [model_bpt]
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => ?_)
    show (ψ (halfPlanePt 0 v)).2 = (ψ ((𝓡∂ 2).symm (v • EuclideanSpace.single 1 1))).2
    rw [← model_bpt, (𝓡∂ 2).left_inv]
    have hpt : halfPlanePt 0 v = bpt v := Subtype.ext (by simp [halfPlanePt, bpt])
    rw [hpt]
  refine strictAnti_of_deriv_neg fun u => ?_
  rw [(hder u).deriv]
  exact fderivWithin_snd_boundary_neg hψ h1 u

/-- **The direction of a chart of the strip along the wall.**  Along the boundary line of the
half-plane the second coordinate of a chart of the strip at a point of the right wall
decreases, and that of a chart at a point of the left wall increases. -/
theorem snd_halfPlanePt_lt (hψ : IsOrientedHalfDisc orientation ψ) {r : Bool}
    (hr : ((ψ 0).1 : ℝ) = (cond r 1 0 : ℝ)) {b b' : ℝ} (hb : b < b') :
    cond r ((ψ (halfPlanePt 0 b')).2 < (ψ (halfPlanePt 0 b)).2)
      ((ψ (halfPlanePt 0 b)).2 < (ψ (halfPlanePt 0 b')).2) := by
  cases r
  · have h1 : (((rotate ∘ ψ) 0).1 : ℝ) = 1 := by
      change 1 - ((ψ 0).1 : ℝ) = 1
      rw [hr]
      simp
    have h := strictAnti_snd_halfPlanePt (isOrientedHalfDisc_rotate_comp hψ) h1 hb
    have h' : -(ψ (halfPlanePt 0 b')).2 < -(ψ (halfPlanePt 0 b)).2 := h
    simpa using h'
  · exact strictAnti_snd_halfPlanePt hψ (by simpa using hr) hb

end Skein.Bigon
