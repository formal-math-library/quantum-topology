/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Knot.Stereographic
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Radial coordinates of the four-ball

A point of `ℝ⁴` off the ray through the pole is a positive radius times the stereographic image of
a point of `ℝ³`.  In these coordinates a surface of `ℝ³` is pushed into the four-ball.

## Main definitions and results

* `TopologicalFour.InfiniteCyclic.radialChart`: `(x, r) ↦ r • stereoInv x`, an open partial
  homeomorphism with source the positive radii.
* `TopologicalFour.InfiniteCyclic.pushedSurface`: the union of `C × [1/2, 1]` and `F × {1/2}` in
  these coordinates.
* `TopologicalFour.InfiniteCyclic.radialChart_injOn`: positive radii give different points.
-/

open Set Metric Knot
open scoped ContDiff

noncomputable section

namespace TopologicalFour.InfiniteCyclic

/-- The point of `ℝ⁴` with radius `r` over the stereographic image of `x`. -/
def radialChart :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3) × ℝ) (EuclideanSpace ℝ (Fin 4)) where
  toFun q := q.2 • (stereoInv q.1 : EuclideanSpace ℝ (Fin 4))
  invFun y := (stereoProj (‖y‖⁻¹ • y), ‖y‖)
  source := univ ×ˢ Ioi 0
  target := {y | y ≠ 0 ∧ (‖y‖⁻¹ • y) 3 ≠ 1}
  map_source' := by
    rintro ⟨x, r⟩ ⟨-, hr : 0 < r⟩
    have hn : ‖r • (stereoInv x : EuclideanSpace ℝ (Fin 4))‖ = r := by
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, abs_of_pos hr]
    refine ⟨norm_ne_zero_iff.1 (hn.symm ▸ hr.ne'), ?_⟩
    rw [hn, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    exact stereoInv_apply_three_ne_one x
  map_target' := fun y hy => ⟨mem_univ _, norm_pos_iff.2 hy.1⟩
  left_inv' := by
    rintro ⟨x, r⟩ ⟨-, hr : 0 < r⟩
    have hn : ‖r • (stereoInv x : EuclideanSpace ℝ (Fin 4))‖ = r := by
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, abs_of_pos hr]
    rw [hn, smul_smul, inv_mul_cancel₀ hr.ne', one_smul, stereoProj_stereoInv]
  right_inv' := fun y hy => by
    simp only
    have hn : ‖‖y‖⁻¹ • y‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy.1)]
    rw [stereoInv_stereoProj hn hy.2, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hy.1),
      one_smul]
  open_source := isOpen_univ.prod isOpen_Ioi
  open_target := by
    have hc : ContinuousOn (fun y : EuclideanSpace ℝ (Fin 4) => (‖y‖⁻¹ • y) 3) {0}ᶜ :=
      (EuclideanSpace.proj (3 : Fin 4) : _ →L[ℝ] ℝ).continuous.comp_continuousOn
        ((continuous_norm.continuousOn.inv₀ fun y hy => norm_ne_zero_iff.2 hy).smul continuousOn_id)
    exact hc.isOpen_inter_preimage isOpen_compl_singleton (isOpen_compl_singleton (x := (1 : ℝ)))
  continuousOn_toFun :=
    (continuous_snd.smul (continuous_subtype_val.comp
      (continuous_stereoInv.comp continuous_fst))).continuousOn
  continuousOn_invFun := by
    intro y hy
    have h : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 4) => ‖y‖⁻¹ • y) y :=
      (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hy.1)).smul continuousAt_id
    have h' : ContinuousAt (stereoProj ∘ fun y : EuclideanSpace ℝ (Fin 4) => ‖y‖⁻¹ • y) y :=
      ContinuousAt.comp (f := fun z : EuclideanSpace ℝ (Fin 4) => ‖z‖⁻¹ • z)
        (differentiableAt_stereoProj hy.2).continuousAt h
    exact (h'.prodMk continuous_norm.continuousAt).continuousWithinAt

/-- The chart in coordinates. -/
theorem radialChart_apply (x : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    radialChart (x, r) = r • (stereoInv x : EuclideanSpace ℝ (Fin 4)) := rfl

/-- The norm is the radius. -/
theorem norm_radialChart (x : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 ≤ r) :
    ‖radialChart (x, r)‖ = r := by
  rw [radialChart_apply, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs,
    abs_of_nonneg hr]

/-- Points of positive radius are determined by their coordinates. -/
theorem radialChart_injOn {x x' : EuclideanSpace ℝ (Fin 3)} {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h : radialChart (x, r) = radialChart (x', r')) : x = x' ∧ r = r' :=
  Prod.ext_iff.1 (radialChart.injOn (x₁ := (x, r)) (x₂ := (x', r')) ⟨mem_univ _, hr⟩
    ⟨mem_univ _, hr'⟩ h)

/-- Scaling a point scales its radius. -/
theorem smul_radialChart (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    c • radialChart (x, r) = radialChart (x, c * r) := by
  rw [radialChart_apply, radialChart_apply, smul_smul]

/-- The surface `F` at radius `1/2` together with its boundary `C` at the radii `[1/2, 1]`. -/
def pushedSurface (F C : Set (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 4)) :=
  radialChart '' (C ×ˢ Icc (1 / 2) 1 ∪ F ×ˢ {1 / 2})

/-- A pushed surface is compact. -/
theorem isCompact_pushedSurface {F C : Set (EuclideanSpace ℝ (Fin 3))} (hF : IsCompact F)
    (hC : IsCompact C) : IsCompact (pushedSurface F C) := by
  refine ((hC.prod isCompact_Icc).union (hF.prod isCompact_singleton)).image_of_continuousOn ?_
  exact (continuous_snd.smul (continuous_subtype_val.comp
    (continuous_stereoInv.comp continuous_fst))).continuousOn

/-- A pushed surface lies in the closed ball, outside the radii below `1/2`. -/
theorem norm_mem_of_mem_pushedSurface {F C : Set (EuclideanSpace ℝ (Fin 3))}
    {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ pushedSurface F C) : ‖y‖ ∈ Icc (1 / 2 : ℝ) 1 := by
  obtain ⟨⟨x, r⟩, h, rfl⟩ := hy
  have hr : r ∈ Icc (1 / 2 : ℝ) 1 := by
    rcases h with h | h
    · exact h.2
    · rw [show r = 1 / 2 from h.2]
      norm_num
  rwa [norm_radialChart x (by linarith [hr.1])]

end TopologicalFour.InfiniteCyclic
