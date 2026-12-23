/-
The track of the axis of a half-plane chart under an isotopy, straightened near the boundary.
-/
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.Skein.RelFibred.CollarTrack

/-!
# Straightening the track of a collar axis near the boundary

Let the track `σ ↦ Ψ u (χ⁻¹ (σ, 0))` of the axis of a half-plane chart `χ` of a surface under a
family of maps `Ψ u` be transverse up to the depth `σ₀` (`Skein.RelFibred.IsEndTrack`).  This
file replaces the beginning of the track by a piece of the axis itself, so that the new curves
do not depend on `u` near the boundary: in the coordinates of the chart the point of parameter
`σ` is

`(1 - β σ) • (ε σ, 0) + β σ • (the coordinates of Ψ u (χ⁻¹ (σ, 0)))`,

where `β` is a smooth monotone switch from `0` on `σ ≤ σ₀ / 3` to `1` on `σ ≥ 2 σ₀ / 3`, and
`ε > 0` is so small that the axis, run through at the speed `ε`, stays behind the track on the
interval where `β` changes.  Then the first coordinate of the new curve increases, so the curve
is embedded and immersed, for every `u` in `[0, 1]`.  The time `u` enters through a smooth
function `τ` with values in `(-1, 2)` which is the identity on `[0, 1]`.

## Main definitions

* `Skein.RelFibred.endCoord χ Ψ τ σ₀ ε`, `Skein.RelFibred.endPoint χ Ψ τ σ₀ ε`: the straightened
  track, in the coordinates of the chart and on the surface.

## Main results

* `Skein.RelFibred.endPoint_of_le`, `Skein.RelFibred.IsEndTrack.endPoint_of_ge`: the straightened
  track is the axis up to the depth `σ₀ / 3` and the track from the depth `2 σ₀ / 3` on.
* `Skein.RelFibred.IsEndTrack.contMDiffOn_endPoint`: it is smooth in `(u, σ)`.
* `Skein.RelFibred.IsEndTrack.strictMonoOn_endCoord_fst`,
  `Skein.RelFibred.IsEndTrack.injective_mfderiv_endPoint`: its first coordinate increases, and
  it is immersed.
-/

open scoped Manifold ContDiff Topology
open Set Filter MonotoneInterpolation

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {χ : OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {Ψ : ℝ → F → F} {τ : ℝ → ℝ}
  {σ₀ ρ ε : ℝ}

/-- The coordinates, in the chart `χ`, of the straightened track of the axis: at the parameters
`(u, σ)` the combination of the point `(ε σ, 0)` of the axis and of the point of the track at
the time `τ u`, with the weights `1 - β σ` and `β σ` for the switch `β` from `σ₀ / 3` to
`2 σ₀ / 3`. -/
def endCoord (χ : OpenPartialHomeomorph F (EuclideanHalfSpace 2)) (Ψ : ℝ → F → F) (τ : ℝ → ℝ)
    (σ₀ ε : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - switch (σ₀ / 3) (2 * σ₀ / 3) q.2) * (ε * q.2) +
      switch (σ₀ / 3) (2 * σ₀ / 3) q.2 * (collarTrack χ Ψ (τ q.1, q.2, 0)).1,
    switch (σ₀ / 3) (2 * σ₀ / 3) q.2 * (collarTrack χ Ψ (τ q.1, q.2, 0)).2)

/-- The straightened track of the axis of the chart `χ`: the point of the surface with the
coordinates `endCoord χ Ψ τ σ₀ ε (u, σ)`. -/
def endPoint (χ : OpenPartialHomeomorph F (EuclideanHalfSpace 2)) (Ψ : ℝ → F → F) (τ : ℝ → ℝ)
    (σ₀ ε : ℝ) (u σ : ℝ) : F :=
  χ.symm (halfPoint (endCoord χ Ψ τ σ₀ ε (u, σ)).1 (endCoord χ Ψ τ σ₀ ε (u, σ)).2)

omit [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- Up to the depth `σ₀ / 3` the straightened track is the axis, run through at the speed
`ε`. -/
theorem endCoord_of_le (χ : OpenPartialHomeomorph F (EuclideanHalfSpace 2)) (Ψ : ℝ → F → F)
    (τ : ℝ → ℝ) (ε : ℝ) (hσ₀ : 0 < σ₀) (u : ℝ) {σ : ℝ} (hσ : σ ≤ σ₀ / 3) :
    endCoord χ Ψ τ σ₀ ε (u, σ) = (ε * σ, 0) := by
  have h : switch (σ₀ / 3) (2 * σ₀ / 3) σ = 0 := switch_of_le (by linarith) hσ
  simp [endCoord, h]

omit [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- From the depth `2 σ₀ / 3` on the straightened track is the track. -/
theorem endCoord_of_ge (χ : OpenPartialHomeomorph F (EuclideanHalfSpace 2)) (Ψ : ℝ → F → F)
    (τ : ℝ → ℝ) (ε : ℝ) (hσ₀ : 0 < σ₀) (u : ℝ) {σ : ℝ} (hσ : 2 * σ₀ / 3 ≤ σ) :
    endCoord χ Ψ τ σ₀ ε (u, σ) = collarTrack χ Ψ (τ u, σ, 0) := by
  have h : switch (σ₀ / 3) (2 * σ₀ / 3) σ = 1 := switch_of_ge (by linarith) hσ
  simp [endCoord, h]

omit [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- Up to the depth `σ₀ / 3` the straightened track is the axis, run through at the speed
`ε`. -/
theorem endPoint_of_le (χ : OpenPartialHomeomorph F (EuclideanHalfSpace 2)) (Ψ : ℝ → F → F)
    (τ : ℝ → ℝ) (ε : ℝ) (hσ₀ : 0 < σ₀) (u : ℝ) {σ : ℝ} (hσ : σ ≤ σ₀ / 3) :
    endPoint χ Ψ τ σ₀ ε u σ = χ.symm (halfPoint (ε * σ) 0) := by
  rw [endPoint, endCoord_of_le χ Ψ τ ε hσ₀ u hσ]

omit [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- The first coordinate of the straightened track is not negative. -/
theorem endCoord_fst_nonneg (χ : OpenPartialHomeomorph F (EuclideanHalfSpace 2)) (Ψ : ℝ → F → F)
    (τ : ℝ → ℝ) (σ₀ : ℝ) (hε : 0 ≤ ε) (u : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    0 ≤ (endCoord χ Ψ τ σ₀ ε (u, σ)).1 :=
  add_nonneg (mul_nonneg (sub_nonneg.2 (switch_le_one _ _ _)) (mul_nonneg hε hσ))
    (mul_nonneg (switch_nonneg _ _ _) (collarTrack_fst_nonneg _ _ _))

namespace IsEndTrack

/-- The first coordinate of a transverse track is continuous in the depth. -/
theorem continuousOn_collarTrack_fst (h : IsEndTrack χ Ψ σ₀ ρ) {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 2) :
    ContinuousOn (fun t => (collarTrack χ Ψ (u, t, 0)).1) (Icc 0 σ₀) :=
  continuous_fst.comp_continuousOn (h.contDiffOn.continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn fun _ ht => ⟨hu, ht⟩)

/-- The first coordinate of a transverse track increases with the depth. -/
theorem strictMonoOn_collarTrack_fst (h : IsEndTrack χ Ψ σ₀ ρ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    StrictMonoOn (fun t => (collarTrack χ Ψ (u, t, 0)).1) (Icc 0 σ₀) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 σ₀)
    (h.continuousOn_collarTrack_fst ⟨by linarith [hu.1], by linarith [hu.2]⟩) fun t ht => by
      rw [interior_Icc] at ht
      exact h.deriv_pos u hu t ht

/-- The first coordinate of a transverse track is positive at positive depths. -/
theorem collarTrack_fst_pos (h : IsEndTrack χ Ψ σ₀ ρ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {σ : ℝ}
    (hσ : σ ∈ Ioc 0 σ₀) : 0 < (collarTrack χ Ψ (u, σ, 0)).1 := by
  have h1 := h.strictMonoOn_collarTrack_fst hu ⟨le_rfl, h.pos.le⟩ ⟨hσ.1.le, hσ.2⟩ hσ.1
  have h2 := h.apply_zero u ⟨by linarith [hu.1], by linarith [hu.2]⟩
  simp only [h2] at h1
  exact h1

/-- From the depth `2 σ₀ / 3` on the straightened track is the track. -/
theorem endPoint_of_ge (h : IsEndTrack χ Ψ σ₀ ρ) (hτ : ∀ u, τ u ∈ Ioo (-1 : ℝ) 2) (ε : ℝ) (u : ℝ)
    {σ : ℝ} (hσ : σ ∈ Icc (2 * σ₀ / 3) σ₀) :
    endPoint χ Ψ τ σ₀ ε u σ = Ψ (τ u) (χ.symm (halfPoint σ 0)) := by
  have hσ' : σ ∈ Icc 0 σ₀ := ⟨by linarith [hσ.1, h.pos], hσ.2⟩
  rw [endPoint, endCoord_of_ge χ Ψ τ ε h.pos u hσ.1]
  change χ.symm (halfPoint ((χ (Ψ (τ u) (χ.symm (halfPoint σ 0)))).1 0)
    ((χ (Ψ (τ u) (χ.symm (halfPoint σ 0)))).1 1)) = _
  rw [halfPoint_eta, χ.left_inv (h.mem_source (τ u) (Ioo_subset_Icc_self (hτ u)) σ hσ')]

/-- The coordinates of the straightened track are less than `ρ` in absolute value. -/
theorem endCoord_lt (h : IsEndTrack χ Ψ σ₀ ρ) (hτ : ∀ u, τ u ∈ Ioo (-1 : ℝ) 2) (hε : 0 ≤ ε)
    (hερ : ε * σ₀ < ρ) (u : ℝ) {σ : ℝ} (hσ : σ ∈ Icc 0 σ₀) :
    (endCoord χ Ψ τ σ₀ ε (u, σ)).1 < ρ ∧ |(endCoord χ Ψ τ σ₀ ε (u, σ)).2| < ρ := by
  have hu := Ioo_subset_Icc_self (hτ u)
  have h1 := (abs_lt.1 (h.abs_fst_lt (τ u) hu σ hσ)).2
  have h2 := h.abs_snd_lt (τ u) hu σ hσ
  have hβ0 := switch_nonneg (σ₀ / 3) (2 * σ₀ / 3) σ
  have hβ1 := switch_le_one (σ₀ / 3) (2 * σ₀ / 3) σ
  have h3 : ε * σ ≤ ε * σ₀ := mul_le_mul_of_nonneg_left hσ.2 hε
  constructor
  · change (1 - switch (σ₀ / 3) (2 * σ₀ / 3) σ) * (ε * σ) +
      switch (σ₀ / 3) (2 * σ₀ / 3) σ * (collarTrack χ Ψ (τ u, σ, 0)).1 < ρ
    rcases eq_or_lt_of_le hβ0 with h0 | h0
    · rw [← h0]
      linarith
    · nlinarith [mul_lt_mul_of_pos_left h1 h0, mul_le_mul_of_nonneg_left
        (h3.trans hερ.le) (sub_nonneg.2 hβ1)]
  · change |switch (σ₀ / 3) (2 * σ₀ / 3) σ * (collarTrack χ Ψ (τ u, σ, 0)).2| < ρ
    rw [abs_mul, abs_of_nonneg hβ0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hβ1).trans_lt h2

/-- The point with the coordinates of the straightened track lies in the image of the chart. -/
theorem halfPoint_endCoord_mem_target (h : IsEndTrack χ Ψ σ₀ ρ) (hτ : ∀ u, τ u ∈ Ioo (-1 : ℝ) 2)
    (hε : 0 ≤ ε) (hερ : ε * σ₀ < ρ) (u : ℝ) {σ : ℝ} (hσ : σ ∈ Icc 0 σ₀) :
    halfPoint (endCoord χ Ψ τ σ₀ ε (u, σ)).1 (endCoord χ Ψ τ σ₀ ε (u, σ)).2 ∈ χ.target := by
  obtain ⟨h1, h2⟩ := h.endCoord_lt hτ hε hερ u hσ
  exact h.mem_target _ _ (h1.le.trans h.rho_le_one) (h2.le.trans h.rho_le_one)

/-- The straightened track lies in the domain of the chart. -/
theorem endPoint_mem_source (h : IsEndTrack χ Ψ σ₀ ρ) (hτ : ∀ u, τ u ∈ Ioo (-1 : ℝ) 2)
    (hε : 0 ≤ ε) (hερ : ε * σ₀ < ρ) (u : ℝ) {σ : ℝ} (hσ : σ ∈ Icc 0 σ₀) :
    endPoint χ Ψ τ σ₀ ε u σ ∈ χ.source :=
  χ.map_target (h.halfPoint_endCoord_mem_target hτ hε hερ u hσ)

/-- The coordinates of the straightened track in the chart. -/
theorem collarCoord_endPoint (h : IsEndTrack χ Ψ σ₀ ρ) (hτ : ∀ u, τ u ∈ Ioo (-1 : ℝ) 2)
    (hε : 0 ≤ ε) (hερ : ε * σ₀ < ρ) (u : ℝ) {σ : ℝ} (hσ : σ ∈ Icc 0 σ₀) :
    collarCoord id χ (endPoint χ Ψ τ σ₀ ε u σ) = endCoord χ Ψ τ σ₀ ε (u, σ) := by
  change ((χ (endPoint χ Ψ τ σ₀ ε u σ)).1 0, (χ (endPoint χ Ψ τ σ₀ ε u σ)).1 1) = _
  rw [endPoint, χ.right_inv (h.halfPoint_endCoord_mem_target hτ hε hερ u hσ),
    halfPoint_val_zero, halfPoint_val_one,
    max_eq_left (endCoord_fst_nonneg χ Ψ τ σ₀ hε u hσ.1)]

/-- The coordinates of the straightened track are smooth in `(u, σ)` up to the boundary. -/
theorem contDiffOn_endCoord (h : IsEndTrack χ Ψ σ₀ ρ) (hτs : ContDiff ℝ ∞ τ)
    (hτ : ∀ u, τ u ∈ Ioo (-1 : ℝ) 2) (ε : ℝ) :
    ContDiffOn ℝ ∞ (endCoord χ Ψ τ σ₀ ε) (univ ×ˢ Icc 0 σ₀) := by
  have hT : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => collarTrack χ Ψ (τ q.1, q.2, 0))
      (univ ×ˢ Icc 0 σ₀) :=
    h.contDiffOn.comp ((hτs.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun q hq => ⟨Ioo_subset_Icc_self (hτ q.1), hq.2⟩
  have hβ : ContDiff ℝ ∞ fun q : ℝ × ℝ => switch (σ₀ / 3) (2 * σ₀ / 3) q.2 :=
    (contDiff_switch _ _).comp contDiff_snd
  have hlin : ContDiff ℝ ∞ fun q : ℝ × ℝ => ε * q.2 := contDiff_const.mul contDiff_snd
  exact (((contDiff_const.sub hβ).mul hlin).contDiffOn.add
    (hβ.contDiffOn.mul (contDiff_fst.comp_contDiffOn hT))).prodMk
    (hβ.contDiffOn.mul (contDiff_snd.comp_contDiffOn hT))

/-- The straightened track is smooth in `(u, σ)` up to the boundary. -/
theorem contMDiffOn_endPoint (h : IsEndTrack χ Ψ σ₀ ρ) (hτs : ContDiff ℝ ∞ τ)
    (hτ : ∀ u, τ u ∈ Ioo (-1 : ℝ) 2) (hε : 0 ≤ ε) (hερ : ε * σ₀ < ρ) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun q : ℝ × ℝ => endPoint χ Ψ τ σ₀ ε q.1 q.2)
      (univ ×ˢ Icc 0 σ₀) := by
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞
      (fun q : ℝ × ℝ => halfPoint (endCoord χ Ψ τ σ₀ ε q).1 (endCoord χ Ψ τ σ₀ ε q).2)
      (univ ×ˢ Icc 0 σ₀) :=
    contMDiffOn_halfPoint.comp (h.contDiffOn_endCoord hτs hτ ε).contMDiffOn
      fun q hq => endCoord_fst_nonneg χ Ψ τ σ₀ hε q.1 hq.2.1
  exact h.isSmoothChart.2.comp h1 fun q hq =>
    h.halfPoint_endCoord_mem_target hτ hε hερ q.1 hq.2

/-- At a fixed time the straightened track is smooth in the depth, at the positive depths less
than `σ₀`. -/
theorem contMDiffAt_endPoint (h : IsEndTrack χ Ψ σ₀ ρ) (hτs : ContDiff ℝ ∞ τ)
    (hτ : ∀ u, τ u ∈ Ioo (-1 : ℝ) 2) (hε : 0 ≤ ε) (hερ : ε * σ₀ < ρ) (u : ℝ) {σ : ℝ}
    (hσ : σ ∈ Ioo 0 σ₀) : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (endPoint χ Ψ τ σ₀ ε u) σ := by
  have hmap : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun t : ℝ => ((u, t) : ℝ × ℝ)) :=
    (contDiff_const.prodMk contDiff_id).contMDiff
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun t => endPoint χ Ψ τ σ₀ ε u t) (Icc 0 σ₀) :=
    ContMDiffOn.comp (g := fun q : ℝ × ℝ => endPoint χ Ψ τ σ₀ ε q.1 q.2)
      (f := fun t : ℝ => ((u, t) : ℝ × ℝ)) (h.contMDiffOn_endPoint hτs hτ hε hερ)
      hmap.contMDiffOn fun t ht => ⟨mem_univ _, ht⟩
  exact (h1 σ (Ioo_subset_Icc_self hσ)).contMDiffAt (Icc_mem_nhds hσ.1 hσ.2)

/-- The first coordinate of the straightened track has a positive derivative in the depth, for
the times `u` in `[0, 1]`: the switch increases where the track is ahead of the axis. -/
theorem deriv_endCoord_fst_pos (h : IsEndTrack χ Ψ σ₀ ρ) (hτ01 : ∀ u ∈ Icc (0 : ℝ) 1, τ u = u)
    (hε : 0 < ε)
    (hlow : ∀ u ∈ Icc (0 : ℝ) 1, ∀ σ ∈ Icc (σ₀ / 3) (2 * σ₀ / 3),
      ε * σ ≤ (collarTrack χ Ψ (u, σ, 0)).1)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {σ : ℝ} (hσ : σ ∈ Ioo 0 σ₀) :
    0 < deriv (fun t => (endCoord χ Ψ τ σ₀ ε (u, t)).1) σ := by
  set β : ℝ → ℝ := switch (σ₀ / 3) (2 * σ₀ / 3) with hβdef
  set x : ℝ → ℝ := fun t => (collarTrack χ Ψ (u, t, 0)).1 with hxdef
  have hab : σ₀ / 3 < 2 * σ₀ / 3 := by linarith [h.pos]
  have hβ : HasDerivAt β (deriv β σ) σ :=
    ((contDiff_switch _ _).differentiable (by simp)).differentiableAt.hasDerivAt
  have hx' : 0 < deriv x σ := h.deriv_pos u hu σ hσ
  have hx : HasDerivAt x (deriv x σ) σ :=
    (differentiableAt_of_deriv_ne_zero hx'.ne').hasDerivAt
  have h1 : HasDerivAt (fun t => 1 - β t) (-deriv β σ) σ := hβ.const_sub 1
  have h2 : HasDerivAt (fun t : ℝ => ε * t) ε σ := by
    simpa using (hasDerivAt_id σ).const_mul ε
  have h3 : HasDerivAt (fun t => (1 - β t) * (ε * t) + β t * x t)
      (-deriv β σ * (ε * σ) + (1 - β σ) * ε + (deriv β σ * x σ + β σ * deriv x σ)) σ :=
    (h1.mul h2).add (hβ.mul hx)
  have hfun : (fun t => (endCoord χ Ψ τ σ₀ ε (u, t)).1) =
      fun t => (1 - β t) * (ε * t) + β t * x t := by
    funext t
    change (1 - β t) * (ε * t) + β t * (collarTrack χ Ψ (τ u, t, 0)).1 = _
    rw [hτ01 u hu]
  rw [hfun, h3.deriv]
  have hβ0 : 0 ≤ β σ := switch_nonneg _ _ _
  have hβ1 : β σ ≤ 1 := switch_le_one _ _ _
  -- the switch changes only where the track is ahead of the axis
  have hcross : 0 ≤ deriv β σ * (x σ - ε * σ) := by
    by_cases hmem : σ ∈ Icc (σ₀ / 3) (2 * σ₀ / 3)
    · exact mul_nonneg (deriv_switch_nonneg hab σ) (sub_nonneg.2 (hlow u hu σ hmem))
    · have hd : deriv β σ = 0 := by
        rcases not_and_or.1 hmem with hlt | hgt
        · have hev : β =ᶠ[𝓝 σ] fun _ => (0 : ℝ) := by
            filter_upwards [Iio_mem_nhds (not_le.1 hlt)] with t ht
            exact switch_of_le hab (le_of_lt ht)
          rw [hev.deriv_eq, deriv_const]
        · have hev : β =ᶠ[𝓝 σ] fun _ => (1 : ℝ) := by
            filter_upwards [Ioi_mem_nhds (not_le.1 hgt)] with t ht
            exact switch_of_ge hab (le_of_lt ht)
          rw [hev.deriv_eq, deriv_const]
      rw [hd, zero_mul]
  have hconv : 0 < (1 - β σ) * ε + β σ * deriv x σ := by
    rcases le_or_gt (β σ) (1 / 2) with hle | hgt
    · have : 0 < (1 - β σ) * ε := mul_pos (by linarith) hε
      have : 0 ≤ β σ * deriv x σ := mul_nonneg hβ0 hx'.le
      linarith
    · have : 0 ≤ (1 - β σ) * ε := mul_nonneg (by linarith) hε.le
      have : 0 < β σ * deriv x σ := mul_pos (by linarith) hx'
      linarith
  nlinarith [hcross, hconv]

/-- The first coordinate of the straightened track increases with the depth, for the times `u`
in `[0, 1]`. -/
theorem strictMonoOn_endCoord_fst (h : IsEndTrack χ Ψ σ₀ ρ) (hτs : ContDiff ℝ ∞ τ)
    (hτ : ∀ u, τ u ∈ Ioo (-1 : ℝ) 2) (hτ01 : ∀ u ∈ Icc (0 : ℝ) 1, τ u = u) (hε : 0 < ε)
    (hlow : ∀ u ∈ Icc (0 : ℝ) 1, ∀ σ ∈ Icc (σ₀ / 3) (2 * σ₀ / 3),
      ε * σ ≤ (collarTrack χ Ψ (u, σ, 0)).1)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    StrictMonoOn (fun t => (endCoord χ Ψ τ σ₀ ε (u, t)).1) (Icc 0 σ₀) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 σ₀) ?_ fun t ht => ?_
  · exact continuous_fst.comp_continuousOn ((h.contDiffOn_endCoord hτs hτ ε).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ ht => ⟨mem_univ _, ht⟩)
  · rw [interior_Icc] at ht
    exact h.deriv_endCoord_fst_pos hτ01 hε hlow hu ht

/-- **The straightened track is immersed**, for the times `u` in `[0, 1]`: its first coordinate
in the chart has a positive derivative. -/
theorem injective_mfderiv_endPoint [IsManifold (𝓡∂ 2) ∞ F] (h : IsEndTrack χ Ψ σ₀ ρ)
    (hτs : ContDiff ℝ ∞ τ) (hτ : ∀ u, τ u ∈ Ioo (-1 : ℝ) 2) (hτ01 : ∀ u ∈ Icc (0 : ℝ) 1, τ u = u)
    (hε : 0 < ε) (hερ : ε * σ₀ < ρ)
    (hlow : ∀ u ∈ Icc (0 : ℝ) 1, ∀ σ ∈ Icc (σ₀ / 3) (2 * σ₀ / 3),
      ε * σ ≤ (collarTrack χ Ψ (u, σ, 0)).1)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {σ : ℝ} (hσ : σ ∈ Ioo 0 σ₀) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (endPoint χ Ψ τ σ₀ ε u) σ) := by
  have hσ' : σ ∈ Icc 0 σ₀ := Ioo_subset_Icc_self hσ
  -- the curve is smooth at `σ`
  have hD : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (endPoint χ Ψ τ σ₀ ε u) σ :=
    h.contMDiffAt_endPoint hτs hτ hε.le hερ u hσ
  -- the first coordinate of the chart
  have hφ : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun y => (collarCoord id χ y).1)
      (endPoint χ Ψ τ σ₀ ε u σ) :=
    (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).contMDiff.contMDiffAt.comp _
      (contMDiffAt_collarCoord contMDiff_id h.isSmoothChart
        (h.endPoint_mem_source hτ hε.le hερ u hσ'))
  have hcomp : (fun t => (collarCoord id χ (endPoint χ Ψ τ σ₀ ε u t)).1) =ᶠ[𝓝 σ]
      fun t => (endCoord χ Ψ τ σ₀ ε (u, t)).1 := by
    filter_upwards [Icc_mem_nhds hσ.1 hσ.2] with t ht
    rw [h.collarCoord_endPoint hτ hε.le hερ u ht]
  have hder := h.deriv_endCoord_fst_pos hτ01 hε hlow hu hσ
  rw [← hcomp.deriv_eq] at hder
  have hchain : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (fun t => (collarCoord id χ (endPoint χ Ψ τ σ₀ ε u t)).1) σ =
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (fun y => (collarCoord id χ y).1)
        (endPoint χ Ψ τ σ₀ ε u σ)).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (endPoint χ Ψ τ σ₀ ε u) σ) :=
    mfderiv_comp σ (hφ.mdifferentiableAt (by simp)) (hD.mdifferentiableAt (by simp))
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h0 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (fun t => (collarCoord id χ (endPoint χ Ψ τ σ₀ ε u t)).1) σ v = 0 := by
    rw [hchain, ContinuousLinearMap.comp_apply, hv, map_zero]
  rw [mfderiv_eq_fderiv] at h0
  have key : ∀ w : ℝ,
      fderiv ℝ (fun t => (collarCoord id χ (endPoint χ Ψ τ σ₀ ε u t)).1) σ w = 0 → w = 0 := by
    intro w hw
    rw [fderiv_eq_smul_deriv, smul_eq_mul] at hw
    exact (mul_eq_zero.1 hw).resolve_right hder.ne'
  exact key v h0

/-- **The straightened track has the image of the track**, at a time `u` in `[0, 1]` at which
the track lies on the axis: if the second coordinate of the track vanishes up to the depth
`σ₀`, then the straightened track and the track run through the same piece of the axis. -/
theorem image_endPoint_eq (h : IsEndTrack χ Ψ σ₀ ρ) (hτs : ContDiff ℝ ∞ τ)
    (hτ : ∀ u, τ u ∈ Ioo (-1 : ℝ) 2) (hτ01 : ∀ u ∈ Icc (0 : ℝ) 1, τ u = u) (hε : 0 < ε)
    (hlow : ∀ u ∈ Icc (0 : ℝ) 1, ∀ σ ∈ Icc (σ₀ / 3) (2 * σ₀ / 3),
      ε * σ ≤ (collarTrack χ Ψ (u, σ, 0)).1)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hflat : ∀ σ ∈ Icc 0 σ₀, (collarTrack χ Ψ (u, σ, 0)).2 = 0) :
    endPoint χ Ψ τ σ₀ ε u '' Icc 0 σ₀ =
      (fun σ => Ψ u (χ.symm (halfPoint σ 0))) '' Icc 0 σ₀ := by
  set x : ℝ → ℝ := fun t => (collarTrack χ Ψ (u, t, 0)).1 with hxdef
  set X : ℝ → ℝ := fun t => (endCoord χ Ψ τ σ₀ ε (u, t)).1 with hXdef
  have hu' : u ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have h0 : (0 : ℝ) ∈ Icc 0 σ₀ := ⟨le_rfl, h.pos.le⟩
  have hσ₀ : σ₀ ∈ Icc 0 σ₀ := ⟨h.pos.le, le_rfl⟩
  have hx0 : x 0 = 0 := by
    rw [hxdef]
    simp only
    rw [h.apply_zero u hu']
  have hX0 : X 0 = 0 := by
    rw [hXdef]
    simp only
    rw [endCoord_of_le χ Ψ τ ε h.pos u (by linarith [h.pos])]
    simp
  have hXσ : X σ₀ = x σ₀ := by
    rw [hXdef, hxdef]
    simp only
    rw [endCoord_of_ge χ Ψ τ ε h.pos u (by linarith [h.pos]), hτ01 u hu]
  have himg : ∀ f : ℝ → ℝ, StrictMonoOn f (Icc 0 σ₀) → ContinuousOn f (Icc 0 σ₀) →
      f '' Icc 0 σ₀ = Icc (f 0) (f σ₀) := by
    intro f hf hfc
    refine Subset.antisymm ?_ (intermediate_value_Icc h.pos.le hfc)
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨hf.monotoneOn h0 ht ht.1, hf.monotoneOn ht hσ₀ ht.2⟩
  have hximg := himg x (h.strictMonoOn_collarTrack_fst hu) (h.continuousOn_collarTrack_fst hu')
  have hXimg := himg X (h.strictMonoOn_endCoord_fst hτs hτ hτ01 hε hlow hu)
    (continuous_fst.comp_continuousOn ((h.contDiffOn_endCoord hτs hτ ε).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ ht => ⟨mem_univ _, ht⟩))
  -- the two curves lie on the axis
  have hL : ∀ t ∈ Icc 0 σ₀, endPoint χ Ψ τ σ₀ ε u t = χ.symm (halfPoint (X t) 0) := by
    intro t ht
    have e : (endCoord χ Ψ τ σ₀ ε (u, t)).2 = 0 := by
      change switch (σ₀ / 3) (2 * σ₀ / 3) t * (collarTrack χ Ψ (τ u, t, 0)).2 = 0
      rw [hτ01 u hu, hflat t ht, mul_zero]
    rw [endPoint, e]
  have hR : ∀ t ∈ Icc 0 σ₀, Ψ u (χ.symm (halfPoint t 0)) = χ.symm (halfPoint (x t) 0) := by
    intro t ht
    have e : (χ (Ψ u (χ.symm (halfPoint t 0)))).1 1 = 0 := hflat t ht
    rw [← χ.left_inv (h.mem_source u hu' t ht),
      ← halfPoint_eta (χ (Ψ u (χ.symm (halfPoint t 0)))), e]
    rfl
  calc endPoint χ Ψ τ σ₀ ε u '' Icc 0 σ₀
      = (fun r => χ.symm (halfPoint r 0)) '' (X '' Icc 0 σ₀) := by
        rw [image_image]
        exact image_congr hL
    _ = (fun r => χ.symm (halfPoint r 0)) '' (x '' Icc 0 σ₀) := by
        rw [hXimg, hximg, hX0, hx0, hXσ]
    _ = (fun σ => Ψ u (χ.symm (halfPoint σ 0))) '' Icc 0 σ₀ := by
        rw [image_image]
        exact (image_congr hR).symm

/-- **The straightened track does not meet the track of the axis beyond the depth `σ₀`.**  If the
track is transverse up to a depth `σ₁ ≥ σ₀`, then at the times `u` in `[0, 1]` no point of the
straightened track at a depth less than `σ₀` is the image under `Ψ u` of a point of the axis at
a depth between `σ₀` and `σ₁`: the first coordinates increase along both curves. -/
theorem endPoint_ne (h : IsEndTrack χ Ψ σ₀ ρ) {σ₁ : ℝ} (h₁ : IsEndTrack χ Ψ σ₁ 1)
    (hτs : ContDiff ℝ ∞ τ) (hτ : ∀ u, τ u ∈ Ioo (-1 : ℝ) 2) (hτ01 : ∀ u ∈ Icc (0 : ℝ) 1, τ u = u)
    (hε : 0 < ε) (hερ : ε * σ₀ < ρ)
    (hlow : ∀ u ∈ Icc (0 : ℝ) 1, ∀ σ ∈ Icc (σ₀ / 3) (2 * σ₀ / 3),
      ε * σ ≤ (collarTrack χ Ψ (u, σ, 0)).1)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {d x : ℝ} (hd : d ∈ Ico 0 σ₀) (hx : x ∈ Icc σ₀ σ₁) :
    endPoint χ Ψ τ σ₀ ε u d ≠ Ψ u (χ.symm (halfPoint x 0)) := by
  intro heq
  have hd' : d ∈ Icc 0 σ₀ := ⟨hd.1, hd.2.le⟩
  have e1 : endCoord χ Ψ τ σ₀ ε (u, d) = collarTrack χ Ψ (u, x, 0) := by
    rw [← h.collarCoord_endPoint hτ hε.le hερ u hd', heq]
    rfl
  have e2 : endCoord χ Ψ τ σ₀ ε (u, σ₀) = collarTrack χ Ψ (u, σ₀, 0) := by
    rw [endCoord_of_ge χ Ψ τ ε h.pos u (by linarith [h.pos]), hτ01 u hu]
  have h3 : (endCoord χ Ψ τ σ₀ ε (u, d)).1 < (endCoord χ Ψ τ σ₀ ε (u, σ₀)).1 :=
    h.strictMonoOn_endCoord_fst hτs hτ hτ01 hε hlow hu hd' ⟨h.pos.le, le_rfl⟩ hd.2
  have h4 : (collarTrack χ Ψ (u, σ₀, 0)).1 ≤ (collarTrack χ Ψ (u, x, 0)).1 :=
    (h₁.strictMonoOn_collarTrack_fst hu).monotoneOn ⟨h.pos.le, hx.1.trans hx.2⟩
      ⟨h.pos.le.trans hx.1, hx.2⟩ hx.1
  rw [e1, e2] at h3
  exact absurd h4 (not_le.2 h3)

end IsEndTrack

end Skein.RelFibred
