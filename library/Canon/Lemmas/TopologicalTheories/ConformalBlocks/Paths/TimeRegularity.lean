/-
Coordinates along a smooth path of pointed curves are smooth in time.
-/
import Canon.TopologicalTheories.ConformalBlocks.MarkedCurve

/-!
# Regularity in time along smooth paths of pointed curves

A smooth path of pointed curves is smooth of every order in time.  The values of its coordinates at
a fixed point of the surface are smooth functions of time, so the factors and the centres of
coordinates which are affine functions of one fixed function are smooth too.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.IsCoordinateFamilyAt.contDiffAt_of_eq_mul`: the factor
  of a coordinate family which is a multiple of a fixed function is smooth.
* `FarTopology.ConformalBlocks.PointedCurve.IsCoordinateFamilyAt.smooth_mul`: the multiples of a
  coordinate family by a smooth factor without zeros are one too.
* `FarTopology.ConformalBlocks.PointedCurve.IsSmoothPath.contDiff_of_coord_eq`: the factor and the
  centre of affine coordinates along a smooth path are smooth.
-/

open BordismB Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks.PointedCurve

variable {S : MarkedSurface} {m : ℕ} {c : ℝ → PointedCurve S m} {t : ℝ}

/-- A family of functions which is smooth near `(t, x)` is smooth in time at the points near `x`. -/
theorem eventually_contDiffAt_time {z : ℝ → S.surface.carrier → ℂ} {x : S.surface.carrier}
    {U : Set (ℝ × S.surface.carrier)} (hU : U ∈ 𝓝 (t, x))
    (hz : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
      (fun q : ℝ × S.surface.carrier => z q.1 q.2) U) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (fun τ => z τ y) t := by
  filter_upwards [(Continuous.prodMk_right t).continuousAt.eventually
    (eventually_mem_nhds_iff.2 hU)] with y hy
  exact contMDiffAt_iff_contDiffAt.1 ((hz.contMDiffAt hy).comp t (f := fun τ : ℝ => (τ, y))
    (contMDiffAt_id.prodMk contMDiffAt_const))

/-- **Coordinate families are smooth of every order in time**: if the multiples `a τ * f` of one
function `f` are a coordinate family, the factor `a` is smooth. -/
theorem IsCoordinateFamilyAt.contDiffAt_of_eq_mul {a : ℝ → ℂ} {f : S.surface.carrier → ℂ}
    {x : S.surface.carrier} (hz : IsCoordinateFamilyAt c (fun τ y => a τ * f y) t x) :
    ContDiffAt ℝ ∞ a t := by
  obtain ⟨U, hU, hs, -, hb⟩ := hz
  have hf : ∃ᶠ y in 𝓝 x, f y ≠ 0 := fun h => by
    have h0 : (fun y => a t * f y) =ᶠ[𝓝 x] fun _ => (0 : ℂ) :=
      h.mono fun y hy => (congrArg (a t * ·) (not_not.1 hy)).trans (mul_zero _)
    obtain ⟨v, hv⟩ := hb.2 (show TangentSpace 𝓘(ℝ, ℂ) (a t * f x) from (1 : ℂ))
    have h1 : mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (fun y => a t * f y) x = 0 := by
      rw [h0.mfderiv_eq]
      exact mfderiv_const
    exact one_ne_zero (α := ℂ) (hv.symm.trans (congrArg (fun A => A v) h1))
  obtain ⟨y, hy, hd⟩ := (hf.and_eventually
    (eventually_contDiffAt_time (z := fun τ y => a τ * f y) hU hs)).exists
  simpa [hy] using hd.mul (contDiffAt_const (c := (f y)⁻¹))

/-- The multiples of a coordinate family by a smooth factor without zeros are one too. -/
theorem IsCoordinateFamilyAt.smooth_mul {z : ℝ → S.surface.carrier → ℂ} {a : ℝ → ℂ}
    {x : S.surface.carrier} (hz : IsCoordinateFamilyAt c z t x) (ha : ContDiff ℝ ∞ a)
    (ht : a t ≠ 0) : IsCoordinateFamilyAt c (fun τ y => a τ * z τ y) t x := by
  obtain ⟨U, hU, hs, hh, hb⟩ := hz
  refine ⟨U, hU, (contDiff_mul (𝕜 := ℝ) (n := ∞) (𝔸 := ℂ)).contMDiff.comp_contMDiffOn
    ((ha.contMDiff.comp contMDiff_fst).contMDiffOn.prodMk_space hs),
    fun τ y hy => mdifferentiableAt_const.mul (hh τ y hy), ?_⟩
  have hd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (z t) x :=
    ((hs.contMDiffAt hU).mdifferentiableAt (by simp)).comp x (f := fun y => (t, y))
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have h1 : mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (fun y => a t * z t y) x =
      (ContinuousLinearMap.mul ℝ ℂ (a t)).comp (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (z t) x) :=
    ((ContinuousLinearMap.mul ℝ ℂ (a t)).hasMFDerivAt.comp x hd.hasMFDerivAt).mfderiv
  show Function.Bijective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (fun y => a t * z t y) x)
  rw [h1]
  exact (mulLeft_bijective₀ _ ht).comp hb

/-- **Smooth paths are smooth of every order in time**: if along a smooth path the coordinates at
one of the points are `a τ * (f - b τ)` for a fixed function `f`, the factor `a` and the centre
`b` are smooth. -/
theorem IsSmoothPath.contDiff_of_coord_eq (hc : IsSmoothPath c) (i : PointIndex S m)
    {f : S.surface.carrier → ℂ} {a b : ℝ → ℂ}
    (h : ∀ τ, ∀ y ∈ (c τ).coordDomain i, (c τ).coord i y = a τ * (f y - b τ)) :
    ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ b := by
  simp only [contDiff_iff_contDiffAt, ← forall_and]
  intro t
  obtain ⟨U, hU, hdom, hs⟩ := hc.2 t i
  obtain ⟨-, hp, h0⟩ := (c t).insertion.2 i
  have hQ : ∀ᶠ y in 𝓝 ((c t).point i), ContDiffAt ℝ ∞ (fun τ => a τ * (f y - b τ)) t := by
    filter_upwards [eventually_contDiffAt_time (z := fun τ => (c τ).coord i) hU hs,
      (Continuous.prodMk_right t).continuousAt.eventually (eventually_mem_nhds_iff.2 hU)]
      with y hy hyU
    refine hy.congr_of_eventuallyEq ?_
    filter_upwards [(Continuous.prodMk_left y).continuousAt.eventually hyU] with τ hτ
    exact (h τ y (hdom _ hτ)).symm
  set e := (c t).insertion.coord i
  have h0t : (0 : ℂ) ∈ e.target := h0 ▸ e.map_source hp
  have hlim : Tendsto e.symm (𝓝[≠] 0) (𝓝 ((c t).point i)) := by
    have h1 := e.symm.continuousAt h0t
    have h2 : e.symm 0 = (c t).point i := (congrArg e.symm h0.symm).trans (e.left_inv hp)
    rw [ContinuousAt, h2] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  obtain ⟨s, hsQ, hs0, hst⟩ := ((hlim.eventually hQ).and (eventually_mem_nhdsWithin.and
    (mem_nhdsWithin_of_mem_nhds (e.open_target.mem_nhds h0t)))).exists
  have hG := hQ.self_of_nhds
  have hys : a t * (f (e.symm s) - b t) = s :=
    (h t _ (e.map_target hst)).symm.trans (e.right_inv hst)
  have hyp : a t * (f ((c t).point i) - b t) = 0 := (h t _ hp).symm.trans h0
  have hne : f (e.symm s) - f ((c t).point i) ≠ 0 := fun h1 => hs0 (by
    rw [Set.mem_singleton_iff, ← hys, sub_eq_zero.1 h1, hyp])
  have ha : ContDiffAt ℝ ∞ a t := by
    refine ((hsQ.sub hG).mul (contDiffAt_const
      (c := (f (e.symm s) - f ((c t).point i))⁻¹))).congr_of_eventuallyEq (.of_forall fun τ => ?_)
    field_simp
    ring
  have hat : a t ≠ 0 := fun h1 => hs0 (by rw [Set.mem_singleton_iff, ← hys, h1, zero_mul])
  refine ⟨ha, ((contDiffAt_const (c := f ((c t).point i))).sub (hG.mul (ha.inv hat))
    ).congr_of_eventuallyEq ?_⟩
  filter_upwards [ha.continuousAt.eventually_ne hat] with τ hτ
  rw [Pi.inv_apply]
  field_simp
  ring

end FarTopology.ConformalBlocks.PointedCurve

end
