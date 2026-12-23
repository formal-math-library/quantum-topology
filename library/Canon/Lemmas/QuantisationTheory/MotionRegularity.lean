/-
Motions are smooth vector fields off the points.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Speed
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Regularity of motions

A motion is asked only that the speeds along it of coordinate families be holomorphic.  Those
families have their derivatives in time, and a holomorphic speed determines the field from them,
so the field is smooth off the points: the derivatives in the speeds are the true ones.

## Main results

* `QuantisationTheory.ConformalBlocks.eventually_differentiableAt_of_isCoordinateFamilyAt`: a
  coordinate family has its derivative in time near its point.
* `QuantisationTheory.ConformalBlocks.contMDiffAt_of_isMotion`: a motion is smooth off the points.
-/

open BordismB Filter Set FarTopology.ConformalBlocks FarTopology.ConformalBlocks.PointedCurve
open scoped Manifold ContDiff Topology

noncomputable section

namespace QuantisationTheory.ConformalBlocks

variable {S : MarkedSurface} {m : ℕ} {c : ℝ → PointedCurve S m} {t : ℝ}

/-- **A coordinate family has its derivative in time** at every point near its own. -/
theorem eventually_differentiableAt_of_isCoordinateFamilyAt {z : ℝ → S.surface.carrier → ℂ}
    {x : S.surface.carrier} (hz : IsCoordinateFamilyAt c z t x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun τ => z τ y) t := by
  obtain ⟨U, hU, hzs, -, -⟩ := hz
  obtain ⟨O, hOU, hO, hOx⟩ := mem_nhds_iff.1 hU
  filter_upwards [(hO.preimage (continuous_const.prodMk continuous_id)).mem_nhds hOx] with y hy
  have hj : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (fun τ : ℝ => ((τ, y) : ℝ × S.surface.carrier)) t :=
    contMDiffAt_id.prodMk contMDiffAt_const
  exact (((hzs.contMDiffAt (mem_nhds_iff.2 ⟨O, hOU, hO, hy⟩)).comp t hj).contDiffAt).differentiableAt
    (by simp)

/-- **A motion is a smooth vector field off the points.** -/
theorem contMDiffAt_of_isMotion {V : ∀ y : S.surface.carrier, TangentSpace (𝓡 2) y}
    {ℓ : PointIndex S m → LaurentSeries ℂ} (h : IsMotion c t V ℓ) {x : S.surface.carrier}
    (hx : x ∉ range (c t).point) :
    ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun y => (⟨y, V y⟩ : TangentBundle (𝓡 2) S.surface.carrier)) x := by
  let C := (c t).complexStructure
  let := C.chartedSpace
  have : RiemannSurface S.surface.carrier := C.isRiemannSurface
  obtain ⟨z, ⟨U, hU, hzs, hzh, hbij⟩, N, hN, hspeed⟩ := h.1 x hx
  obtain ⟨O, hOU, hO, hOmem⟩ := mem_nhds_iff.1 hU
  obtain ⟨N', hN'N, hN'o, hN'x⟩ := mem_nhds_iff.1 hN
  set e := chartAt ℂ x
  have he := chart_mem_atlas ℂ x
  have hxe : x ∈ e.source := mem_chart_source ℂ x
  have hef := C.contMDiffOn_chart e he
  have hes := contMDiffOn_symm_of_bijective hef fun y hy =>
    bijective_coordinateDifferential_of_preservesAt (C.preservesAt_chart e he y hy)
  have hesC : ∀ u ∈ e.target, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e.symm u := fun u hu =>
    ((contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) x)).contMDiffAt
        (e.open_target.mem_nhds hu)).mdifferentiableAt (by simp)
  set j : ℝ × ℂ → ℝ × S.surface.carrier := fun q => (q.1, e.symm q.2)
  have hj : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ j (univ ×ˢ e.target) :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk
      (hes.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2)
  set P : Set (ℝ × ℂ) := (univ ×ˢ e.target) ∩ j ⁻¹' (O ∩ univ ×ˢ N')
  have hP : IsOpen P := hj.continuousOn.isOpen_inter_preimage (isOpen_univ.prod e.open_target)
    (hO.inter (isOpen_univ.prod hN'o))
  set Z : ℝ × ℂ → ℂ := fun q => z q.1 (e.symm q.2)
  have hZ : ContDiffOn ℝ ∞ Z P :=
    contMDiffOn_iff_contDiffOn.1 (hzs.comp (hj.mono inter_subset_left) fun q hq => hOU hq.2.1)
  set Q : Set ℂ := {u | (t, u) ∈ P}
  have hQ : IsOpen Q := hP.preimage (continuous_const.prodMk continuous_id)
  have hxQ : e x ∈ Q := ⟨⟨trivial, e.map_source hxe⟩, by
    show (t, e.symm (e x)) ∈ O ∩ univ ×ˢ N'
    rw [e.left_inv hxe]
    exact ⟨hOmem, trivial, hN'x⟩⟩
  -- the slice, the speed and the derivative in time, read in the chart
  have hZt : ∀ u ∈ Q, DifferentiableAt ℂ (fun v => Z (t, v)) u := fun u hu =>
    mdifferentiableAt_iff_differentiableAt.1
      ((hzh t _ (hOU hu.2.1)).comp u (hesC u hu.1.2))
  set a : ℂ → ℂ := deriv fun v => Z (t, v)
  set s : ℂ → ℂ := fun u => flowSpeed z t V (e.symm u)
  set D : ℂ → ℂ := fun u => deriv (fun τ => Z (τ, u)) t
  set g : ℂ → ℂ := fun u => coordinateDifferential e (e.symm u) (V (e.symm u))
  have hs : ContDiffAt ℝ ∞ s (e x) :=
    ((DifferentiableOn.analyticOnNhd (fun u hu => (mdifferentiableAt_iff_differentiableAt.1
      ((hspeed _ (hN'N hu.2.2.2)).comp u (hesC u hu.1.2))).differentiableWithinAt) hQ) _
        hxQ).restrictScalars.contDiffAt
  have ha : AnalyticAt ℂ a (e x) :=
    ((DifferentiableOn.analyticOnNhd (fun u hu => (hZt u hu).differentiableWithinAt) hQ) _
      hxQ).deriv
  have hD : ContDiffAt ℝ ∞ D (e x) := by
    have h1 : ContDiffAt ℝ ∞ (fun u : ℂ => fderiv ℝ Z (t, u) ((1 : ℝ), (0 : ℂ))) (e x) :=
      (((hZ.contDiffAt (hP.mem_nhds hxQ)).fderiv_right (m := ∞) le_rfl).comp (e x)
        (contDiffAt_const.prodMk contDiffAt_id)).clm_apply contDiffAt_const
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hQ.mem_nhds hxQ] with u hu
    exact (((hZ.differentiableOn (by simp)).differentiableAt (hP.mem_nhds hu)).hasFDerivAt
      |>.comp_hasDerivAt t (f := fun τ : ℝ => (τ, u))
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t u))).deriv
  -- the speed in terms of the field read in the chart
  have hchain : ∀ u ∈ Q, ∀ v : TangentSpace (𝓡 2) (e.symm u),
      coordinateDifferential (z t) (e.symm u) v =
        a u * coordinateDifferential e (e.symm u) v := by
    intro u hu v
    have hsrc : e.symm u ∈ e.source := e.map_target hu.1.2
    have hev : z t =ᶠ[𝓝 (e.symm u : S.surface.carrier)] fun y => Z (t, e y) := by
      filter_upwards [e.open_source.mem_nhds hsrc] with y hy
      exact congrArg (z t) (e.left_inv hy).symm
    have hd : HasDerivAt (fun r => Z (t, r)) (a u) (e (e.symm u)) := by
      rw [e.right_inv hu.1.2]
      exact (hZt u hu).hasDerivAt
    show mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (z t) (e.symm u) v = _
    rw [hev.mfderiv_eq]
    exact DFunLike.congr_fun ((hd.complexToReal_fderiv.hasMFDerivAt).comp _
      ((hef.contMDiffAt (e.open_source.mem_nhds hsrc)).mdifferentiableAt
        (by simp)).hasMFDerivAt).mfderiv v
  have hne : a (e x) ≠ 0 := fun h0 => by
    obtain ⟨v, hv⟩ := hbij.2 (1 : ℂ)
    have h1 := hchain (e x) hxQ
    rw [e.left_inv hxe, h0] at h1
    exact one_ne_zero (α := ℂ) (hv.symm.trans ((h1 v).trans (zero_mul _)))
  have hg : ContDiffAt ℝ ∞ g (e x) := by
    refine ((hs.sub hD).mul ((ha.inv hne).restrictScalars.contDiffAt)).congr_of_eventuallyEq ?_
    filter_upwards [hQ.mem_nhds hxQ, ha.continuousAt.eventually_ne hne] with u hu hu0
    have h1 : s u = D u + a u * g u := by
      simp only [s, flowSpeed]
      exact congrArg (_ + ·) (hchain u hu (V (e.symm u)))
    simp only [Pi.inv_apply]
    rw [h1, add_sub_cancel_left, mul_comm (a u), mul_assoc, mul_inv_cancel₀ hu0, mul_one]
  -- back to the surface
  have hsec : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞
      (fun u => (⟨u, g u⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ)) (e x) :=
    contMDiffAt_vectorSpace_iff_contDiffAt.2 hg
  have hT := (hes.contMDiffOn_tangentMapWithin (m := ∞) le_rfl
    e.open_target.uniqueMDiffOn).contMDiffAt
      ((e.open_target.preimage (FiberBundle.continuous_proj ℂ (TangentSpace 𝓘(ℝ, ℂ)))).mem_nhds
        (show (⟨e x, g (e x)⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ).1 ∈ e.target from e.map_source hxe))
  refine ((hT.comp (e x) hsec).comp x
    (hef.contMDiffAt (e.open_source.mem_nhds hxe))).congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hxe] with y hy
  have ht := e.map_source hy
  have hmy : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) e.symm (e y) :=
    (hes.contMDiffAt (e.open_target.mem_nhds ht)).mdifferentiableAt (by simp)
  have hey : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) e y :=
    (hef.contMDiffAt (e.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have hid : (e.symm ∘ e) =ᶠ[𝓝 y] id := by
    filter_upwards [e.open_source.mem_nhds hy] with w hw using e.left_inv hw
  have hcomp := mfderiv_comp_apply y hmy hey (V y)
  rw [hid.mfderiv_eq, mfderiv_id] at hcomp
  show _ = tangentMapWithin 𝓘(ℝ, ℂ) (𝓡 2) e.symm e.target ⟨e y, g (e y)⟩
  rw [tangentMapWithin_eq_tangentMap (e.open_target.uniqueMDiffWithinAt ht) hmy]
  rw [show g (e y) = coordinateDifferential e y (V y) from
    congrArg (fun p => coordinateDifferential e p (V p)) (e.left_inv hy)]
  exact Bundle.TotalSpace.ext (e.left_inv hy).symm (heq_of_eq hcomp)

end QuantisationTheory.ConformalBlocks

end
