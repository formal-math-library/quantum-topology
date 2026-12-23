/-
Plumbed curves along a smooth path.
-/
import Canon.TopologicalTheories.ConformalBlocks.Plumbing
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.CommLift
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Curve

/-!
# Plumbed curves along a smooth path

Curves on the glued surface in which the collapse is holomorphic outside the inner discs and the
coordinate on the band is holomorphic follow smooth changes of the time and of the parameter
smoothly.  A motion of the curves below outside the inner discs, with a function on the annulus
which is its speed of the coordinates on the collars, gives a motion of the curves on the glued
surface with the same series at the points.

## Main results

* `FarTopology.ConformalBlocks.BandData.isSmoothPath_bandCurves`: the smooth path.
* `FarTopology.ConformalBlocks.BandData.exists_isMotion_bandCurves`: the motion.
-/

open BordismB BordismB.MarkedSurface Set Filter Metric Manifold
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FarTopology.ConformalBlocks

variable {S S' : MarkedSurface} {m : ℕ} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {G : S.Glueing p q g S'}

namespace PointedCurve

/-- Off the seam the differential of the collapse is bijective. -/
theorem bijective_mfderiv_collapse (G : S.Glueing p q g S') {y : S'.surface.carrier}
    (hy : y ∉ range G.seam) : Function.Bijective (mfderiv (𝓡 2) (𝓡 2) G.collapse y) := by
  obtain ⟨A, hA, -⟩ := G.preservesAt_collapse y hy
  rw [show (mfderiv (𝓡 2) (𝓡 2) G.collapse y : _ → _) = A from funext fun v => (hA v).symm]
  exact A.bijective

/-- The speed of a family of functions read through the collapse. -/
theorem flowSpeed_comp_collapse (G : S.Glueing p q g S') {z : ℝ → S.surface.carrier → ℂ} {r : ℝ}
    {V : ∀ x : S.surface.carrier, TangentSpace (𝓡 2) x}
    {V' : ∀ y : S'.surface.carrier, TangentSpace (𝓡 2) y} {y : S'.surface.carrier}
    (hy : y ∉ range G.seam)
    (hV : mfderiv (𝓡 2) (𝓡 2) G.collapse y (V' y) = V (G.collapse y))
    (hz : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (z r) (G.collapse y)) :
    flowSpeed (fun u y' => z u (G.collapse y')) r V' y = flowSpeed z r V (G.collapse y) := by
  refine congrArg (deriv (fun u => z u (G.collapse y)) r + ·) ?_
  refine (mfderiv_comp_apply (x := y) (g := z r) (f := G.collapse) hz
    ((G.contMDiffAt_collapse hy).mdifferentiableAt (by simp)) _).trans ?_
  rw [hV]

/-- Speeds of two families which agree near a time and point agree there. -/
theorem flowSpeed_congr {z z' : ℝ → S.surface.carrier → ℂ} {r : ℝ}
    {V : ∀ x : S.surface.carrier, TangentSpace (𝓡 2) x} {x : S.surface.carrier}
    (h : ∀ᶠ a : ℝ × S.surface.carrier in 𝓝 (r, x), z a.1 a.2 = z' a.1 a.2) :
    flowSpeed z r V x = flowSpeed z' r V x := by
  have h1 : (fun u => z u x) =ᶠ[𝓝 r] fun u => z' u x :=
    (Continuous.prodMk_left x).continuousAt.eventually h
  have h2 : z r =ᶠ[𝓝 x] z' r := (Continuous.prodMk_right r).continuousAt.eventually h
  simp only [flowSpeed, h1.deriv_eq, h2.mfderiv_eq]
  rfl

end PointedCurve

namespace BandData

variable {c : ℝ → PointedCurve S m} (D : BandData G c)

/-- The time and the collapse stay in the exterior nearby. -/
theorem eventually_exterior {σ : ℝ → ℝ} (hσ : Continuous σ) (hσt : ∀ u, σ u ∈ D.times) {r : ℝ}
    {y : S'.surface.carrier} (hy : y ∈ D.exterior (σ r)) :
    ∀ᶠ a : ℝ × S'.surface.carrier in 𝓝 (r, y), a.2 ∈ D.exterior (σ a.1) := by
  filter_upwards [((hσ.comp continuous_fst).prodMk continuous_snd).continuousAt.preimage_mem_nhds
    (D.isOpen_exterior.mem_nhds (show (σ r, y) ∈ _ from ⟨hσt r, hy⟩))] with a ha
  exact ha.2

/-- The time stays in the band nearby. -/
theorem eventually_band {σ : ℝ → ℝ} (hσ : Continuous σ) (hσt : ∀ u, σ u ∈ D.times) {r : ℝ}
    {y : S'.surface.carrier} (hy : y ∈ D.band (σ r)) :
    ∀ᶠ a : ℝ × S'.surface.carrier in 𝓝 (r, y), a.2 ∈ D.band (σ a.1) := by
  filter_upwards [((hσ.comp continuous_fst).prodMk continuous_snd).continuousAt.preimage_mem_nhds
    (D.isOpen_band.mem_nhds (show (σ r, y) ∈ _ from ⟨hσt r, hy⟩))] with a ha
  exact ha.2

variable {σ τ : ℝ → ℝ} {C : ℝ → PointedCurve S' m}
  (hσ : ContDiff ℝ ∞ σ) (hτ : ContDiff ℝ ∞ τ) (hτ0 : ∀ u, 0 < τ u)
  (hC : ∀ u, D.IsBandCurve (σ u, Real.log (τ u)) (C u))

include hσ hτ hτ0 hC in
/-- The coordinate on the band along the change of time and parameter is smooth. -/
theorem contMDiffAt_bandFamily {r : ℝ} {y : S'.surface.carrier} (hy : y ∈ D.band (σ r)) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
      (fun a : ℝ × S'.surface.carrier => D.bandCoord (σ a.1, Real.log (τ a.1)) a.2) (r, y) := by
  have hp : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun a : ℝ × S'.surface.carrier => (σ a.1, Real.log (τ a.1))) (r, y) :=
    ((hσ.contDiffAt.prodMk (hτ.contDiffAt.log (hτ0 r).ne')).contMDiffAt).comp
      (f := Prod.fst) (r, y) contMDiffAt_fst
  exact (D.contMDiffAt_bandCoord (a := (σ r, Real.log (τ r))) (hC r).mem hy).comp
    (f := fun a : ℝ × S'.surface.carrier => ((σ a.1, Real.log (τ a.1)), a.2)) (r, y)
    (hp.prodMk contMDiffAt_snd)

include hσ hτ hτ0 hC in
/-- The coordinate on the band is a coordinate family. -/
theorem isCoordinateFamilyAt_bandFamily {r : ℝ} {y : S'.surface.carrier}
    (hy : y ∈ D.band (σ r)) :
    PointedCurve.IsCoordinateFamilyAt C
      (fun u => D.bandCoord (σ u, Real.log (τ u))) r y := by
  refine ⟨{a | a.2 ∈ D.band (σ a.1)}, D.eventually_band hσ.continuous (fun u => (hC u).mem) hy,
    fun a ha => (D.contMDiffAt_bandFamily hσ hτ hτ0 hC ha).contMDiffWithinAt,
    fun u z hz => (hC u).holomorphic_band z hz, ?_⟩
  exact bijective_coordinateDifferential_of_preservesAt
    (D.preservesAt_bandCoord (a := (σ r, Real.log (τ r))) (hC r).mem (hC r).le hy)

include hσ hC in
/-- A coordinate family of the curves below, read through the collapse. -/
theorem isCoordinateFamilyAt_comp_collapse {z : ℝ → S.surface.carrier → ℂ} {r : ℝ}
    {y : S'.surface.carrier} (hy : y ∈ D.exterior (σ r))
    (hz : PointedCurve.IsCoordinateFamilyAt (fun u => c (σ u)) z r (G.collapse y)) :
    PointedCurve.IsCoordinateFamilyAt C (fun u y' => z u (G.collapse y')) r y := by
  obtain ⟨U, hU, hs, hh, hb⟩ := hz
  obtain ⟨U', hUU, hU'o, hU'⟩ := mem_nhds_iff.1 hU
  have hoff := D.notMem_seam hy
  have hcol := G.contMDiffAt_collapse hoff
  refine ⟨{a | a.2 ∈ D.exterior (σ a.1) ∧ (a.1, G.collapse a.2) ∈ U'}, inter_mem
    (D.eventually_exterior hσ.continuous (fun u => (hC u).mem) hy)
    ((continuousAt_fst.prodMk (hcol.continuousAt.comp continuousAt_snd)).preimage_mem_nhds
      (hU'o.mem_nhds hU')), fun a ha => ?_, fun u x hx => ?_, ?_⟩
  · exact ((hs.contMDiffAt (mem_of_superset (hU'o.mem_nhds ha.2) hUU)).comp
      (f := fun b : ℝ × S'.surface.carrier => (b.1, G.collapse b.2)) a
      (contMDiffAt_fst.prodMk ((G.contMDiffAt_collapse (D.notMem_seam ha.1)).comp a
        contMDiffAt_snd))).contMDiffWithinAt
  · exact (hh u _ (hUU hx.2)).comp (M := (C u).complexStructure.Curve)
      (M' := (c (σ u)).complexStructure.Curve) x ((hC u).holomorphic_exterior x hx.1)
  · have hd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (z r) (G.collapse y) :=
      ((hs.contMDiffAt hU).comp (G.collapse y)
        (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
    rw [show mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (fun y' => z r (G.collapse y')) y = _ from
      mfderiv_comp y hd (hcol.mdifferentiableAt (by simp))]
    exact hb.comp (PointedCurve.bijective_mfderiv_collapse G hoff)

include hσ hτ hτ0 hC in
/-- **Band curves along a smooth change of time and parameter form a smooth path.** -/
theorem isSmoothPath_bandCurves (hc : PointedCurve.IsSmoothPath c) :
    PointedCurve.IsSmoothPath C := by
  refine ⟨fun r y => ?_, fun r j => ?_⟩
  · rcases D.mem_band_or_exterior (σ r) y with hy | hy
    · exact ⟨_, D.isCoordinateFamilyAt_bandFamily hσ hτ hτ0 hC hy⟩
    · obtain ⟨z, U, hU, hs, hh, hb⟩ := hc.1 (σ r) (G.collapse y)
      refine ⟨_, D.isCoordinateFamilyAt_comp_collapse hσ hC
        (z := fun u => z (σ u)) hy ⟨(fun a => (σ a.1, a.2)) ⁻¹' U,
          ((hσ.continuous.comp continuous_fst).prodMk continuous_snd).continuousAt.preimage_mem_nhds
            hU, hs.comp (((hσ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn)
              subset_rfl, fun u x hx => hh (σ u) x hx, hb⟩⟩
  · obtain ⟨U, hU, hd, hs⟩ := hc.2 (σ r) (glueingPointIndex G j)
    obtain ⟨U', hUU, hU'o, hU'⟩ := mem_nhds_iff.1 hU
    obtain ⟨hpe, hpc⟩ := (hC r).point j
    rw [← hpc] at hU'
    refine ⟨{a | a.2 ∈ D.exterior (σ a.1) ∧ (σ a.1, G.collapse a.2) ∈ U'}, inter_mem
      (D.eventually_exterior hσ.continuous (fun u => (hC u).mem) hpe)
      (((hσ.continuous.continuousAt.comp continuousAt_fst).prodMk
        ((G.contMDiffAt_collapse (D.notMem_seam hpe)).continuousAt.comp
          (x := (r, (C r).point j)) continuousAt_snd)).preimage_mem_nhds
        (hU'o.mem_nhds hU')), fun a ha => ?_, fun a ha => ?_⟩
    · rw [(hC a.1).coordDomain j]
      exact ⟨ha.1, hd _ (hUU ha.2)⟩
    · refine (ContMDiffAt.congr_of_eventuallyEq (f := fun b : ℝ × S'.surface.carrier =>
        (c (σ b.1)).coord (glueingPointIndex G j) (G.collapse b.2)) ?_
        (.of_forall fun b => congrFun ((hC b.1).coord j) b.2)).contMDiffWithinAt
      exact (hs.contMDiffAt (mem_of_superset (hU'o.mem_nhds ha.2) hUU)).comp
        (f := fun b : ℝ × S'.surface.carrier => (σ b.1, G.collapse b.2)) a
        ((hσ.contMDiff.contMDiffAt.comp a contMDiffAt_fst).prodMk
          ((G.contMDiffAt_collapse (D.notMem_seam ha.1)).comp a contMDiffAt_snd))

include hσ hτ hτ0 hC in
/-- **The motion of band curves**: a motion of the curves below outside the inner discs and a
holomorphic function on the annulus which is the speed of the coordinates on both collars give a
motion with the series of the points below. -/
theorem exists_isMotion_bandCurves (hc : PointedCurve.IsSmoothPath c) (r : ℝ)
    (V : ∀ x : S.surface.carrier, TangentSpace (𝓡 2) x)
    (ℓ : PointIndex S m → LaurentSeries ℂ) (f : ℂ → ℂ)
    (hV : ∀ x ∉ range (c (σ r)).point ∪
        ((c (σ r)).coordPreimage (Sum.inl p) (closedBall 0 (D.δ / 2)) ∪
          (c (σ r)).coordPreimage (Sum.inl q) (closedBall 0 (D.δ / 2))),
      ∃ z, PointedCurve.IsCoordinateFamilyAt (fun u => c (σ u)) z r x ∧
        ∃ W ∈ 𝓝 x, (c (σ r)).complexStructure.IsHolomorphicOn
          (PointedCurve.flowSpeed z r V) W)
    (hℓ : ∀ i, i ≠ Sum.inl p → i ≠ Sum.inl q → (ℓ i).IsExpansionAtZero fun z =>
      PointedCurve.flowSpeed (fun u => (c (σ u)).coord i) r V ((c (σ r)).coordInv i z))
    (hf : DifferentiableOn ℂ f {w | τ r / D.δ < ‖w‖ ∧ ‖w‖ < D.δ})
    (hfp : ∀ w ∈ ball (0 : ℂ) D.δ \ closedBall 0 (D.δ / 2),
      f w = PointedCurve.flowSpeed (fun u => (c (σ u)).coord (Sum.inl p)) r V
        ((c (σ r)).coordInv (Sum.inl p) w))
    (hfq : ∀ w ∈ ball (0 : ℂ) D.δ \ closedBall 0 (D.δ / 2),
      f (τ r / w) = (deriv τ r : ℝ) / w - τ r / w ^ 2 *
        PointedCurve.flowSpeed (fun u => (c (σ u)).coord (Sum.inl q)) r V
          ((c (σ r)).coordInv (Sum.inl q) w)) :
    ∃ V', PointedCurve.IsMotion C r V' fun j => ℓ (glueingPointIndex G j) := by
  classical
  set W : ℝ → S'.surface.carrier → ℂ := fun u => D.bandCoord (σ u, Real.log (τ u))
  have hσt : ∀ u, σ u ∈ D.times := fun u => (hC u).mem
  have hbij : ∀ y ∈ D.band (σ r), Function.Bijective (coordinateDifferential (W r) y) :=
    fun y hy => bijective_coordinateDifferential_of_preservesAt
      (D.preservesAt_bandCoord (a := (σ r, Real.log (τ r))) (hC r).mem (hC r).le hy)
  -- the lift of the field outside the inner discs, the solution of the equation on the band
  let V' : ∀ y : S'.surface.carrier, TangentSpace (𝓡 2) y := fun y =>
    if he : y ∈ D.exterior (σ r) then
      ((PointedCurve.bijective_mfderiv_collapse G (D.notMem_seam he)).2 (V (G.collapse y))).choose
    else if hy : y ∈ D.band (σ r) then
      ((hbij y hy).2 (f (W r y) - deriv (fun u => W u y) r)).choose
    else 0
  have hV' : ∀ y ∈ D.exterior (σ r),
      mfderiv (𝓡 2) (𝓡 2) G.collapse y (V' y) = V (G.collapse y) := fun y he => by
    simp only [V', dif_pos he]
    exact ((PointedCurve.bijective_mfderiv_collapse G (D.notMem_seam he)).2
      (V (G.collapse y))).choose_spec
  -- the equation holds on the whole band
  have hspeed : ∀ y ∈ D.band (σ r), PointedCurve.flowSpeed W r V' y = f (W r y) := by
    intro y hy
    by_cases he : y ∈ D.exterior (σ r)
    swap
    · have h := ((hbij y hy).2 (f (W r y) - deriv (fun u => W u y) r)).choose_spec
      have e : V' y = ((hbij y hy).2 (f (W r y) - deriv (fun u => W u y) r)).choose := by
        simp only [V', dif_neg he, dif_pos hy]
      show deriv (fun u => W u y) r + coordinateDifferential (W r) y (V' y) = _
      rw [e, h]
      ring
    have hoff := D.notMem_seam he
    have hcl : ∀ {i : PointIndex S m} {x : S.surface.carrier}, x ∈ (c (σ r)).coordDomain i →
        (c (σ r)).coordInv i ((c (σ r)).coord i x) = x := fun hx => (c (σ r)).coordInv_coord hx
    -- smoothness of the coordinates below at the point
    have hsmooth : ∀ (i : PointIndex S m) (Vi : Set S.surface.carrier) (R : ℝ),
        PointedCurve.IsDiscFamily c i D.times Vi R → G.collapse y ∈ Vi →
        ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
          (fun a : ℝ × S.surface.carrier => (c (σ a.1)).coord i a.2) (r, G.collapse y) :=
      fun i Vi R hD hVi =>
        (hD.contMDiffOn.contMDiffAt
          ((hD.isOpen_times.prod hD.isOpen_set).mem_nhds ⟨hσt r, hVi⟩)).comp
          (f := fun a : ℝ × S.surface.carrier => (σ a.1, a.2)) (r, G.collapse y)
          ((hσ.contMDiff.contMDiffAt.comp _ contMDiffAt_fst).prodMk contMDiffAt_snd)
    have hsub : ball (0 : ℂ) D.δ \ closedBall 0 (D.δ / 2) ⊆ ball 0 D.radius :=
      sdiff_subset.trans (ball_subset_ball D.δ_lt.le)
    rcases D.mem_collar hy he with hx | hx
    · have hVx := ((D.discp.mem_coordPreimage_iff (hσt r) hsub _).1 hx).1
      have hev : ∀ᶠ a : ℝ × S'.surface.carrier in 𝓝 (r, y),
          W a.1 a.2 = (c (σ a.1)).coord (Sum.inl p) (G.collapse a.2) := by
        have hc1 := (hsmooth _ _ _ D.discp hVx).continuousAt.comp
          (f := fun a : ℝ × S'.surface.carrier => (a.1, G.collapse a.2)) (x := (r, y))
          (continuousAt_fst.prodMk
            ((G.contMDiffAt_collapse hoff).continuousAt.comp continuousAt_snd))
        filter_upwards [((G.contMDiffAt_collapse hoff).continuousAt.comp continuousAt_snd
            (x := (r, y))).preimage_mem_nhds (D.discp.isOpen_set.mem_nhds hVx),
          hc1.preimage_mem_nhds
            ((isOpen_ball.sdiff isClosed_closedBall).mem_nhds hx.2)] with a ha ha'
        exact D.bandCoord_left_collar (a := (σ a.1, Real.log (τ a.1))) (hσt a.1)
          ((D.discp.mem_coordPreimage_iff (hσt a.1) hsub _).2 ⟨ha, ha'⟩)
      have hd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) ((c (σ r)).coord (Sum.inl p)) (G.collapse y) :=
        ((hsmooth _ _ _ D.discp hVx).comp (G.collapse y)
          (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
      rw [PointedCurve.flowSpeed_congr
          (z' := fun u y' => (c (σ u)).coord (Sum.inl p) (G.collapse y')) hev,
        PointedCurve.flowSpeed_comp_collapse (z := fun u => (c (σ u)).coord (Sum.inl p))
          G hoff (hV' y he) hd,
        show W r y = (c (σ r)).coord (Sum.inl p) (G.collapse y) from hev.self_of_nhds,
        hfp _ hx.2, hcl hx.1]
    · have hVx := ((D.discq.mem_coordPreimage_iff (hσt r) hsub _).1 hx).1
      have hev : ∀ᶠ a : ℝ × S'.surface.carrier in 𝓝 (r, y),
          W a.1 a.2 = (τ a.1 : ℂ) / (c (σ a.1)).coord (Sum.inl q) (G.collapse a.2) := by
        have hc1 := (hsmooth _ _ _ D.discq hVx).continuousAt.comp
          (f := fun a : ℝ × S'.surface.carrier => (a.1, G.collapse a.2)) (x := (r, y))
          (continuousAt_fst.prodMk
            ((G.contMDiffAt_collapse hoff).continuousAt.comp continuousAt_snd))
        filter_upwards [((G.contMDiffAt_collapse hoff).continuousAt.comp continuousAt_snd
            (x := (r, y))).preimage_mem_nhds (D.discq.isOpen_set.mem_nhds hVx),
          hc1.preimage_mem_nhds
            ((isOpen_ball.sdiff isClosed_closedBall).mem_nhds hx.2)] with a ha ha'
        refine (D.bandCoord_right_collar (a := (σ a.1, Real.log (τ a.1))) (hσt a.1)
          ((D.discq.mem_coordPreimage_iff (hσt a.1) hsub _).2 ⟨ha, ha'⟩)).trans ?_
        rw [Real.exp_log (hτ0 a.1)]
      have hd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) ((c (σ r)).coord (Sum.inl q)) (G.collapse y) :=
        ((hsmooth _ _ _ D.discq hVx).comp (G.collapse y)
          (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
      have he' := D.coord_right_ne_zero (hσt r) hVx
      rw [PointedCurve.flowSpeed_congr
          (z' := fun u y' => (τ u : ℂ) / (c (σ u)).coord (Sum.inl q) (G.collapse y')) hev,
        show W r y = _ from hev.self_of_nhds, hfq _ hx.2,
        hcl hx.1, ← PointedCurve.flowSpeed_comp_collapse (z := fun u => (c (σ u)).coord (Sum.inl q))
          G hoff (hV' y he) hd]
      set ζ : ℝ → S'.surface.carrier → ℂ :=
        fun u y' => (c (σ u)).coord (Sum.inl q) (G.collapse y')
      have ht : DifferentiableAt ℝ (fun u => ζ u y) r :=
        (contMDiffAt_iff_contDiffAt.1 ((hsmooth _ _ _ D.discq hVx).comp r
          (f := fun u : ℝ => (u, G.collapse y))
          (contMDiffAt_id.prodMk contMDiffAt_const))).differentiableAt (by simp)
      have hτd : HasDerivAt (fun u => (τ u : ℂ)) ((deriv τ r : ℝ) : ℂ) r :=
        ((hτ.differentiable (by simp)).differentiableAt.hasDerivAt).ofReal_comp
      have hζd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (ζ r) y :=
        hd.comp y ((G.contMDiffAt_collapse hoff).mdifferentiableAt (by simp))
      have h2 : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℂ) (fun y' => (τ r : ℂ) / ζ r y') y _ :=
        ((((hasDerivAt_inv he').const_mul (τ r : ℂ)).complexToReal_fderiv).hasMFDerivAt.comp y
          hζd.hasMFDerivAt)
      have h1 := (hτd.div ht.hasDerivAt he').deriv
      show deriv ((fun u => (τ u : ℂ)) / fun u => ζ u y) r +
        coordinateDifferential (fun y' => (τ r : ℂ) / ζ r y') y (V' y) = _
      have h3 : coordinateDifferential (fun y' => (τ r : ℂ) / ζ r y') y (V' y) =
          (τ r : ℂ) * -((ζ r y) ^ 2)⁻¹ * coordinateDifferential (ζ r) y (V' y) :=
        DFunLike.congr_fun h2.mfderiv (V' y)
      rw [h1, h3]
      have hζ0 : ζ r y ≠ 0 := he'
      show _ = ((deriv τ r : ℝ) : ℂ) / ζ r y - (τ r : ℂ) / ζ r y ^ 2 *
        (deriv (fun u => ζ u y) r + coordinateDifferential (ζ r) y (V' y))
      field_simp
      ring
  refine ⟨V', fun y hy => ?_, fun j => ?_⟩
  · by_cases he : y ∈ D.exterior (σ r)
    swap
    · have hyb := (D.mem_band_or_exterior (σ r) y).resolve_right he
      refine ⟨W, D.isCoordinateFamilyAt_bandFamily hσ hτ hτ0 hC hyb, {z | z ∈ D.band (σ r)},
        (Continuous.prodMk_right r).continuousAt.eventually
          (D.eventually_band hσ.continuous hσt hyb), fun z hz => ?_⟩
      have hann := (D.bijOn_bandCoord (a := (σ r, Real.log (τ r))) (hC r).mem (hC r).le).mapsTo hz
      rw [Real.exp_log (hτ0 r)] at hann
      have ho : IsOpen {w : ℂ | τ r / D.δ < ‖w‖ ∧ ‖w‖ < D.δ} :=
        (isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)
      refine ((hf.differentiableAt (ho.mem_nhds hann)).mdifferentiableAt.comp
        (M := (C r).complexStructure.Curve) z
        ((hC r).holomorphic_band z hz)).congr_of_eventuallyEq ?_
      filter_upwards [(Continuous.prodMk_right r).continuousAt.eventually
        (D.eventually_band hσ.continuous hσt hz)] with z' hz'
      exact hspeed z' hz'
    have hoff := D.notMem_seam he
    have hx : G.collapse y ∉ range (c (σ r)).point ∪
        ((c (σ r)).coordPreimage (Sum.inl p) (closedBall 0 (D.δ / 2)) ∪
          (c (σ r)).coordPreimage (Sum.inl q) (closedBall 0 (D.δ / 2))) := by
      rintro (⟨i, hi⟩ | h)
      · refine hy ?_
        rcases i with x | k
        · have hx : G.collapse y = x := hi.symm.trans ((c (σ r)).point_inl x)
          exact ⟨Sum.inl ⟨y, (G.mem_points_iff y).2 ⟨hoff, hx ▸ x.2⟩⟩,
            (C r).point_inl ⟨y, _⟩⟩
        · exact ⟨Sum.inr k, G.bijOn_collapse.injOn (D.notMem_seam ((hC r).point (Sum.inr k)).1) hoff
            (((hC r).point (Sum.inr k)).2.trans hi)⟩
      · exact he h
    obtain ⟨z, hz, N, hN, hh⟩ := hV _ hx
    refine ⟨_, D.isCoordinateFamilyAt_comp_collapse hσ hC he hz, ?_⟩
    obtain ⟨U, hU, hs, -, -⟩ := hz
    obtain ⟨N', hN', U₂, hU₂, hprod⟩ := mem_nhds_prod_iff.1 hU
    obtain ⟨O, hOsub, hOo, hxO⟩ := mem_nhds_iff.1 (inter_mem hN hU₂)
    refine ⟨{y' | y' ∈ D.exterior (σ r) ∧ G.collapse y' ∈ O}, inter_mem
      ((Continuous.prodMk_right r).continuousAt.eventually
        (D.eventually_exterior hσ.continuous hσt he))
      ((G.contMDiffAt_collapse hoff).continuousAt.preimage_mem_nhds (hOo.mem_nhds hxO)),
      fun z' hz' => ?_⟩
    refine ((hh _ (hOsub hz'.2).1).comp (M := (C r).complexStructure.Curve) z'
      ((hC r).holomorphic_exterior z' hz'.1)).congr_of_eventuallyEq ?_
    filter_upwards [(Continuous.prodMk_right r).continuousAt.eventually
        (D.eventually_exterior hσ.continuous hσt hz'.1),
      (G.contMDiffAt_collapse (D.notMem_seam hz'.1)).continuousAt.preimage_mem_nhds
        (hOo.mem_nhds hz'.2)] with w hw hwO
    refine PointedCurve.flowSpeed_comp_collapse G (D.notMem_seam hw) (hV' w hw) ?_
    exact ((hs.contMDiffAt (mem_of_superset (prod_mem_nhds hN'
      (mem_of_superset (hOo.mem_nhds hwO) fun a ha => (hOsub ha).2)) hprod)).comp
      (G.collapse w) (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  · obtain ⟨hpe, hpc⟩ := (hC r).point j
    have hpd : (C r).coordDomain j = D.exterior (σ r) ∩
        G.collapse ⁻¹' (c (σ r)).coordDomain (glueingPointIndex G j) := (hC r).coordDomain j
    have hpco : ∀ y, (C r).coord j y =
        (c (σ r)).coord (glueingPointIndex G j) (G.collapse y) := congrFun ((hC r).coord j)
    obtain ⟨hi1, hi2⟩ := PointedCurve.glueingPointIndex_ne G j
    have hcont : ContinuousAt ((C r).coordInv j) 0 :=
      ((C r).insertion.coord j).symm.continuousAt (by
        show (0 : ℂ) ∈ ((C r).insertion.coord j).target
        rw [← ((C r).insertion.2 j).2.2]
        exact ((C r).insertion.coord j).map_source ((C r).insertion.2 j).2.1)
    have ht : ((C r).insertion.coord j).target ∈ 𝓝 (0 : ℂ) := by
      refine ((C r).insertion.coord j).open_target.mem_nhds ?_
      rw [← ((C r).insertion.2 j).2.2]
      exact ((C r).insertion.coord j).map_source ((C r).insertion.2 j).2.1
    obtain ⟨U, hU, hd, hs⟩ := hc.2 (σ r) (glueingPointIndex G j)
    have hpc' : ContinuousAt (fun y => (σ r, G.collapse y)) ((C r).point j) :=
      continuousAt_const.prodMk (G.contMDiffAt_collapse (D.notMem_seam hpe)).continuousAt
    obtain ⟨U', hUU, hU'o, hU'⟩ := mem_nhds_iff.1 hU
    have hnear : ∀ᶠ s in 𝓝 (0 : ℂ), s ∈ ((C r).insertion.coord j).target ∧
        (σ r, G.collapse ((C r).coordInv j s)) ∈ U' := by
      refine (eventually_mem_set.2 ht).and ?_
      have h0 : (C r).coordInv j 0 = (C r).point j := PointedCurve.coordInv_zero _ j
      refine (ContinuousAt.comp (g := fun y => (σ r, G.collapse y)) (by rw [h0]; exact hpc')
        hcont).preimage_mem_nhds (hU'o.mem_nhds ?_)
      show (σ r, G.collapse ((C r).coordInv j 0)) ∈ U'
      rw [h0, hpc]
      exact hU'
    filter_upwards [hℓ _ hi1 hi2, hnear.filter_mono nhdsWithin_le_nhds] with s hsum ⟨hst, hsU⟩
    convert hsum using 1
    have hy : (C r).coordInv j s ∈ (C r).coordDomain j :=
      ((C r).insertion.coord j).map_target hst
    rw [hpd] at hy
    have hval : (c (σ r)).coord (glueingPointIndex G j) (G.collapse ((C r).coordInv j s)) = s := by
      rw [← hpco]
      exact ((C r).insertion.coord j).right_inv hst
    have hback : (c (σ r)).coordInv (glueingPointIndex G j) s =
        G.collapse ((C r).coordInv j s) := by
      rw [← (c (σ r)).coordInv_coord hy.2, hval]
    rw [hback]
    have hd' : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) ((c (σ r)).coord (glueingPointIndex G j))
        (G.collapse ((C r).coordInv j s)) :=
      ((hs.contMDiffAt (mem_of_superset (hU'o.mem_nhds hsU) hUU)).comp _
        (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
    refine (PointedCurve.flowSpeed_congr
      (z' := fun u y' => (c (σ u)).coord (glueingPointIndex G j) (G.collapse y'))
      (.of_forall fun a => congrFun ((hC a.1).coord j) a.2)).trans ?_
    exact PointedCurve.flowSpeed_comp_collapse (z := fun u =>
      (c (σ u)).coord (glueingPointIndex G j)) G (D.notMem_seam hy.1) (hV' _ hy.1) hd'

end BandData

end FarTopology.ConformalBlocks

end
