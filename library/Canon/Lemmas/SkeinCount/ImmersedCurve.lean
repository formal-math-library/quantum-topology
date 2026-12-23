/-
Bare holomorphic curves with rotations of their normal planes are immersed.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.BareMap
import Canon.Lemmas.BareCurves.BorderedCurve
import Canon.Lemmas.BareCurves.Linear.CurveSign
import Canon.Lemmas.BareCurves.Linear.Fields
import Canon.Lemmas.BareCurves.Linear.SpinTest
import Canon.Lemmas.BareCurves.Linear.TangentLines
import Canon.Lemmas.BareCurves.Linear.Variation
import Canon.Lemmas.Manifold.MFDerivZero

/-!
# Bare curves with normal planes are immersed

The planes normal to a holomorphic curve have the same dimension near each point, if they are the
planes of a smooth field of rotations.  So the curve is an immersion on a component of its domain,
or constant there.

* `Supplements.eventually_eq_of_curveDeriv_eq_zero`: a curve is constant near the points of an
  open set on which its differential is zero.
* `Supplements.injective_curveDeriv`: a bare holomorphic curve with rotations of normal planes is
  an immersion.
* `Supplements.eq_of_hasSign`: a bare curve has at most one sign.
-/

open BareCurves Filter Set SkeinCount Topology
open scoped Manifold ContDiff

noncomputable section

namespace Supplements

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {u : S → X}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {I : S → E →L[ℝ] E}

/-- A smooth curve whose differential is zero near a point is constant near this point. -/
theorem eventually_eq_of_curveDeriv_eq_zero (hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) {p : S}
    (h : ∀ᶠ q in 𝓝 p, curveDeriv (E := E) u q = 0) : ∀ᶠ q in 𝓝 p, u q = u p := by
  obtain ⟨U, hU, hUo, hpU⟩ := mem_nhds_iff.1 (h.and
    (hs.continuous.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (u p))))
  have hc (q) (hq : q ∈ U) := mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E)) (x := u p)
    (y := u q) (by simpa using (hU hq).2)
  have h2 := Manifold.eventually_eq_of_mfderiv_eq_zero (I := 𝓡∂ 2) hUo
    (s := fun q => extChartAt 𝓘(ℝ, E) (u p) (u q))
    (fun q hq => (hc q hq).comp q (hs.mdifferentiable (by simp) q)) (fun q hq => by
      refine (mfderiv_comp q (hc q hq) (hs.mdifferentiable (by simp) q)).trans ?_
      rw [show mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u q = 0 from (hU hq).1]
      exact ContinuousLinearMap.comp_zero _) hpU
  filter_upwards [h2, hUo.mem_nhds hpU] with q hq hqU
  exact (extChartAt 𝓘(ℝ, E) (u p)).injOn (hU hqU).2 (mem_extChartAt_source (u p)) hq

omit [IsManifold (𝓡∂ 2) ∞ S] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The differential of a holomorphic curve is injective or zero. -/
theorem curveDeriv_eq_zero_of_not_injective {p : S}
    (h : ∀ v, curveDeriv (E := E) u p (turn v) = structureAt J (u p) (curveDeriv u p v))
    (hp : ¬ Function.Injective (curveDeriv (E := E) u p)) : curveDeriv (E := E) u p = 0 := by
  obtain ⟨v, hv, hv0⟩ : ∃ v, curveDeriv (E := E) u p v = 0 ∧ v ≠ 0 := by
    simpa using mt (injective_iff_map_eq_zero (curveDeriv (E := E) u p)).2 hp
  refine ContinuousLinearMap.ext fun a => ?_
  obtain ⟨s, t, rfl⟩ := exists_eq_smul_add_smul_turn hv0 a
  rw [map_add, map_smul, map_smul, h, hv]
  simp

variable [T2Space S] [FiniteDimensional ℝ E]

/-- The differential of a curve with rotations of normal planes is zero near a zero. -/
theorem eventually_curveDeriv_eq_zero (hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (hI : IsNormalRotation J u I) {p : S} (hp : curveDeriv (E := E) u p = 0) :
    ∀ᶠ q in 𝓝 p, curveDeriv (E := E) u q = 0 := by
  have hI0 : Function.Injective (I p) := (injective_iff_map_eq_zero _).2 fun e he => by
    obtain ⟨a, rfl⟩ := ((hI.2 p e).1).1 he
    rw [hp, zero_apply]
  have hx := mem_extChartAt_source (I := 𝓘(ℝ, E)) (u p)
  have h2 := (contMDiffAt_inChart hs hI.1 p).continuousAt.preimage_mem_nhds
    (ContinuousLinearMap.isOpen_injective.mem_nhds fun a b hab => hI0 (by
      simp only [ContinuousLinearMap.comp_apply] at hab
      rwa [tangentCoordChange_self hx, tangentCoordChange_self hx, tangentCoordChange_self hx,
        tangentCoordChange_self hx] at hab))
  filter_upwards [h2, hs.continuous.continuousAt.preimage_mem_nhds
    (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (u p))] with q hq hqp
  have hq' := mem_extChartAt_source (I := 𝓘(ℝ, E)) (u q)
  refine ContinuousLinearMap.ext fun a => ?_
  have h3 : I q (curveDeriv u q a) = 0 := ((hI.2 q _).1).2 (mem_range_self a)
  have h4 : tangentCoordChange 𝓘(ℝ, E) (u q) (u p) (u q) (curveDeriv u q a) = 0 := hq (by
    simp only [ContinuousLinearMap.comp_apply, map_zero]
    rw [tangentCoordChange_comp ⟨⟨hq', hqp⟩, hq'⟩, tangentCoordChange_self hq', h3, map_zero])
  have h5 := congrArg (tangentCoordChange 𝓘(ℝ, E) (u p) (u q) (u q)) h4
  rwa [tangentCoordChange_comp ⟨⟨hq', hqp⟩, hq'⟩, tangentCoordChange_self hq', map_zero] at h5

end

variable [FiniteDimensional ℝ E] {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {L : Set X} {u : BareMap L} {I : u.carrier → E →L[ℝ] E}

/-- **A bare holomorphic curve with rotations of normal planes is an immersion.** -/
theorem injective_curveDeriv (hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun)
    (h : ∀ p v, curveDeriv (E := E) u.toFun p (turn v) =
      structureAt J (u.toFun p) (curveDeriv u.toFun p v))
    (hI : IsNormalRotation J u.toFun I) (p : u.carrier) :
    Function.Injective (curveDeriv (E := E) u.toFun p) := by
  by_contra hp
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
  have hA : IsClopen {q | curveDeriv (E := E) u.toFun q = 0} := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun q hq => ?_),
      isOpen_iff_mem_nhds.2 fun q hq => eventually_curveDeriv_eq_zero hs hI hq⟩
    have hq' : Function.Injective (curveDeriv (E := E) u.toFun q) := by_contra fun h0 =>
      hq (curveDeriv_eq_zero_of_not_injective (h q) h0)
    filter_upwards [eventually_injective_curveDeriv (y := fun _ : ℝ => u.toFun) (K := 𝓡∂ 2)
      (e := fun _ => 0) (p := id) (hs.comp contMDiff_snd).contMDiffAt hq' contMDiffAt_const
      contMDiffAt_id] with r hr h0
    have h1 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = 0 := hr (by
      rw [show curveDeriv (E := E) u.toFun (id r) = 0 from h0]
      simp)
    simpa using congrArg (· 0) h1
  have h1 := hA.connectedComponent_subset (curveDeriv_eq_zero_of_not_injective (h p) hp)
  obtain ⟨q, hq, hne⟩ := u.isBare p
  have h2 : IsLocallyConstant fun r : connectedComponent p => u.toFun r :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun r => (continuous_subtype_val.tendsto r).eventually
      (eventually_eq_of_curveDeriv_eq_zero hs (mem_of_superset
        (isOpen_connectedComponent.mem_nhds r.2) h1))
  have := isPreconnected_iff_preconnectedSpace.1 (isPreconnected_connectedComponent (x := p))
  exact hne (h2.apply_eq_of_preconnectedSpace ⟨q, hq⟩ ⟨p, mem_connectedComponent⟩)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M] {i : M → X} {o : Manifold.Orientation (𝓡 3) M}
  {p₀ : Manifold.OrientedFrameBundle o} {s : Manifold.SpinStructureB o p₀}

/-- **A bare curve has at most one sign**, also when it is not embedded. -/
theorem eq_of_hasSign {u : BareMap (range i)} (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun) {ε ε' : ℤˣ}
    (h : HasSign J u.toFun i s ε) (h' : HasSign J u.toFun i s ε') : ε = ε' := by
  obtain ⟨-, hJ, ⟨η, hη, hi⟩, -, hh, I, -, -, -, hI, -⟩ := id h
  obtain ⟨-, -, -, h1⟩ := (hasSign_iff_hasSignFor _ _ _ _ _).1 h
  obtain ⟨-, -, -, h2⟩ := (hasSign_iff_hasSignFor _ _ _ _ _).1 h'
  refine eq_of_hasSignFor (isBorderedCurve_of_isHolomorphic hi hJ hη ⟨hu, fun p => ?_⟩
    (injective_curveDeriv hu hh hI)) (isSpinTest_spinStructure s) h1 h2
  have h3 := hh p (EuclideanSpace.single 1 1)
  rwa [show turn (EuclideanSpace.single 1 1) = EuclideanSpace.single 0 1 by simp [turn]] at h3

end Supplements
