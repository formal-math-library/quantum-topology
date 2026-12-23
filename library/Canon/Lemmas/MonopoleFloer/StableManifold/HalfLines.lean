/-
Solutions of the linearised flow at negative times are tangent to the unstable manifold.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.ForcedLines
import Canon.Lemmas.MonopoleFloer.Push.GaugedLines
import Canon.Lemmas.MonopoleFloer.Push.TrajectoryGauges
import Canon.Lemmas.MonopoleFloer.StableManifold.Curves
import Canon.Lemmas.MonopoleFloer.StableManifold.GaugeDirections
import Canon.Lemmas.MonopoleFloer.StableManifold.HalfSolutions
import Canon.Lemmas.MonopoleFloer.StableManifold.Join
import Canon.Lemmas.MonopoleFloer.StableManifold.PointFamily

/-!
# Half-line solutions and the unstable manifold

The solutions of the linearised flow at negative times, along a regular trajectory, are the
velocities of curves in the unstable manifold, up to infinitesimal gauge transformations.

## Main results

* `MonopoleFloer.mem_unstableTangentSpace_of_isRegularWithin`
-/

open scoped Manifold ContDiff
open Set Manifold UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SemilinearFlow (rotate)
open SeibergWitten (contMDiff_direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {q : Field Y → Field Y} (hq : IsTame e.isFrame u q) {a b : CriticalClass e.isFrame u q}

include hu hu0 hq

/-- **Solutions of the linearised flow at negative times** are tangent to the unstable manifold, if
they do not lead out of the blow-up. -/
theorem mem_unstableTangentSpace_of_isRegularWithin
    (hc : ∀ c, IsCriticalPoint e.isFrame u q c → IsNondegenerate e.isFrame u q c)
    {γ : ℝ → BlownUp Y} (hγ : IsTrajectory e.isFrame u q a b γ) {s : ℝ} {T : Set (ℝ → Tangent Y)}
    (hs : s = 1 ∧ T = univ ∨ s = 0 ∧ (∀ t, (γ t).radius = 0) ∧ T = boundaryVariations)
    (hr : IsRegularWithin e.isFrame u q T γ) {v : ℝ → Tangent Y} (hvT : v ∈ T)
    (hv : IsTangentAlong e.toFun γ v) (hv0 : ∀ t ≤ 0, linearisedFlow e.isFrame u q γ v t = 0)
    (hvl : ∃ c z, TendsToPoint e.toFun atBot γ c ∧ IsOrbitTangent e.isFrame u c z ∧
      TendsToTangent e.toFun atBot v z)
    (hp : s = 0 ∨ 0 < (γ 0).radius ∨ (∀ t, (γ t).radius = 0) ∧ 0 < (v 0).2.1) :
    v 0 ∈ unstableTangentSpace e.isFrame u q a (γ 0) := by
  have hn := contMDiff_direction e.isFrame u hu hu0
  obtain ⟨Q, hQ⟩ := exists_tameFamily_zero (e := e) hu hu0 (Fin 0 → ℝ)
  have hqQ : (fun ε => q + Q.map ε) = fun _ => q := by
    funext ε
    rw [hQ, LinearMap.zero_apply, add_zero]
  have hT := solvableOperator_freeOperator (e := e) hu hu0 hn
  obtain ⟨ι, B, lam, J, N, h⟩ := exists_isCoulombFlow (hT := hT) hu hu0 hq Q s
  rw [hqQ] at h
  -- the trajectory and the solution in Coulomb gauge
  obtain ⟨θ, hθ⟩ := hγ.exists_isCoulombGauge hu hu0
  obtain ⟨x, -, -, -, -, hx, -⟩ := hθ.exists_isCoulombPath hu hu0 hq hγ (hT := hT)
  obtain ⟨⟨θ₀, θ₁, hθ₀, hθ₁, hl₀, hl₁⟩, c, c', y, y', hac, hbc, hy, hy', hxl, hyh, hyh'⟩ :=
    h.exists_isFlowLine_of_isCoulombGauge hu hu0 (fun _ => hq) (ε := 0)
      (fun c h => h.elim (fun h => hc c h.1) fun h => hc c h.1) hγ
      (hs.imp And.left fun h => ⟨h.1, h.2.1⟩) hθ hx
  obtain ⟨f, w, V, g, hf, hf0, hw, hVT, hVd, hVw, hg, hV0⟩ :=
    h.exists_isCoulombVariation_of_halfSolution hu hu0 hq hγ hs hr hx hxl hyh hyh' hθ₀ hθ₁ hl₀ hl₁
      hvT hv hv0 hvl
  have hJ := h.isCircleAction_phase hu0
  have hU {c : BlownUp Y} (hc : IsConfiguration e.toFun c) {x : FrameFields e.isFrame SpinorPair}
      (hx : ⇑x = extendedSection (0, c.toPair)) : J (hT.embed 2 x) ≠ 0 := fun h0 => by
    rw [h.apply_embed_eq_zero_iff hu0, hx, LinearEquiv.symm_apply_apply] at h0
    exact smul_ne_zero (by linarith [hc.2.1]) (spinor_ne_zero hc) h0
  have hNJ (θ : ℝ) (x : Completion (FrameFields e.isFrame SpinorPair)) (hx : x ∈ {x | J x ≠ 0}) :
      rotate J θ x ∈ {x | J x ≠ 0} ∧ N 0 0 (rotate J θ x) = rotate J θ (N 0 0 x) := by
    refine ⟨fun h0 => hx (norm_eq_zero.1 ?_), h.apply_rotate hu0 hu (fun _ => hq) 0 0 θ hx⟩
    rw [← hJ.norm_rotate θ, hJ.rotate_comm, h0, norm_zero]
  have hf₀ (t : ℝ) (ht : t ≤ 0) : f t = 0 := by
    rcases ht.eq_or_lt with rfl | ht
    · refine hT.embed_injective 0 (tendsto_nhds_unique
        (((hf 0).continuous.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Iio 0))) ?_)
      rw [map_zero]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hf0 t fun h => h.1.not_gt ht, map_zero]
    · exact hf0 t fun h => h.1.not_gt ht
  -- the family of half-line trajectories
  obtain ⟨Z, hZ0, hZ, hZn, hZd, hZl, τ, hτ0, -, hτ, hZr⟩ := (h.isScaleField 0).exists_halfLines
    (hasSmoothCore_freeOperator hu hu0 hn hT) h.exists_finset hJ h.apply_inclusion hNJ hxl
    (fun t h0 => hx.spinor_ne_zero hn hu0 hγ.2.1 t
      ((h.apply_embed_eq_zero_iff hu0 2 (x t)).1 h0)) (hU hac.1.1 hy) (hU hbc.1.1 hy') hyh hyh'
    (fun f => h.exists_isLinearSolution_of_isRegularWithin hu hu0 hq hγ hs hr hx hxl hyh hyh' f) hf
    hf₀ ((eventually_gt_atTop 1).mono fun t ht => hf0 t fun h => h.2.not_gt ht) hw
  obtain ⟨Γ, hΓ0, hΓV, hΓs, hΓ1, hΓe, hΓl, hΓr⟩ := h.exists_pointFamily hu hu0 (ε := 0) hq hγ.2.1 hx
    hVw hVd.1.2 (hs.imp And.left fun h => ⟨h.1, h.2.1, by rw [h.2.2] at hVT; exact hVT⟩) hac.1.1 hy
    hZ0 hZ hZn hZd hZl hτ0 hτ hZr
  have h1 := curveVelocity_mem_unstableTangentSpace (a := a) hu hu0 hq hΓs hΓ1 hΓe (fun r => by
      obtain ⟨g, hg, hl⟩ := hΓl r
      exact ⟨_, hac.gauge hu hu0 hq hg, hl⟩) (by
      obtain ⟨c, z, hc, ⟨k, hk, rfl⟩, hz⟩ := hVd.2.1
      obtain ⟨c', hc', h'⟩ := hγ.2.2.2.1
      rw [hc.unique h'] at hz
      simp only [hΓV]
      exact exists_tangentInner_le_of_tendsToTangent e.isFrame hVd.1.1
        (isSmoothField_gaugeDirection e.isFrame hn hc'.1.1.1 hk) hz) (by
      rw [hΓ0, hΓV, hV0]
      refine hp.imp (fun h => hΓr h) (.imp_right fun h => ⟨h.1, h.2.trans_eq ?_⟩)
      simp [gaugeDirection])
  rw [hΓV, hΓ0, hV0] at h1
  exact (Submodule.add_mem_iff_left _ (gaugeDirection_mem_unstableTangentSpace hu hu0 hq
    hγ.isHalfTrajectory.1 hg)).1 h1

end MonopoleFloer
