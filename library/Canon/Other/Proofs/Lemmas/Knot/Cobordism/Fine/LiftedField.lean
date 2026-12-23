import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.Chart
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The lift of the time to a cobordism

On a compact set of regular points inside the slab a field tangent to the cobordism advances the
time at unit speed.

## Main results

* `LinkCobordism.exists_liftedField`.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff Manifold

namespace Canon.LinkCobordism

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

variable {L₀ L₁ : Link} (T : LinkCobordism L₀ L₁)

/-- A compact set inside the open slab without critical points of the cobordism carries a field
of compact support that is tangent to the cobordism, vanishes outside the open slab and advances
the time at unit speed on the set. -/
theorem exists_liftedField {K : Set SpaceTime} (hK : IsCompact K)
    (hKin : ∀ p ∈ K, p.2 ∈ Ioo (0 : ℝ) 1) (hreg : ∀ p ∈ K, ¬ T.IsCriticalPoint p) :
    ∃ V : SpaceTime → SpaceTime, ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧
      (∀ p ∈ T.carrier, V p ∈ tangentSpan T.carrier p) ∧
      (∀ p : SpaceTime, p.2 ∉ Ioo (0 : ℝ) 1 → V p = 0) ∧ ∀ p ∈ K, (V p).2 = 1 := by
  classical
  obtain ⟨n, θ, hθ⟩ := T.exists_surfaceCharts
  let P : SpaceTime → Set SpaceTime := fun p =>
    {v | (p ∈ T.carrier → v ∈ tangentSpan T.carrier p) ∧ (p ∈ K → v.2 = 1) ∧
      (p.2 ∉ Ioo (0 : ℝ) 1 → v = 0)}
  have hP : ∀ p, Convex ℝ (P p) := fun p v hv w hw a b _ _ hab =>
    ⟨fun h => Submodule.add_mem _ (Submodule.smul_mem _ _ (hv.1 h))
      (Submodule.smul_mem _ _ (hw.1 h)),
      fun h => by simp [hv.2.1 h, hw.2.1 h, hab],
      fun h => by simp [hv.2.2 h, hw.2.2 h]⟩
  have hO : IsOpen {p : SpaceTime | p.2 ∈ Ioo (0 : ℝ) 1} := isOpen_Ioo.preimage continuous_snd
  have hloc : ∀ q, ∃ U ∈ 𝓝 q, ∃ v : SpaceTime → SpaceTime,
      ContMDiffOn 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞ v U ∧ ∀ p ∈ U, v p ∈ P p := by
    intro q
    by_cases hqK : q ∈ K
    swap
    · exact ⟨Kᶜ, hK.isClosed.isOpen_compl.mem_nhds hqK, fun _ => 0, contMDiffOn_const,
        fun p hp => ⟨fun _ => zero_mem _, fun h => absurd h hp, fun _ => rfl⟩⟩
    by_cases hqT : q ∈ T.carrier
    swap
    · exact ⟨T.carrierᶜ ∩ {p | p.2 ∈ Ioo (0 : ℝ) 1},
        (T.isCompact.isClosed.isOpen_compl.inter hO).mem_nhds ⟨hqT, hKin q hqK⟩,
        fun _ => ((0 : R3), (1 : ℝ)), contMDiffOn_const,
        fun p hp => ⟨fun h => absurd h hp.1, fun _ => rfl, fun h => absurd hp.2 h⟩⟩
    obtain ⟨i, hi⟩ := hθ q hqT (hKin q hqK)
    obtain ⟨hy, hback⟩ := (θ i).right_inv q hi hqT
    obtain ⟨u, hu⟩ : ∃ u, (fderiv ℝ (θ i).toFun ((θ i).inv q) u).2 ≠ 0 := by
      have h := hreg q hqK
      simp only [IsCriticalPoint, hqT, true_and, not_forall] at h
      obtain ⟨v, hv, hv2⟩ := h
      rw [← hback, (θ i).tangentSpan_eq hy] at hv
      obtain ⟨u, rfl⟩ := hv
      exact ⟨u, hv2⟩
    let w : SpaceTime → SpaceTime := fun p => fderiv ℝ (θ i).toFun ((θ i).inv p) u
    let U₀ : Set SpaceTime := ((θ i).source ∩ (θ i).inv ⁻¹' (θ i).dom) ∩ {p | p.2 ∈ Ioo (0 : ℝ) 1}
    have hU₀ : IsOpen U₀ :=
      ((θ i).contDiffOn_inv.continuousOn.isOpen_inter_preimage (θ i).isOpen_source
        (θ i).isOpen_dom).inter hO
    have hw : ContDiffOn ℝ ∞ w U₀ :=
      (((θ i).contDiffOn_toFun.fderiv_of_isOpen (θ i).isOpen_dom (by simp)).comp
        ((θ i).contDiffOn_inv.mono fun p hp => hp.1.1) fun p hp => hp.1.2).clm_apply
          contDiffOn_const
    have hU : IsOpen (U₀ ∩ (fun p => (w p).2) ⁻¹' {0}ᶜ) :=
      hw.continuousOn.snd.isOpen_inter_preimage hU₀ isOpen_compl_singleton
    refine ⟨_, hU.mem_nhds ⟨⟨⟨hi, hy⟩, hKin q hqK⟩, hu⟩, fun p => ((w p).2)⁻¹ • w p, ?_,
      fun p hp => ⟨fun hpT => ?_, fun _ => ?_, fun h => absurd hp.1.2 h⟩⟩
    · rw [contMDiffOn_iff_contDiffOn]
      exact ((hw.mono inter_subset_left).snd.inv fun p hp => hp.2).smul
        (hw.mono inter_subset_left)
    · refine Submodule.smul_mem _ _ ?_
      obtain ⟨hy', hp'⟩ := (θ i).right_inv p hp.1.1.1 hpT
      rw [← congrArg (tangentSpan T.carrier) hp', (θ i).tangentSpan_eq hy']
      exact ⟨u, rfl⟩
    · simp [inv_mul_cancel₀ (show (w p).2 ≠ 0 from hp.2)]
  obtain ⟨V, hV⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, SpaceTime) hP hloc
  -- cut off outside a ball about the set
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_ball_lt 0 0
  let β : ContDiffBump (0 : SpaceTime) := ⟨R, R + 1, hR, by linarith⟩
  refine ⟨fun p => β p • V p, β.contDiff.smul V.contMDiff.contDiff,
    β.hasCompactSupport.smul_right, fun p hp => Submodule.smul_mem _ _ ((hV p).1 hp),
    fun p hp => by simp [(hV p).2.2 hp], fun p hp => ?_⟩
  show (β p • V p).2 = 1
  rw [β.one_of_mem_closedBall (Metric.ball_subset_closedBall (hKR hp))]
  simpa using (hV p).2.1 hp

end Canon.LinkCobordism
