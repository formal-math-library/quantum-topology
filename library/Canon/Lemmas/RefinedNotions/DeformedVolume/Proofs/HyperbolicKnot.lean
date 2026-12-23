/-
The deformed volume of a hyperbolic knot.
-/
import Canon.Lemmas.Hyperbolic.LinkStructure.Constant
import Canon.Lemmas.Hyperbolic.LinkStructure.SmoothLink
import Canon.Lemmas.RefinedNotions.DeformedVolume.Proofs.BoundaryMap
import Canon.Lemmas.RefinedNotions.DeformedVolume.Proofs.CommonHolonomy
import Canon.Lemmas.RefinedNotions.DeformedVolume.Proofs.VolumeRatio

/-!
# The deformed volume of a hyperbolic knot

For `a` near `0` the complement of a hyperbolic knot has a hyperbolic structure in which the
meridian has a holonomy with the eigenvalues `exp (± π i a)`, and the volume of every such structure
is the deformed volume.  The structure is complete for `a = 0`, and for `a ≠ 0` its completion is a
cone manifold.

Route: for `a = 0` by Mostow rigidity.  For `a ≠ 0` the cone metrics of angle `2π|a|` have one
holonomy, and the holonomy determines the volume.

## Main results

* `RefinedNotions.eventually_metricVolume_eq_of_isConeManifold`: the cone metrics.
* `RefinedNotions.eventually_deformedVolume_eq`: the structures on the complement.
-/

noncomputable section

open Filter Hyperbolic Set Topology
open scoped Manifold

namespace RefinedNotions

variable (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)

/-- **Cone metrics along a hyperbolic knot.** For every `a ≠ 0` near `0` the 3-sphere has a complete
cone metric of the cone angle `2π|a|` along the knot, and all of them have the deformed volume. -/
theorem eventually_metricVolume_eq_of_isConeManifold (hK : K.IsHyperbolic) : ∀ᶠ a in 𝓝[≠] (0 : ℝ),
    ∃ m₀ : MetricSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (m₀.toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype ∧
        @CompleteSpace _ m₀.toUniformSpace ∧
        @IsConeManifold _ m₀ K.carrier fun _ => 2 * Real.pi * |a|) ∧
      ∀ m : MetricSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        m.toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype →
        @CompleteSpace _ m.toUniformSpace →
        (@IsConeManifold _ m K.carrier fun _ => 2 * Real.pi * |a|) →
          @deformedVolume.metricVolume _ m = deformedVolume K.carrier a := by
  obtain ⟨S, hΓ, hS⟩ := hK
  obtain ⟨M, L, g, a, b, hc, -⟩ := exists_isCuspCoordinates_isMeridian_knot K hΓ hS
  obtain ⟨θ₀, hθ₀, h⟩ := exists_forall_isConeDevelopment K hΓ hS
  have h1 : Tendsto (fun a : ℝ => 2 * Real.pi * |a|) (𝓝[≠] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun a ha =>
      mul_pos Real.two_pi_pos (abs_pos.2 ha)⟩
    have h2 : Continuous fun a : ℝ => 2 * Real.pi * |a| := by fun_prop
    exact (h2.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  filter_upwards [h1 (eventually_exists_isConeManifold_knot K hΓ hS),
    h1 (Ioo_mem_nhdsGT (lt_min hθ₀ Real.pi_pos)), self_mem_nhdsWithin]
    with a ⟨m₀, hm₀⟩ ⟨ha, ha'⟩ (ha0 : a ≠ 0)
  rw [lt_min_iff] at ha'
  -- two of these metrics have one volume
  have key : ∀ m m' : {m : MetricSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) //
      m.toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype ∧
      @CompleteSpace _ m.toUniformSpace ∧ @IsConeManifold _ m K.carrier fun _ => 2 * Real.pi * |a|},
      @deformedVolume.metricVolume _ m.1 = @deformedVolume.metricVolume _ m'.1 := by
    have hne : K.carrier.Nonempty := ⟨_, mem_iUnion.2 ⟨0, 0, rfl⟩⟩
    have hdev := exists_isConeDevelopment hΓ hc K.isCompact_carrier hne ha'.2
    rintro ⟨m, ht, hm, hcone⟩ ⟨m', ht', hm', hcone'⟩
    obtain ⟨dev, φ, h1⟩ := hdev m ht hm hcone
    obtain ⟨dev', φ', h2⟩ := hdev m' ht' hm' hcone'
    obtain ⟨_, _, _, h3, h4⟩ := h _ m m' dev dev' φ φ' ha ha'.1 h1 h2
    exact h3.metricVolume_eq K.isCompact_carrier hne hc
      (ha'.2.trans (by linarith [Real.pi_pos])) h4
  refine ⟨m₀, hm₀, fun m ht hm hcone => ?_⟩
  rw [deformedVolume, if_neg ha0]
  exact le_antisymm (le_iInf fun m' => (key ⟨m, ht, hm, hcone⟩ m').le)
    (iInf_le_of_le ⟨m, ht, hm, hcone⟩ le_rfl)

/-- **The deformed volume of a hyperbolic knot.** For every `a` near `0` there is a hyperbolic
metric on the complement in which the meridian has a holonomy with the eigenvalues `exp (± π i a)`,
and every such metric has the deformed volume. -/
theorem eventually_deformedVolume_eq (hK : K.IsHyperbolic) : ∀ᶠ a in 𝓝 (0 : ℝ),
    (∃ m, IsDeformedLinkStructure K.carrier (fun _ => a) m) ∧
    ∀ m, IsDeformedLinkStructure K.carrier (fun _ => a) m →
      @deformedVolume.metricVolume _ m = deformedVolume K.carrier a := by
  have : PathConnectedSpace ↥K.carrierᶜ :=
    isPathConnected_iff_pathConnectedSpace.1 K.isPathConnected_compl_carrier_sphere
  rw [← nhdsNE_sup_pure, eventually_sup, eventually_pure]
  refine ⟨?_, ?_, fun m hm => ?_⟩
  · filter_upwards [eventually_metricVolume_eq_of_isConeManifold K hK, self_mem_nhdsWithin]
      with a ⟨m₀, ⟨ht, hm, hcone⟩, h⟩ (ha0 : a ≠ 0)
    refine ⟨?_, fun m hm => ?_⟩
    · obtain ⟨m, h, -⟩ := exists_isDeformedLinkStructure_const K.isClosed_carrier ha0 m₀ ht hm
        hcone (@metricVolume_lt_top _ m₀ (by rw [ht]; infer_instance) _ _ hcone)
      exact ⟨m, h⟩
    · obtain ⟨m', h1, h2, h3, h4⟩ := hm.exists_isConeManifold_const ha0
      exact h4.symm.trans (h m' h1 h2 h3)
  · obtain ⟨S, hΓ, hS⟩ := hK
    obtain ⟨m, hm, -⟩ := S.exists_isDeformedLinkStructure K.isClosed_carrier
      (fun y => K.exists_chart_axis) hΓ hS.ne
    exact ⟨m, hm⟩
  · obtain ⟨S, hS⟩ := hm.exists_volume_eq
    rw [deformedVolume, if_pos rfl, ← hS]
    exact le_antisymm (le_iInf fun S' => (S.volume_eq_of_isOrientableManifold S'
      K.isOrientableManifold_complement (hS.trans_lt hm.2.2.2.1)).ge) (iInf_le _ S)

end RefinedNotions
