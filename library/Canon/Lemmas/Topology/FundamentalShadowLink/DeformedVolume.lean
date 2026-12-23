/-
The deformed volume of a fundamental shadow link.
-/
import Canon.Lemmas.Hyperbolic.LinkStructure.ConeStructure
import Canon.Lemmas.Hyperbolic.LinkStructure.OfConeManifold
import Canon.Lemmas.Topology.FundamentalShadowLink.CuspMeridian
import Canon.Lemmas.Topology.FundamentalShadowLink.VolumeRigidity

/-!
# The deformed volume of a fundamental shadow link

The block model is the completion of a deformed structure on the complement of the link, and by
rigidity all deformed structures with small parameters have its volume.

## Main results

* `FundamentalShadowLink.BlockModel.exists_isDeformedLinkStructure`.
* `FundamentalShadowLink.eventually_deformedLinkVolume_eq`.
-/

noncomputable section

open Set Topology Filter Hyperbolic

namespace FundamentalShadowLink

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- The cusps are closed. -/
theorem isClosed_cusps (a : ConnectedComponents D.link → ℝ) :
    IsClosed (deformedLinkVolume.cusps D.link a) := by
  have := D.finite_components
  have h : deformedLinkVolume.cusps D.link a =
      Subtype.val '' ((ConnectedComponents.mk : D.link → _) ⁻¹' {c | a c = 0}) := by
    ext x
    exact ⟨fun ⟨h, h0⟩ => ⟨⟨x, h⟩, h0, rfl⟩, fun ⟨z, h0, hz⟩ => hz ▸ ⟨z.2, h0⟩⟩
  rw [h]
  refine D.isClosed_link.isClosedEmbedding_subtypeVal.isClosedMap _ ?_
  rw [← biUnion_preimage_singleton]
  refine (Set.toFinite _).isClosed_biUnion fun c _ => ?_
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [connectedComponents_preimage_singleton]
  exact isClosed_connectedComponent

variable {D} in
/-- **The model as a deformed structure.** -/
theorem BlockModel.exists_isDeformedLinkStructure {a : ConnectedComponents D.link → ℝ}
    (B : D.BlockModel a) : ∃ m, IsDeformedLinkStructure D.link a m ∧
      @deformedVolume.metricVolume _ m = @deformedVolume.metricVolume _ B.metric := by
  have : SecondCountableTopology ↥(deformedLinkVolume.cusps D.link a)ᶜ :=
    B.toSpace.secondCountableTopology
  have : PathConnectedSpace ↥D.linkᶜ := inferInstanceAs (PathConnectedSpace D.Complement)
  refine Hyperbolic.exists_isDeformedLinkStructure D.isClosed_link (D.isClosed_cusps a) B.metric
    B.metric_topology B.completeSpace_metric B.isConeManifold_metric ?_ fun m hm y h0 => ?_
  · rw [B.metricVolume_metric]
    exact ENNReal.ofReal_lt_top
  · obtain ⟨φ, dev, c, h1, h2, h3, h4, h5⟩ := B.exists_cusp_holonomy y.2 h0 m fun x => by
      obtain ⟨r, hr, hd⟩ := hm (toPunctured x)
      exact ⟨_, (B.toSpace.continuous.comp continuous_toPunctured).continuousAt.preimage_mem_nhds
        (Metric.ball_mem_nhds _ hr), fun z hz z' hz' => hd z z' _ _ rfl rfl hz hz'⟩
    exact ⟨φ, dev, affineMatrix 0 c, h1, h2, h3, h4, rfl, by simp [affineMatrix], h5,
      fun h => absurd rfl h⟩

/-- **The deformed volume for small parameters.** -/
theorem eventually_deformedLinkVolume_eq :
    ∀ᶠ a in 𝓝 (0 : ConnectedComponents D.link → ℝ), ∀ B : D.BlockModel a,
      deformedLinkVolume D.link a = @deformedVolume.metricVolume _ B.metric := by
  filter_upwards [D.eventually_metricVolume_eq] with a ha B
  have : SecondCountableTopology ↥(deformedLinkVolume.cusps D.link a)ᶜ :=
    B.toSpace.secondCountableTopology
  refine le_antisymm ?_ (le_iInf fun ⟨m, hm⟩ => ?_)
  · obtain ⟨m, hm, hvol⟩ := B.exists_isDeformedLinkStructure
    exact hm.deformedLinkVolume_le.trans_eq hvol
  · obtain ⟨m', htop, hcomplete, -, hcone, hvol⟩ := hm.exists_isConeManifold
    exact ((ha B m' htop hcomplete hcone).trans hvol).le

end FundamentalShadowLink
