/-
The rigidity of the deformed structures of a fundamental shadow link.
-/
import Canon.Lemmas.Hyperbolic.Branched.Comparison
import Canon.Lemmas.Topology.FundamentalShadowLink.ModelMap
import Canon.Lemmas.Topology.FundamentalShadowLink.PeripheryFromModel
import Canon.Lemmas.Topology.FundamentalShadowLink.Realisation


/-!
# Rigidity of the deformed structures

For small parameters every complete cone metric realises the peripheral structure, as the block
model does, so the two holonomies are conjugate.  The developing map of the model then lifts to a
homeomorphism of the universal covers, and the volume of the metric is that of the model.

## Main results

* `FundamentalShadowLink.eventually_metricVolume_eq`, `eventually_metricVolume_le`.
-/

noncomputable section

open Set Topology Filter Hyperbolic Hyperbolic.Branched
open Hyperbolic (deformedLinkVolume)

namespace FundamentalShadowLink

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- **Rigidity**: all complete cone metrics with small parameters have the volume of a model. -/
theorem eventually_metricVolume_eq :
    ∀ᶠ a in 𝓝 (0 : ConnectedComponents D.link → ℝ), ∀ (B : D.BlockModel a)
      (m : MetricSpace (D.Punctured a)),
      m.toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype →
      @CompleteSpace _ m.toUniformSpace →
      @IsConeManifold _ m {y | (y : D.Space) ∈ D.link} (deformedLinkVolume.angle D.link a) →
        @deformedVolume.metricVolume _ B.metric = @deformedVolume.metricVolume _ m := by
  have := D.compactSpace_space
  have := D.finite_components
  have hsmall : ∀ᶠ a in 𝓝 (0 : ConnectedComponents D.link → ℝ),
      ∀ c, |a c| ≤ Real.exp (-10000) / 80 := eventually_all.2 fun c =>
    ((continuous_apply c).abs.tendsto' 0 0 (by simp)).eventually (Iic_mem_nhds (by positivity))
  filter_upwards [D.eventually_exists_semiconjBy, hsmall] with a hconj ha
  intro B m htop hcomplete hconem
  obtain ⟨Y, _, e, -, _, hcone, hvol⟩ := D.exists_copy m htop hcomplete hconem
  have hcone₀ := B.isConeManifold_space
  have hsm := hasSmoothChart_smoothInclusion e hcone
  obtain ⟨E, _, p, hp, hsurj, _⟩ := exists_universalCover e hsm
  have := hp.locallyPathConnectedSpace
  have : Nonempty E := inferInstanceAs (Nonempty E)
  have h := isLiftCover e hsm hp hsurj
  have h₀ := isLiftCover B.toSpace (hasSmoothChart_smoothInclusion B.toSpace hcone₀) hp hsurj
  obtain ⟨ι, ⟨P⟩⟩ := D.exists_periphery hp hsurj
  obtain ⟨dev, hdev⟩ := exists_dev h
  obtain ⟨dev₀, hdev₀⟩ := exists_dev h₀
  obtain ⟨ρ, En, t, hR, hperm, -, -⟩ := Periphery.exists_isRealisation hcone hsurj h P hdev ha
  obtain ⟨ρ₀, En₀, t₀, hR₀, -, -, -⟩ :=
    Periphery.exists_isRealisation hcone₀ hsurj h₀ P hdev₀ ha
  obtain ⟨c, hc⟩ := hconj B P _ _ ρ₀ ρ _ _ _ _ En₀ En t₀ t hR₀ hR
  obtain ⟨F, hFdeck, hFdev⟩ := exists_homeomorph_dev_eq hdev hsurj P hR hperm B hdev₀ (ρ₀ := ρ₀)
    (fun φ x => by
      exact (LiftedSpace.extend_coe hdev₀ (φ.1 x)).symm.trans
        ((congrArg (LiftedSpace.extend dev₀) (deckHom_coe h₀ φ x)).symm.trans
          ((hR₀.equivariant φ _).trans (congrArg (ρ₀ φ) (LiftedSpace.extend_coe hdev₀ x))))) hc
  rw [hvol]
  show hausdorffVolume 3 B.Space = hausdorffVolume 3 Y
  have hF : ∀ x y, (smoothInclusion B.toSpace ∘ p) x = (smoothInclusion B.toSpace ∘ p) y ↔
      (smoothInclusion e ∘ p) (F x) = (smoothInclusion e ∘ p) (F y) := fun x y => by
    have key : ∀ u v, (smoothInclusion e ∘ p) u = (smoothInclusion e ∘ p) v ↔ p u = p v :=
      fun u v => (isOpenEmbedding_smoothInclusion e).injective.eq_iff
    rw [key, Function.comp_apply, Function.comp_apply,
      (isOpenEmbedding_smoothInclusion B.toSpace).injective.eq_iff]
    constructor <;> intro hxy
    · obtain ⟨φ, hφ⟩ := PieceLift.exists_deck hp x y hxy
      rw [← hφ, hFdeck]
      exact (congrFun φ.2 _).symm
    · obtain ⟨φ, hφ⟩ := PieceLift.exists_deck hp (F x) (F y) hxy
      rw [← hFdeck] at hφ
      rw [← F.injective hφ]
      exact (congrFun φ.2 _).symm
  have hdev₀' : ∀ x, ∃ U ∈ 𝓝 x, ∀ q ∈ U, ∀ q' ∈ U, dist (c (dev₀ q)) (c (dev₀ q')) =
      dist ((smoothInclusion B.toSpace ∘ p) q) ((smoothInclusion B.toSpace ∘ p) q') := fun x => by
    obtain ⟨U, hU, hd⟩ := hdev₀ x
    exact ⟨U, hU, fun q hq q' hq' => by rw [c.dist_eq]; exact hd q hq q' hq'⟩
  have : SecondCountableTopology Y := (e.symm.trans B.toSpace).secondCountableTopology
  refine le_antisymm
    (hausdorffVolume_le_of_dev_eq h₀ h (range_smoothInclusion_comp B.toSpace hsurj)
      (fun y hy => (hcone₀.2 y hy).2) F hF hdev₀' hdev hFdev)
    (hausdorffVolume_le_of_dev_eq h h₀ (range_smoothInclusion_comp e hsurj)
      (fun y hy => (hcone.2 y hy).2) F.symm (fun x y => ?_) hdev hdev₀' fun x => ?_)
  · rw [hF, F.apply_symm_apply, F.apply_symm_apply]
  · rw [← hFdev, F.apply_symm_apply]

/-- No complete cone metric with small parameters has less volume than a model. -/
theorem eventually_metricVolume_le :
    ∀ᶠ a in 𝓝 (0 : ConnectedComponents D.link → ℝ), ∀ (B : D.BlockModel a)
      (m : MetricSpace (D.Punctured a)),
      m.toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype →
      @CompleteSpace _ m.toUniformSpace →
      @IsConeManifold _ m {y | (y : D.Space) ∈ D.link} (deformedLinkVolume.angle D.link a) →
        @deformedVolume.metricVolume _ B.metric ≤ @deformedVolume.metricVolume _ m :=
  D.eventually_metricVolume_eq.mono fun _ h B m h1 h2 h3 => (h B m h1 h2 h3).le

end FundamentalShadowLink
