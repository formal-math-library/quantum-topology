/-
The volume of the deformed structures from the model and rigidity.
-/
import Canon.Hyperbolic.LinkConeVolume
import Canon.Lemmas.Topology.FundamentalShadowLink.ModelVolume
import Canon.Lemmas.VolumeConjecture.ShadowLinkGrowth

/-!
# The limit from rigidity

If the deformed volume is that of the model, it is the sum of the volumes of the tetrahedra, the
growth rate of the leading coefficient.

## Main result

* `FundamentalShadowLink.exists_nhds_tendsto_of_eq`.
-/

noncomputable section

open Real Filter Topology Set
open Hyperbolic (deformedLinkVolume)

namespace FundamentalShadowLink

variable {g : ℕ} {D : FundamentalShadowLink g} {a : ConnectedComponents D.link → ℝ}

variable (D) in
/-- **The theorem from rigidity.** -/
theorem exists_nhds_tendsto_of_eq
    (h : ∀ᶠ a in 𝓝 (0 : ConnectedComponents D.link → ℝ), ∀ B : D.BlockModel a,
      deformedLinkVolume D.link a = @Hyperbolic.deformedVolume.metricVolume _ B.metric) :
    ∃ U ∈ 𝓝 (0 : ConnectedComponents D.link → ℝ), ∀ a ∈ U,
      deformedLinkVolume D.link a ≠ ⊤ ∧
      ∀ b : ℕ → ConnectedComponents D.link → ℕ,
        (∀ j, Tendsto (fun n : ℕ => (b n j : ℝ) / n) atTop (𝓝 ((1 + a j) / 2))) →
        (∀ᶠ n : ℕ in atTop, D.coloredJonesLeadingAbs n (fun j => 2 * b n j) ≠ 0) ∧
          Tendsto (fun n : ℕ => 2 * π / n * log (D.coloredJonesLeadingAbs n fun j => 2 * b n j))
            atTop (𝓝 (deformedLinkVolume D.link a).toReal) := by
  have hev := h.and (D.eventually_nonempty_blockModel.and D.eventually_isHyperidealAngles)
  refine ⟨_, hev, fun a ha => ?_⟩
  obtain ⟨heq, ⟨B⟩, hang⟩ := ha
  have hvol : deformedLinkVolume D.link a = ENNReal.ofReal (∑ v, 2 * (B.tet v).volume) :=
    (heq B).trans B.metricVolume_metric
  refine ⟨hvol ▸ ENNReal.ofReal_ne_top, fun b hb => ?_⟩
  obtain ⟨h1, h2⟩ := D.tendsto_log_coloredJonesLeadingAbs_sixjTotal hang hb
  refine ⟨h1, ?_⟩
  have hpos : 0 ≤ ∑ v, 2 * (B.tet v).volume :=
    Finset.sum_nonneg fun v _ => mul_nonneg two_pos.le ENNReal.toReal_nonneg
  rw [hvol, ENNReal.toReal_ofReal hpos]
  rwa [B.sum_volume_eq_sixjTotal]

end FundamentalShadowLink
