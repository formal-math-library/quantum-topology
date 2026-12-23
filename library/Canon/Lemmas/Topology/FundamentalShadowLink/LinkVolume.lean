/-
The deformed volume of a fundamental shadow link is that of a block model.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.DeformedVolume

/-!
# The deformed volume of a fundamental shadow link

## Main results

* `FundamentalShadowLink.eventually_deformedLinkVolume_eq_metricVolume`: for small parameters the
  deformed volume is the volume of a block model.
-/

open Filter Hyperbolic
open scoped Topology

namespace FundamentalShadowLink

/-- **For small parameters the deformed volume is that of a block model.** -/
theorem eventually_deformedLinkVolume_eq_metricVolume {g : ℕ} (D : FundamentalShadowLink g) :
    ∀ᶠ a in 𝓝 (0 : ConnectedComponents D.link → ℝ), ∀ B : D.BlockModel a,
      deformedLinkVolume D.link a = @deformedVolume.metricVolume _ B.metric :=
  D.eventually_deformedLinkVolume_eq

end FundamentalShadowLink
