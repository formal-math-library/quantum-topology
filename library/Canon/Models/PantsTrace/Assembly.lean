import Canon.Models.PantsTrace.Atlas
import Canon.Models.PantsTrace.Ends
import Canon.Models.PantsTrace.Orientation
import Canon.Models.PantsTrace.Core
import Canon.Models.PantsTrace.Cylinder.Close
import Canon.Models.PantsTrace.Cylinder.Phi

open Set ClosedOrientedManifold PlaneCircles

namespace PantsTrace

/-- The angle `cylΦ` of the cylinder, with the clauses of `PhiData`. One constant of `cylΦ`,
`bumpBound` (a bound for `|β'|`), is `Classical.choose` of a proved bound. -/
noncomputable def phiData : PhiData where
  Φ := cylΦ
  periodic := cylΦ_periodic
  strictMono _ ht := strictMono_cylΦ ht
  continuous := continuous_cylΦ
  zero := cylΦ_zero
  one := cylΦ_one
  contDiffAt _ _ _ h := contDiffAt_cylΦ (h.imp_left ne_of_lt)
  deriv_pos _ _ ht h := deriv_cylΦ_pos ht (h.imp_left ne_of_lt)

end PantsTrace
