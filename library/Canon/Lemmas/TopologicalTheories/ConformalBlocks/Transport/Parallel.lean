/-
Parallel transport of vacua.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Flat
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Charts
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.FlatFamily
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.HolomorphicDimension
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Horizontal

/-!
# Parallel transport

The smooth families of pointed curves have transport charts, the connection is flat on the vacua
of those over the plane, and all pointed curves on a marked surface have vacua of one dimension.
So the vacua have parallel transport.

## Main results

* `FarTopology.ConformalBlocks.hasParallelTransport`.
-/

noncomputable section

open BordismB

namespace FarTopology.ConformalBlocks

variable {N : ℕ} {K : ℕ} {S : MarkedSurface}

/-- **The vacua have parallel transport** on every labelled marked surface. -/
theorem hasParallelTransport (hN : 2 ≤ N) (l : S.points → Weight N K) :
    HasParallelTransport hN l where
  exists_horizontal {m} {c} hc t₀ v hv := by
    classical
    exact exists_isHorizontal_vacua (c := c) hc
      (PointedCurve.isSmoothFamily_iff_isSmoothPath.2 hc).hasTransportCharts
      (fun s t => finrank_vacua_eq_of_pointedCurves hN (c s) (c t) l) t₀ hv
  eq_of_horizontal {m} {c} hc {Φ Ψ} hΦv hΦ hΨv hΨ {t₀} h₀ t := by
    classical
    exact congrFun (isHorizontal_vacua_unique (c := c) hc
      (PointedCurve.isSmoothFamily_iff_isSmoothPath.2 hc).hasTransportCharts hΦv hΦ hΨv hΨ h₀) t
  horizontal_square {m} {H} hH {Φ} hv ht {t₀} h₀ t := by
    classical
    exact isHorizontal_fst_of_square
      (fun t => hH.isSmoothPath_comp (contDiff_id.prodMk contDiff_const))
      (fun s => hH.isSmoothPath_comp (contDiff_const.prodMk contDiff_id)) hH.hasTransportCharts
      (hH.isFlatOnVacua hN l) hv ht h₀ t

end FarTopology.ConformalBlocks

end
