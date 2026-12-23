import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.EdgeMap
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.Site

/-!
# The edges at the feet of the bridge

In a site the bridge joins an edge of the circle `y = 0` to an edge of the circle `y = 3`. The two
darts by which the slide of the map of the system is named are the left end of the first edge,
above it, and the right end of the second, below it; both quadrants are odd.

## Main definitions

* `Canon.Floer.Heegaard.CurveSystem.SlideSite.AreEnds`: two darts are these ends.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.Floer.Heegaard.CurveSystem.SlideSite

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {m k : ℕ} {H : CurveSystem S m k} {o : ManifoldOrientation (𝓡 2) S}

/-- The frame has the site's bands along the two circles; `t` is at an end of the edge through
the lower foot of the bridge, on the side of the bridge, and `e` at an end of the edge through
the upper foot, also on that side; of the two ends the parities pick the left and the right. -/
structure AreEnds (site : H.SlideSite o) (F : H.CurveFrame o) (t e : H.Dart) : Prop where
  band_src : F.band false site.src = site.levelBand 0
  band_over : F.band false site.over = site.levelBand 3
  onEdge_src : F.OnEdge false site.src 0 true t
  onEdge_over : F.OnEdge false site.over 0 false e
  mod_two_src : t.2.val % 2 = 1
  mod_two_over : e.2.val % 2 = 1

end Canon.Floer.Heegaard.CurveSystem.SlideSite

end
