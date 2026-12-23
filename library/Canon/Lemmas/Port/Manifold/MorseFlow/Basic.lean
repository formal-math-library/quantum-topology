import Canon.Lemmas.Port.Notions.Manifold.Morse
import Canon.Lemmas.Port.Notions.Manifold.Orientation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Canon.Lemmas.Port.Notions.Manifold.Oriented
import Mathlib.Geometry.Manifold.IntegralCurve.Basic

/-!
# Flows with linear zeros and their splitting of a three-manifold

What the proof of the existence of surgery presentations uses of a gradient-like field: every
orbit runs between zeros at which the field is linear in a chart, there is one source and one
sink, and the descending branches of the saddles of index one end at the source, the ascending
branches of those of index two at the sink. No function and no ordering of critical values is
needed: the two graphs of branches already cut the manifold into a product of a surface and a line.

## Main definitions

* `IsFlowOf φ X`: `φ` is the smooth global flow of the vector field `X`;
* `IsLinearZero X p i`: in a chart centred at `p` the field is linear with `i` rates `-1` and
  the others `1`;
* `LinearZeroFlow M`: a flow whose orbits run between finitely many linear zeros;
* `LinearZeroFlow.HasBranchesToExtrema`: saddle branches end at sources and at sinks;
* `HeegaardFlow M`: such a flow with one source and one sink.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Port

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- `φ` is the flow of the vector field `X`, defined and smooth for all times. -/
structure IsFlowOf [IsManifold (𝓡 n) ∞ M] (φ : ℝ → M → M) (X : M → EuclideanSpace ℝ (Fin n)) :
    Prop where
  contMDiff : ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ fun p : ℝ × M => φ p.1 p.2
  map_zero : ∀ x, φ 0 x = x
  map_add : ∀ s t x, φ (s + t) x = φ s (φ t x)
  isIntegralCurve : ∀ x, IsMIntegralCurve (I := 𝓡 n) (fun t => φ t x) fun y => X y

end Port
