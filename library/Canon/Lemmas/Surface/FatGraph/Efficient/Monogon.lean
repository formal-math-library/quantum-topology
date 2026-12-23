/-
One-pronged punctures of an efficient fat map.
-/
import Canon.Lemmas.Surface.FatGraph.Efficient.Data
import Canon.Lemmas.Surface.FatGraph.Space
import Mathlib.Topology.Order.Basic

/-!
# Punctures and monogons

The punctures of the thickened blown up graph are reached along the strips, one for each boundary
cycle.  With gluing data a puncture is a monogon when its boundary cycle has only one cusp and a
single chord at every other corner, or, for a puncture on the graph, when a chord goes all the
way round it.

These are auxiliary definitions; none of them is a notion of a source.

* `Surface.FatGraph.TendsTo`: the strips of the cycle of a dart run into a point.
* `Surface.FatGraph.FatMap.GluingData.IsMonogonFace`: a cycle whose puncture has one prong.
* `Surface.FatGraph.FatMap.GluingData.IsMonogon`: the puncture of the cycle is one-pronged.
-/

noncomputable section

open Filter
open scoped Topology

namespace Surface

namespace FatGraph

variable {G : FatGraph}

/-- In a space into which the thickening is mapped, the strips of the boundary cycle of `d` run
into the point `q`. -/
def TendsTo {X : Type*} [TopologicalSpace X] (θ : G.Thickening → X) (d : G.Dart) (q : X) :
    Prop :=
  ∀ (n : ℕ) (t : unitInterval),
    Tendsto (fun y : NNReal => θ (Thickening.mk (G.next^[n] d) t y)) atTop (𝓝 q)

/-- Two darts lie on one boundary cycle. -/
def SameFace (G : FatGraph) (d e : G.Dart) : Prop :=
  ∃ n : ℕ, G.next^[n] d = e

namespace FatMap.GluingData

variable {g : FatMap G G}

/-- The boundary cycle of `e` has one cusp only and no other corner with more than one chord. -/
def IsMonogonFace (D : g.GluingData) (e : G.Dart) : Prop :=
  (∀ c ∈ D.cusps, ∀ c' ∈ D.cusps, G.SameFace e c → G.SameFace e c' → c = c') ∧
    ∀ c, G.SameFace e c → c ∉ D.cusps → (D.chain (G.τ c)).length = 1

/-- The puncture of the boundary cycle of `d` has one prong: the cycle is a monogon, or the
puncture is a marked vertex and a chord goes all the way round it. -/
def IsMonogon (D : g.GluingData) : G.blowUp.Dart → Prop
  | .inl e => D.IsMonogonFace e
  | .inr (u, true) => D.IsMonogonFace (G.σ u.1)
  | .inr (u, false) => ∃ a, G.SameVertex u.1 a ∧ 0 < D.x a (G.valence a)

end FatMap.GluingData

end FatGraph

end Surface

end
