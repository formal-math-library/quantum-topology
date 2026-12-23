/-
Connected pieces of a subset of a space: images of preconnected sets and discs with part of
their rim.
-/
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Connected pieces of a subset

* `IsPreconnected.connectedComponents_mk_eq_of_mapsTo`: a continuous map that sends a
  preconnected set `A` into a set `R` sends any two points of `A` to the same connected
  component of `R`.
* `Metric.isConnected_of_ball_subset_of_subset_closedBall`: in a subset `D` of a real normed
  space, a set between an open ball contained in `D` and the closed ball of the same centre and
  radius is connected.
-/

open Set Topology

/-- A continuous map that sends a preconnected set `A` into a set `R` sends any two points of
`A` to the same connected component of the subspace `R`. -/
theorem IsPreconnected.connectedComponents_mk_eq_of_mapsTo {X S : Type*} [TopologicalSpace X]
    [TopologicalSpace S] {q : X → S} (hq : Continuous q) {A : Set X} (hA : IsPreconnected A)
    {R : Set S} (hAR : MapsTo q A R) {a b : X} (ha : a ∈ A) (hb : b ∈ A) :
    (ConnectedComponents.mk ⟨q a, hAR ha⟩ : ConnectedComponents ↥R) =
      ConnectedComponents.mk ⟨q b, hAR hb⟩ := by
  have : PreconnectedSpace ↥A := Subtype.preconnectedSpace hA
  have hψ : Continuous fun z : ↥A => (⟨q z, hAR z.2⟩ : ↥R) :=
    (hq.comp continuous_subtype_val).subtype_mk _
  refine ConnectedComponents.coe_eq_coe'.2 ?_
  exact (isPreconnected_range hψ).subset_connectedComponent ⟨⟨b, hb⟩, rfl⟩ ⟨⟨a, ha⟩, rfl⟩

/-- In a subset `D` of a real normed space, a set `A` that contains the open ball of centre `c`
and radius `r > 0`, itself contained in `D`, and that lies in the closed ball of the same centre
and radius, is connected: an open disc together with any part of its rim. -/
theorem Metric.isConnected_of_ball_subset_of_subset_closedBall {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set E} {c : E} {r : ℝ} (hr : 0 < r)
    (hD : Metric.ball c r ⊆ D) {A : Set ↥D} (h₁ : ∀ z : ↥D, dist (z : E) c < r → z ∈ A)
    (h₂ : ∀ z ∈ A, dist (z : E) c ≤ r) : IsConnected A := by
  have himage : (Subtype.val : ↥D → E) '' {z : ↥D | dist (z : E) c < r} = Metric.ball c r := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · exact fun hw => ⟨⟨w, hD hw⟩, hw, rfl⟩
  have hB : IsConnected {z : ↥D | dist (z : E) c < r} := by
    refine ⟨⟨⟨c, hD (Metric.mem_ball_self hr)⟩, by simpa using hr⟩, ?_⟩
    rw [← IsInducing.subtypeVal.isPreconnected_image, himage]
    exact (convex_ball c r).isPreconnected
  refine hB.subset_closure (fun z hz => h₁ z hz) fun z hz => ?_
  rw [closure_subtype, himage, closure_ball c hr.ne']
  exact h₂ z hz
