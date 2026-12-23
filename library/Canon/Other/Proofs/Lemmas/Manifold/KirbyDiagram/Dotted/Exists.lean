import Canon.Other.Proofs.Lemmas.Knot.KnotFramingNumber
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.Data
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.ModelCorner
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.ModelSurgery

/-!
# Existence of dotted balls in low parts

The model with `k` pairs has a dotted ball over the standard unlink with the framings zero, so the
low part of every low system over `k` saddles in dimension four has one.

## Main results

* `Canon.DottedModel.exists_isModelData`;
* `Canon.IsLowSystem.exists_isDottedData`.
-/

noncomputable section

open Set Filter Real Metric
open scoped ContDiff Topology Manifold

namespace Canon

open FlowHandle

namespace DottedModel

/-- The model with `k` pairs has a dotted ball. -/
theorem exists_isModelData (k : ℕ) : ∃ U Δ τ C s, IsModelData k U Δ τ C s := by
  obtain ⟨⟨L, v, hv⟩, rfl : L = Link.unlink k, h0⟩ :=
    SpatialFramedLink.exists_toLink_eq_framingNumber (Link.unlink k) 0
  refine ⟨⟨Link.unlink k, v, hv⟩, fun i => SampleDiscs.shiftedDisc ((i : ℕ) : ℝ),
    fun i => tube i, corner k, fun i => solidTorus i, rfl, rfl, h0, isSpanningDiscs_shiftedDisc,
    ?_, sphereImage_unlink, isOpen_modelBall k, fun x hx => corner_smooth hx, injOn_corner k _,
    image_corner_dottedBall k, fun x h h' => corner_collar h h', isFlowSurgery_flow,
    ⟨exp (-5), exp_pos _, fun i w => ⟨(solidTorus_away (k := k) i w).1,
      (solidTorus_away (k := k) i w).2.2⟩⟩, fun x hx hx0 hn => mem_surgeryOrbits hx hx0 hn,
    fun i t j => not_tendsto_lowPair_core i t j⟩
  rw [show SpatialFramedLink.framingNumber ⟨Link.unlink k, v, hv⟩ = 0 from funext h0]
  exact hasTubeFramings_tube

end DottedModel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {p : M}
  {k : ℕ} {v : Fin k → M}

/-- The low part of a low system over `k` saddles has a dotted ball with `k` components; the orbits
crossing its section or through a core are those of the low part other than the source and those
into the saddles. -/
theorem IsLowSystem.exists_isDottedData (h : IsLowSystem X φ p v)
    (o : ManifoldOrientation (𝓡 4) M) :
    ∃ U Δ τ Ψ κ s, U.numComponents = k ∧ IsDottedData o φ (lowBasin φ p v) U Δ τ Ψ κ s ∧
      ∀ x ∈ lowBasin φ p v, (x ∈ surgeryOrbits φ U.toLink κ s ↔
        x ≠ p ∧ ∀ u, ¬ Tendsto (fun t => φ t x) atTop (𝓝 (v u))) := by
  obtain ⟨U, Δ, τ, C, s, hD⟩ := DottedModel.exists_isModelData k
  obtain ⟨Ψ, κ, s', h₁, h₂⟩ := h.exists_isDottedData_of_isModelData o hD
  exact ⟨U, Δ, τ, Ψ, κ, s', hD.numComponents, h₁, h₂⟩

end Canon

end
