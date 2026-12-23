import Mathlib.Topology.Compactness.CompactlyGeneratedSpace

/-!
# Maps into and between compactly generated topologies

The compactly generated topology `TopologicalSpace.compactlyGenerated X` of a topological space
`X` is the finest topology for which the continuous maps from compact Hausdorff spaces to `X`
stay continuous.  This file records that it is finer than the topology of `X`, that a continuous
map from a compact Hausdorff space to `X` is continuous for it, and that a continuous map
`X → Y` is continuous for the compactly generated topologies of `X` and `Y`.
-/

universe u v w

open TopologicalSpace Topology

namespace TopologicalSpace

variable {X : Type v} {Y : Type w} [tX : TopologicalSpace X] [tY : TopologicalSpace Y]

/-- The compactly generated topology is finer than the topology it is made from. -/
theorem compactlyGenerated_le_self : compactlyGenerated.{u} X ≤ tX := by
  simp only [compactlyGenerated, ← continuous_iff_coinduced_le, continuous_sigma_iff,
    Sigma.forall]
  exact fun S f ↦ f.2

/-- A continuous map from a compact Hausdorff space is continuous for the compactly generated
topology of its codomain. -/
theorem continuous_compactlyGenerated_of_compactSpace {K : Type u} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] {f : K → X} (hf : Continuous f) :
    Continuous[_, compactlyGenerated.{u} X] f := by
  have h : Continuous[_, compactlyGenerated.{u} X]
      (fun p : (Σ i : (S : CompHaus.{u}) × C(S, X), i.fst) ↦ p.1.2 p.2) :=
    continuous_coinduced_rng
  have hs : Continuous (Sigma.mk (β := fun i : (S : CompHaus.{u}) × C(S, X) ↦ i.fst)
      ⟨CompHaus.of K, ⟨f, hf⟩⟩) := continuous_sigmaMk
  have hc := @Continuous.comp _ _ _ _ _ (compactlyGenerated.{u} X) _ _ h hs
  exact hc

/-- A continuous map from a compact Hausdorff space of any universe is continuous for the
compactly generated topology of its codomain. -/
theorem continuous_compactlyGenerated_of_compactSpace' {K : Type w} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] {f : K → X} (hf : Continuous f) :
    Continuous[_, compactlyGenerated.{max u w} X] f := by
  have h := continuous_compactlyGenerated_of_compactSpace (K := ULift.{u} K)
    (hf.comp continuous_uliftDown)
  have hc := @Continuous.comp _ _ _ _ _ (compactlyGenerated.{max u w} X) _ _ h
    (continuous_uliftUp (X := K))
  exact hc

/-- A continuous map is continuous for the compactly generated topologies. -/
theorem continuous_compactlyGenerated_map {f : X → Y} (hf : Continuous f) :
    Continuous[compactlyGenerated.{u} X, compactlyGenerated.{u} Y] f :=
  continuous_from_compactlyGenerated (t := compactlyGenerated.{u} Y) f fun _ g ↦
    continuous_compactlyGenerated_of_compactSpace (hf.comp g.continuous)

end TopologicalSpace
