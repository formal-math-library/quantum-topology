import Canon.Lemmas.Topology.CompactlyGeneratedTopology

/-!
# Continuity for compactly generated topologies

Two continuity criteria for the compactly generated topology `TopologicalSpace.compactlyGenerated`
of a space: a continuous map from a compactly generated space stays continuous when the topology
of the target is refined to its compactly generated topology, and a map from a disjoint union
with the compactly generated topology is continuous once its restrictions to the summands are
continuous along all continuous maps from compact Hausdorff spaces.
-/

universe u v w

open TopologicalSpace Topology

/-- A continuous map from a compactly generated space stays continuous when the topology of the
target is refined to its compactly generated topology. -/
theorem Continuous.compactlyGenerated_rng {Z : Type v} {Y : Type w} [tZ : TopologicalSpace Z]
    [TopologicalSpace Y] [UCompactlyGeneratedSpace.{u} Z] {h : Z → Y} (hh : Continuous h) :
    Continuous[tZ, compactlyGenerated.{u} Y] h :=
  @continuous_from_uCompactlyGeneratedSpace.{u} Z Y tZ (compactlyGenerated.{u} Y) _ h fun _ g =>
    continuous_compactlyGenerated_of_compactSpace (hh.comp g.continuous)

/-- A map from a disjoint union with its compactly generated topology is continuous as soon as,
for every summand, its composites with the continuous maps from compact Hausdorff spaces to that
summand are continuous. -/
theorem continuous_compactlyGenerated_sigma_dom {ι : Type v} {X : ι → Type u}
    [∀ i, TopologicalSpace (X i)] {Y : Type w} [tY : TopologicalSpace Y] {f : (Σ i, X i) → Y}
    (h : ∀ (i : ι) (S : CompHaus.{u}) (g : C(S, X i)), Continuous fun s => f ⟨i, g s⟩) :
    Continuous[compactlyGenerated.{u} (Σ i, X i), tY] f := by
  refine continuous_from_compactlyGenerated f fun S g => ?_
  rw [continuous_iff_continuousAt]
  intro s₀
  obtain ⟨i, x, hx⟩ : ∃ i x, g s₀ = ⟨i, x⟩ := ⟨(g s₀).1, (g s₀).2, rfl⟩
  set U : Set S := g ⁻¹' Set.range (Sigma.mk i) with hU
  have hUo : IsOpen U := isOpen_range_sigmaMk.preimage g.continuous
  have hUc : IsClosed U := isClosed_range_sigmaMk.preimage g.continuous
  have hs₀ : s₀ ∈ U := ⟨x, hx.symm⟩
  have key : ∀ s : U, ∃ y : X i, Sigma.mk i y = g s := fun s => s.2
  choose g' hg' using key
  have hg'c : Continuous g' := by
    rw [IsOpenEmbedding.sigmaMk.isEmbedding.continuous_iff]
    have : Sigma.mk i ∘ g' = g ∘ Subtype.val := funext hg'
    rw [this]
    exact g.continuous.comp continuous_subtype_val
  have : CompactSpace U := isCompact_iff_compactSpace.1 hUc.isCompact
  have h₁ := h i (CompHaus.of U) ⟨g', hg'c⟩
  have h₂ : ContinuousOn (f ∘ g) U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : U.domRestrict (f ∘ g) = fun s : U => f ⟨i, g' s⟩ := by
      funext s
      change f (g s) = f ⟨i, g' s⟩
      rw [hg']
    rw [this]
    exact h₁
  exact h₂.continuousAt (hUo.mem_nhds hs₀)
