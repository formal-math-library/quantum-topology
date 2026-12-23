import Canon.Topology.Category.CompactlyGenerated.Pointed
import Canon.Lemmas.Topology.CompactlyGeneratedTopology

/-!
# The compactly generated topology of a mapping space

For a compactly generated space `X`, the compact-open topology of `C(X, Y)` and the topology
`ContinuousMap.compHausOpen` (the coarsest one for which restriction along every map from a
compact Hausdorff space is continuous) have the same continuous maps from compact Hausdorff
spaces, and so the same compactly generated topology; a continuous family of maps out of `X`
with parameters in a compact Hausdorff space is jointly continuous.  The compactly generated
topology of a closed subspace is the subspace topology of the compactly generated topology.
-/

universe u v w

open TopologicalSpace Topology

namespace TopologicalSpace

variable {Z : Type w} [tZ : TopologicalSpace Z]

/-- A set is closed for the compactly generated topology exactly when its preimage under every
continuous map from a compact Hausdorff space is closed. -/
theorem isClosed_compactlyGenerated_iff {s : Set Z} :
    IsClosed[compactlyGenerated.{u} Z] s ↔
      ∀ (S : CompHaus.{u}) (g : C(S, Z)), IsClosed (g ⁻¹' s) := by
  simp only [isClosed_coinduced, isClosed_sigma_iff, Sigma.forall]
  rfl

/-- The compactly generated topology of a closed subspace is the subspace topology of the
compactly generated topology of the space. -/
theorem compactlyGenerated_subtype_of_isClosed {A : Set Z} (hA : IsClosed A) :
    compactlyGenerated.{u} A = .induced Subtype.val (compactlyGenerated.{u} Z) := by
  apply le_antisymm
  · exact continuous_iff_le_induced.1 (continuous_compactlyGenerated_map continuous_subtype_val)
  · intro V hV
    have hV' := isClosed_compactlyGenerated_iff.1
      ((@isClosed_compl_iff A (compactlyGenerated.{u} A) V).2 hV)
    refine (isOpen_induced_iff (t := compactlyGenerated.{u} Z)).2 ⟨(Subtype.val '' Vᶜ)ᶜ, ?_, ?_⟩
    · refine (@isOpen_compl_iff _ _ (compactlyGenerated.{u} Z)).2
        (isClosed_compactlyGenerated_iff.2 fun S g => ?_)
      have hT : IsClosed (g ⁻¹' A) := hA.preimage g.continuous
      have : CompactSpace (g ⁻¹' A) := isCompact_iff_compactSpace.1 hT.isCompact
      let h : C(CompHaus.of (g ⁻¹' A), A) :=
        ⟨fun t => ⟨g t.1, t.2⟩, (g.continuous.comp continuous_subtype_val).subtype_mk _⟩
      have hpre : g ⁻¹' (Subtype.val '' Vᶜ) = Subtype.val '' (h ⁻¹' Vᶜ) := by
        ext s
        constructor
        · rintro ⟨a, ha, has⟩
          exact ⟨⟨s, show g s ∈ A from has ▸ a.2⟩, by
            have : (⟨g s, has ▸ a.2⟩ : A) = a := Subtype.ext has.symm
            show (⟨g s, _⟩ : A) ∈ Vᶜ
            rwa [this], rfl⟩
        · rintro ⟨t, ht, rfl⟩
          exact ⟨h t, ht, rfl⟩
      rw [hpre]
      exact hT.isClosedEmbedding_subtypeVal.isClosedMap _ (hV' _ h)
    · ext a
      simp

end TopologicalSpace

namespace ContinuousMap

variable {X : Type v} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]

/-- The compact-open topology is finer than the topology of compact Hausdorff probes. -/
theorem compactOpen_le_compHausOpen :
    (compactOpen : TopologicalSpace C(X, Y)) ≤ compHausOpen.{u} X Y :=
  le_iInf₂ fun _ f => continuous_iff_le_induced.1 (continuous_precomp f)

/-- A family of maps `ψ k : X → Y` out of a compactly generated space, with parameters in a
compact Hausdorff space `K`, is jointly continuous on `K × X` as soon as its restriction along
every map from a compact Hausdorff space to `X` is a continuous family. -/
theorem continuous_uncurry_of_continuous_comp {K : Type u} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [UCompactlyGeneratedSpace.{u} X] {ψ : K → C(X, Y)}
    (hψ : ∀ (S : CompHaus.{u}) (g : C(S, X)), Continuous fun k => (ψ k).comp g) :
    Continuous fun p : K × X => ψ p.1 p.2 := by
  have hpoint (x : X) : Continuous fun k => ψ k x :=
    (continuous_eval_const PUnit.unit).comp
      (hψ (CompHaus.of PUnit.{u + 1}) (ContinuousMap.const _ x))
  let Φ : X → C(K, Y) := fun x => ⟨fun k => ψ k x, hpoint x⟩
  have hΦ : Continuous Φ := continuous_from_uCompactlyGeneratedSpace.{u} Φ fun S g =>
    continuous_of_continuous_uncurry _
      ((continuous_uncurry_of_continuous ⟨fun k => (ψ k).comp g, hψ S g⟩).comp continuous_swap)
  exact (continuous_uncurry_of_continuous ⟨Φ, hΦ⟩).comp continuous_swap

/-- A continuous family of maps out of a compactly generated space, with parameters in a compact
Hausdorff space, is jointly continuous: no local compactness of the space is needed. -/
theorem continuous_uncurry_of_compactSpace {K : Type u} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [UCompactlyGeneratedSpace.{u} X] {ψ : K → C(X, Y)} (hψ : Continuous ψ) :
    Continuous fun p : K × X => ψ p.1 p.2 :=
  continuous_uncurry_of_continuous_comp fun _ g => (continuous_precomp g).comp hψ

/-- A family of maps out of a compactly generated space, with parameters in a compact Hausdorff
space, that is continuous along every map from a compact Hausdorff space is continuous for the
compact-open topology. -/
theorem continuous_of_continuous_compHausOpen {K : Type u} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [UCompactlyGeneratedSpace.{u} X] {ψ : K → C(X, Y)}
    (hψ : Continuous[_, compHausOpen.{u} X Y] ψ) : Continuous ψ :=
  continuous_of_continuous_uncurry _ (continuous_uncurry_of_continuous_comp fun S g =>
    continuous_induced_rng.1 (continuous_iInf_rng.1 (continuous_iInf_rng.1 hψ S) g))

/-- On the maps out of a compactly generated space, the compact-open topology and the topology
of compact Hausdorff probes have the same compactly generated topology. -/
theorem compactlyGenerated_compHausOpen [UCompactlyGeneratedSpace.{u} X] :
    @compactlyGenerated.{u} C(X, Y) (compHausOpen.{u} X Y) = compactlyGenerated.{u} C(X, Y) := by
  apply le_antisymm
  · refine continuous_id_iff_le.1 (@continuous_from_compactlyGenerated C(X, Y) C(X, Y)
      (compHausOpen.{u} X Y) (compactlyGenerated.{u} C(X, Y)) id fun S g => ?_)
    exact continuous_compactlyGenerated_of_compactSpace
      (continuous_of_continuous_compHausOpen
        (@ContinuousMap.continuous _ _ _ (compHausOpen.{u} X Y) g))
  · refine continuous_id_iff_le.1 (continuous_from_compactlyGenerated
      (t := @compactlyGenerated.{u} C(X, Y) (compHausOpen.{u} X Y)) id fun S g => ?_)
    exact @continuous_compactlyGenerated_of_compactSpace C(X, Y) (compHausOpen.{u} X Y) S _ _ _ _
      (continuous_le_rng compactOpen_le_compHausOpen g.continuous)

end ContinuousMap
