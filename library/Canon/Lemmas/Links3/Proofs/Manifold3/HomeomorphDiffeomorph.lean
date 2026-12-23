import Canon.Bridge.Proofs.Clasper.YClasses
import Canon.Bridge.Proofs.Manifold.OrientationConstructions
import Canon.Lemmas.Manifold.GlueOpenPartition
import Canon.Other.Proofs.Lemmas.Manifold.DoubleComponents

/-!
# Homeomorphic closed oriented 3-manifolds are diffeomorphic

Two closed oriented 3-manifolds, connected or not, are related by an orientation-preserving
homeomorphism exactly when an orientation-preserving diffeomorphism relates them: the connected case
is glued over the components.

## Main results

* `Published3.Links.areOrientedHomeomorphic_iff_diffeomorphic`
-/

open Set TopologicalSpace
open scoped Manifold ContDiff

namespace Published3.Links

/-- **Homeomorphisms and diffeomorphisms.**  Closed oriented 3-manifolds are homeomorphic with their
orientations exactly when they are diffeomorphic with them. -/
theorem areOrientedHomeomorphic_iff_diffeomorphic {M N : BordismB.ClosedOrientedManifold 3} :
    Canon.AreOrientedHomeomorphic M.toOther.orientation N.toOther.orientation ↔
      M.orientation.Diffeomorphic N.orientation := by
  refine ⟨fun ⟨e, he⟩ => ?_, Clasper.areOrientedHomeomorphic_of_diffeomorphic⟩
  have : LocallyConnectedSpace M.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M.carrier
  have hc : ∀ c : ConnectedComponents M.carrier,
      IsClopen (ConnectedComponents.mk ⁻¹' {c} : Set M.carrier) := fun c => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [connectedComponents_preimage_singleton]
    exact isClopen_connectedComponent
  let V : ConnectedComponents M.carrier → Opens M.carrier := fun c => ⟨_, (hc c).isOpen⟩
  let W : ConnectedComponents M.carrier → Opens N.carrier := fun c =>
    ⟨e.symm ⁻¹' V c, (V c).2.preimage e.symm.continuous⟩
  let f : ∀ c, V c ≃ₜ W c := fun c => e.subtype fun x => by
    show x ∈ V c ↔ e.symm (e x) ∈ V c
    rw [e.symm_apply_apply]
  have hd : ∀ c, ∃ Φ : V c ≃ₘ⟮𝓡 3, 𝓡 3⟯ W c,
      (M.orientation.restrictOpens (V c)).Preserves (N.orientation.restrictOpens (W c)) Φ := by
    intro c
    have : CompactSpace (V c) := isCompact_iff_compactSpace.1 (hc c).isClosed.isCompact
    have : ConnectedSpace (V c) := by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      refine isConnected_iff_connectedSpace.1 ?_
      rw [Opens.coe_mk, connectedComponents_preimage_singleton]
      exact isConnected_connectedComponent
    have : CompactSpace (W c) := (f c).compactSpace
    have : ConnectedSpace (W c) := (f c).surjective.connectedSpace (f c).continuous
    obtain ⟨Φ, hΦ⟩ := Canon.exists_diffeomorph_of_homeomorph _ _ (f c)
      (he.restrict (V c) (W c) (f c) fun _ => rfl)
    refine ⟨Φ, (Manifold.Orientation.preserves_toOther_iff _ _ Φ).1 ?_⟩
    rwa [Manifold.Orientation.toOther_restrictOpens, Manifold.Orientation.toOther_restrictOpens]
  choose Φ hΦ using hd
  obtain ⟨Ψ, hΨ, -⟩ := Manifold.exists_diffeomorph_of_open_partition M.orientation N.orientation V W
    (fun x => ⟨x, rfl, fun _ h => h.symm⟩) (fun y => ⟨e.symm y, rfl, fun _ h => h.symm⟩) Φ hΦ
  exact ⟨Ψ, hΨ⟩

end Published3.Links
