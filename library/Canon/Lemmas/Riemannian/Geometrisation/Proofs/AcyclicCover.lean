/-
The universal cover of an aspherical 3-manifold is acyclic.
-/
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.TorsionFree

/-!
# The universal cover of a 3-manifold without second homotopy

If a connected 3-manifold without boundary has infinite fundamental group and trivial second
homotopy, the singular cycles of positive degree of its universal cover bound.  In particular
this is so for a closed orientable irreducible manifold with infinite fundamental group.  Nothing
about higher homotopy groups is needed for the covering argument of the collapsed case.

## Main results

* `Geometrisation.exists_acyclic_universalCover`: for a manifold without second homotopy.
* `Geometrisation.exists_acyclic_universalCover_of_irreducible`: the closed irreducible case.
-/

noncomputable section

open Set Function Topology Canon
open scoped Manifold ContDiff Topology Topology.Homotopy

namespace Geometrisation

/-- A 3-manifold without boundary, with infinite fundamental group and trivial second homotopy has
a simply connected covering in which every cycle of positive degree bounds. -/
theorem exists_acyclic_universalCover {N : Type} [TopologicalSpace N] [T2Space N]
    [ConnectedSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin (2 + 1))) N]
    (hπ : ∀ y : N, Subsingleton (π_ 2 N y)) (x : N) [Infinite (FundamentalGroup N x)] :
    ∃ (E : Type) (_ : TopologicalSpace E) (p : E → N), IsCoveringMap p ∧ Surjective p ∧
      SimplyConnectedSpace E ∧ LocallyPathConnectedSpace E ∧
      ∀ (n : ℕ) (z : singularChains E (n + 1)), singularBoundary E n z = 0 →
        ∃ w, singularBoundary E (n + 1) w = z := by
  have : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin (2 + 1))) N
  have : PathConnectedSpace N := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨E, _, p, hp, hs, hsc, hlpc⟩ := Canon.exists_simplyConnected_covering
    (Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡 (2 + 1)) (M := N))
  refine ⟨E, inferInstance, p, hp, hs, hsc, hlpc, ?_⟩
  obtain ⟨e, he⟩ := hs x
  have := NormalSurfaces.Haken.infinite_fibre hp (x := x) ⟨e, he⟩
  have : T2Space E := NormalSurfaces.Haken.t2Space_of_isCoveringMap hp
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (2 + 1))) E :=
    hp.isLocalHomeomorph.pullbackChartedSpace_o
  obtain ⟨hfill₁, hfill₂⟩ := NormalSurfaces.Haken.exists_boundary_eq_of_piTwo (x₀ := e) (by
    have := hπ (p e)
    exact hp.subsingleton_homotopyGroup_total one_le_two e)
  have : NoncompactSpace E := noncompactSpace_of_finite_orbits hp (π := (id : E → E))
    IsOpenMap.id surjective_id (fun y => (finite_singleton y).subset fun y' hy' => hy')
    (q := p) hp.continuous (fun _ => rfl) (x := x)
  intro n z hz
  match n, z, hz with
  | 0, z, hz => exact hfill₁ z hz
  | 1, z, hz => exact hfill₂ z hz
  | n + 2, z, hz => exact Canon.exists_boundary_eq_of_noncompact (m := 2) (by omega) hz

/-- A closed orientable irreducible smooth 3-manifold with infinite fundamental group has, up to
homeomorphism, a simply connected covering in which every cycle of positive degree bounds. -/
theorem exists_acyclic_universalCover_of_irreducible {M : Type*} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (hor : Manifold.IsOrientableB (𝓡 3) M) (hirr : Manifold3.IsIrreducible M) (x : M)
    [Infinite (FundamentalGroup M x)] :
    ∃ (E : Type) (_ : TopologicalSpace E) (p : E → M), IsCoveringMap p ∧ Surjective p ∧
      SimplyConnectedSpace E ∧ LocallyPathConnectedSpace E ∧
      ∀ (n : ℕ) (z : singularChains E (n + 1)), singularBoundary E n z = 0 →
        ∃ w, singularBoundary E (n + 1) w = z := by
  obtain ⟨X, _, ⟨η⟩⟩ := (TopManifold.IsTopologicalManifold.of_chartedSpace_euclideanSpace
    (n := 3) (X := M)).toOther.exists_homeomorph_type
  have : T2Space X := η.t2Space
  have : ConnectedSpace X := η.surjective.connectedSpace η.continuous
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (2 + 1))) X :=
    η.symm.isLocalHomeomorph.pullbackChartedSpace_o
  have hπ : ∀ y : X, Subsingleton (π_ 2 X y) := fun y =>
    Canon.subsingleton_piTwo_of_homeomorph η (subsingleton_piTwo hor hirr _)
  have : Infinite (FundamentalGroup X ((η : C(M, X)) x)) := Infinite.of_injective _
    (FundamentalGroup.map_injective_of_leftInverse (η : C(M, X)) (η.symm : C(X, M))
      η.symm_apply_apply x)
  obtain ⟨E, _, p, hp, hs, hsc, hlpc, hac⟩ := exists_acyclic_universalCover hπ ((η : C(M, X)) x)
  exact ⟨E, inferInstance, η.symm ∘ p, hp.homeomorph_comp η.symm, η.symm.surjective.comp hs, hsc,
    hlpc, hac⟩

end Geometrisation
