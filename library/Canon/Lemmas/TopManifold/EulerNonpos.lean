/-
Compact oriented three-manifolds with boundary loops of infinite order.
-/
import Canon.Lemmas.Manifold.CompactHomologyFinite
import Canon.Lemmas.SingularHomology.EulerParts
import Canon.Lemmas.Surface.EulerPositive
import Canon.Lemmas.TopManifold.EulerBoundary

/-!
# Three-manifolds without small boundary components

When every component of the boundary of a compact oriented three-manifold carries a loop of
infinite order, no component is a sphere or a projective plane, so none has positive Euler
characteristic, and neither has the manifold, whose Euler characteristic is half of theirs.

## Main results

* `TopManifold.exists_isHomologyFinite_components`: the components have homology of finite type.
* `TopManifold.eulerCharacteristic_nonpos_of_loops`.
-/

open Set Topology AlgebraicTopology
open scoped Manifold

noncomputable section

namespace TopManifold

/-- The components of a compact charted space have homology of finite type, up to one degree. -/
theorem exists_isHomologyFinite_components {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M] [CompactSpace M] [LocallyConnectedSpace M] :
    ∃ N, ∀ c : ConnectedComponents M,
      IsHomologyFinite ↥(ConnectedComponents.mk ⁻¹' {c}) N := by
  have : Finite (ConnectedComponents M) := finite_of_compact_of_discrete
  have := Fintype.ofFinite (ConnectedComponents M)
  have h : ∀ c : ConnectedComponents M,
      ∃ N, IsHomologyFinite ↥(ConnectedComponents.mk ⁻¹' {c}) N := fun c => by
    have hc : IsClopen (ConnectedComponents.mk ⁻¹' {c}) :=
      (isClopen_discrete _).preimage ConnectedComponents.continuous_coe
    let O : TopologicalSpace.Opens M := ⟨_, hc.2⟩
    have : CompactSpace ↥O := isCompact_iff_compactSpace.1 hc.1.isCompact
    exact exists_isHomologyFinite_of_compactSpace I ↥O
  choose N hN using h
  exact ⟨Finset.univ.sup N, fun c => (hN c).mono (Finset.le_sup (Finset.mem_univ c))⟩

/-- A closed surface every component of which carries a loop of infinite order has Euler
characteristic at most zero. -/
theorem eulerCharacteristic_nonpos_of_surface {S : Type} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    (hloop : ∀ x : S, ∃ y ∈ connectedComponent x, ∃ γ : FundamentalGroup S y,
      ¬ IsOfFinOrder γ) : eulerCharacteristic S ≤ 0 := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_components 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) S
  refine eulerCharacteristic_nonpos_of_components fun c => ⟨hN c, ?_⟩
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [connectedComponents_preimage_singleton]
  by_contra hpos
  obtain ⟨y, hy, γ, hγ⟩ := hloop x
  let O : TopologicalSpace.Opens S := ⟨connectedComponent x, isOpen_connectedComponent⟩
  have : CompactSpace ↥O := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ConnectedSpace ↥O := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  obtain ⟨p, hp⟩ := Quotient.exists_rep γ.toPath
  have hrange : ∀ t, p t ∈ O := fun t => by
    have hsub :=
      (isPreconnected_range p.continuous).subset_connectedComponent (x := y) ⟨0, p.source⟩
    rw [← connectedComponent_eq hy] at hsub
    exact hsub (mem_range_self t)
  let y' : ↥O := ⟨y, hy⟩
  let q : Path y' y' :=
    { toFun := fun t => ⟨p t, hrange t⟩
      continuous_toFun := p.continuous.subtype_mk _
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
  have hmap : FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ y'
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) = γ := by
    exact hp
  exact hγ (hmap ▸ MonoidHom.isOfFinOrder _
    (Surface.isOfFinOrder_of_eulerCharacteristic_pos (S := ↥O) (not_le.1 hpos) y' _))

/-- **A compact oriented three-manifold with a loop of infinite order in every component of its
boundary has Euler characteristic at most zero.** -/
theorem eulerCharacteristic_nonpos_of_loops {M : Type} [TopologicalSpace M] [CompactSpace M]
    (hM : IsTopologicalManifold 3 M) (μ : ROrientation ℤ 3 ↥(boundary 3 M)ᶜ)
    (hloop : ∀ x : boundary 3 M, ∃ y ∈ connectedComponent x,
      ∃ γ : FundamentalGroup (boundary 3 M) y, ¬ IsOfFinOrder γ) :
    eulerCharacteristic M ≤ 0 := by
  have : T2Space M := hM.t2Space
  have : CompactSpace (boundary 3 M) := isCompact_iff_compactSpace.1
    (isClosed_boundary_of_forall_exists_chart fun x => hM.exists_halfSpace_chart x).isCompact
  choose e he using fun x : boundary 3 M => exists_chart_boundary (n := 2) x
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (boundary 3 M) :=
    { atlas := range e, chartAt := e, mem_chart_source := he, chart_mem_atlas := mem_range_self }
  have h := eulerCharacteristic_nonpos_of_surface hloop
  rw [eulerCharacteristic_boundary_eq_two_mul (d := 2) (by decide) hM μ] at h
  omega

end TopManifold
