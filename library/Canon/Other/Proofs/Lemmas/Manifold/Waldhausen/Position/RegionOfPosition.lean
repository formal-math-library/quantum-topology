import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SurfaceTree
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Transport
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.ExtremalPiece
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.Region

/-!
# The region of a crossing position

Let a homeomorphism fix the path classes of the boundary and let the image of a surface, each
component of which meets the boundary, cross the surface. A component of the image that leaves the
surface has an extremal piece, on one side of the surface, with its paths between rim points
homotopic into the surface, so that it cuts off a region; its rim is off the boundary when the
component meets the surface there, as some component does when there are common points off the
boundary.

## Main results

* `Canon.exists_mem_boundary_joinedIn`
* `Canon.exists_component_of_position`
* `Canon.exists_region_of_component`
-/

noncomputable section

open Set Topology Filter
open scoped Manifold

namespace Canon

/-- A surface whose components meet the boundary joins each of its points to the boundary. -/
theorem exists_mem_boundary_joinedIn {M : Type*} [TopologicalSpace M] {S : Set M}
    (hSm : IsTopologicalManifoldWithBoundary 2 S)
    (hSb : ∀ x ∈ S, (connectedComponentIn S x ∩ manifoldBoundary 3 M).Nonempty) :
    ∀ x ∈ S, ∃ b ∈ manifoldBoundary 3 M, JoinedIn S x b := fun x hx => by
  have := hSm.locallyPathConnectedSpace
  obtain ⟨b, hb, hbE⟩ := hSb x hx
  refine ⟨b, hbE, joinedIn_iff_joined hx (connectedComponentIn_subset _ _ hb) |>.2 ?_⟩
  rw [connectedComponentIn_eq_image hx] at hb
  obtain ⟨b', hb', rfl⟩ := hb
  rwa [← pathComponent_eq_connectedComponent] at hb'

/-- A position with common points off the boundary has a component of the image through a point
of the surface on the boundary that leaves the surface and meets it off the boundary. -/
theorem exists_component_of_position {M : Type} [TopologicalSpace M] [T2Space M]
    (hM : IsTopologicalManifoldWithBoundary 3 M) {S : Set M} (hSts : IsTwoSided S)
    (hSc : IsCompact S) (hSm : IsTopologicalManifoldWithBoundary 2 S)
    (hSb : ∀ x ∈ S, (connectedComponentIn S x ∩ manifoldBoundary 3 M).Nonempty) {g : M ≃ₜ M}
    (hg : ∀ x ∈ manifoldBoundary 3 M, g x = x)
    (C : SideCrossing S (g '' S) (manifoldBoundary 3 M))
    (hne : ((S ∩ g '' S) \ manifoldBoundary 3 M).Nonempty) :
    ∃ b ∈ S, b ∈ manifoldBoundary 3 M ∧ (pathComponentIn (g '' S) b \ S).Nonempty ∧
      ∃ z ∈ pathComponentIn (g '' S) b ∩ S, z ∉ manifoldBoundary 3 M := by
  obtain ⟨DS, rfl⟩ := hSts.exists_twoSidedCut hSc
  have := hM.locallyPathConnectedSpace
  have := hSm.locallyPathConnectedSpace
  obtain ⟨z, ⟨hzS, s, hs, rfl⟩, hzE⟩ := hne
  obtain ⟨b, hbE, hsb⟩ := exists_mem_boundary_joinedIn hSm hSb s hs
  have hgb : g b = b := hg b hbE
  have hb : b ∈ DS.surface := hsb.target_mem
  have hzb : g s ∈ pathComponentIn (g '' DS.surface) b := by
    have h : JoinedIn (g '' DS.surface) (g s) b := by
      obtain ⟨γ, hγ⟩ := hsb
      exact ⟨(γ.map g.continuous).cast rfl hgb.symm, fun t => mem_image_of_mem g (hγ t)⟩
    exact h.symm
  refine ⟨b, hb, hbE, ?_, g s, ⟨hzb, hzS⟩, hzE⟩
  by_contra hno
  have hsub : pathComponentIn (g '' DS.surface) b ⊆ DS.surface := fun x hx =>
    by_contra fun h => hno ⟨x, hx, h⟩
  have := (g.image DS.surface).symm.isOpenEmbedding.locallyPathConnectedSpace
  have hn : ∀ᶠ y in 𝓝[g '' DS.surface] g s, y ∈ pathComponentIn (g '' DS.surface) b := by
    refine (eventually_nhdsWithin_iff.2 ?_)
    obtain ⟨V, hV, hVo⟩ := isOpen_induced_iff.1
      (IsOpen.pathComponent (⟨g s, mem_image_of_mem g hs⟩ : g '' DS.surface))
    filter_upwards [hV.mem_nhds (hVo.ge (mem_pathComponent_self _) :)] with y hy hyT
    exact hzb.trans ((joinedIn_iff_joined (mem_image_of_mem g hs) hyT).2
      (hVo.le (show (⟨y, hyT⟩ : g '' DS.surface) ∈ Subtype.val ⁻¹' V from hy)))
  obtain ⟨y, ⟨hR, hpos⟩, hy⟩ :=
    ((C.frequently_sign DS rfl ⟨hzS, mem_image_of_mem g hs⟩ hzE one_ne_zero).and_eventually
      hn).exists
  rw [one_mul] at hpos
  have hc : (y : M) = DS.collar (DS.coord ⟨y, hR⟩) := (DS.collar_coord ⟨y, hR⟩).symm
  exact hpos.ne' (DS.collar_mem_surface_iff.1 (hc ▸ hsub hy))

/-- A component of the image that leaves the surface has a piece that cuts off a region, with rim
off the boundary when the component meets the surface off it. -/
theorem exists_region_of_component {M : Type} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    (hM : IsTopologicalManifoldWithBoundary 3 M) (hπ₂ : ∀ x : M, Subsingleton (π_ 2 M x))
    {S : Set M} (hSts : IsTwoSided S) (hSc : IsCompact S)
    (hSm : IsTopologicalManifoldWithBoundary 2 S) (hSinj : IsPi1Injective S)
    (hSb : ∀ x ∈ S, (connectedComponentIn S x ∩ manifoldBoundary 3 M).Nonempty) {g : M ≃ₜ M}
    (hg : FixesPathClasses (manifoldBoundary 3 M) (g : C(M, M)))
    (C : SideCrossing S (g '' S) (manifoldBoundary 3 M))
    {b : M} (hb : b ∈ S) (hbE : b ∈ manifoldBoundary 3 M)
    (hmove : (pathComponentIn (g '' S) b \ S).Nonempty) :
    ∃ (D' : TwoSidedCut M) (_ : D'.surface = g '' S) (y₀ : M), y₀ ∈ g '' S \ S ∧
      let P := pathComponentIn (g '' S \ S) y₀
      (closure P ∩ S).Nonempty ∧
      ((∃ z ∈ pathComponentIn (g '' S) b ∩ S, z ∉ manifoldBoundary 3 M) →
        ∃ z ∈ closure P ∩ S, z ∉ manifoldBoundary 3 M) ∧
      (∀ z ∈ closure P ∩ S, ∀ z' ∈ closure P ∩ S, ∀ θ : Path z z', (∀ t, θ t ∈ closure P) →
        ∃ η : Path z z', (∀ t, η t ∈ S) ∧ θ.Homotopic η) ∧
      C.IsOneSided P ∧
      ∃ (W : Set M) (D : TwoSidedCut M) (a : ℝ), D.surface = S ∧ a ≠ 0 ∧ IsCompact W ∧
        IsOpen (W \ (S ∪ closure P)) ∧ IsPreconnected (W \ (S ∪ closure P)) ∧
        (W \ (S ∪ closure P)).Nonempty ∧ closure (W \ (S ∪ closure P)) = W ∧
        W \ (S ∪ closure P) ⊆ manifoldInterior 3 M ∧
        closure P ⊆ W ∧ W ∩ manifoldBoundary 3 M ⊆ closure P ∩ S ∧
        (∀ y ∈ P, ∃ c : ℝ, c ≠ 0 ∧ ∀ᶠ u in 𝓝 y,
          (u ∈ W ↔ ∃ h : u ∈ range D'.collar, 0 ≤ c * (D'.coord ⟨u, h⟩).2)) ∧
        (∀ s ∈ W ∩ S, s ∉ closure P → ∀ᶠ u in 𝓝 s,
          (u ∈ W ↔ ∃ h : u ∈ range D.collar, 0 ≤ a * (D.coord ⟨u, h⟩).2)) ∧
        (∀ s ∈ S, ∀ᶠ u in 𝓝 s, u ∈ W → ∀ h : u ∈ range D.collar,
          0 ≤ a * (D.coord ⟨u, h⟩).2) ∧
        (∀ p ∈ C.rim P, ∃ G ∈ 𝓝 p, ∃ ε : ℝ, 0 < ε ∧ ∃ s t : ℝ, s ≠ 0 ∧ t ≠ 0 ∧
          ((p : M) ∈ manifoldBoundary 3 M → 0 < s ∧ 0 < t) ∧
          ∀ q : SideCrossingDomain S (g '' S) (manifoldBoundary 3 M),
            q.1.1 ∈ G → |q.1.2.1| < ε → |q.1.2.2| < ε →
              (C.tube q ∈ W ↔ 0 ≤ s * q.1.2.1 ∧ 0 ≤ t * q.1.2.2) ∧
              (C.tube q ∈ closure P ↔ q.1.2.2 = 0 ∧ 0 ≤ s * q.1.2.1) ∧
              (C.tube q ∈ W ∩ S ↔ q.1.2.1 = 0 ∧ 0 ≤ t * q.1.2.2)) ∧
        ∀ z ∈ closure P, ∀ z' ∈ closure P, ∀ η : Path z z', (∀ u, η u ∈ W) →
          ∃ θ : Path z z', (∀ u, θ u ∈ closure P) ∧ η.Homotopic θ := by
  let E : Set M := manifoldBoundary 3 M
  have hE : IsClosed E := isClosed_manifoldBoundary
  have := hM.locallyPathConnectedSpace
  have hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a) :=
    letI := hM.atlas
    fun x => exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3) x
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨D', hD'⟩ := (hSts.image g).exists_twoSidedCut (hSc.image g.continuous)
  obtain ⟨DS, rfl⟩ := hSts.exists_twoSidedCut hSc
  have := hSm.locallyPathConnectedSpace
  have hjoin := exists_mem_boundary_joinedIn hSm hSb
  have hTE : g '' DS.surface ∩ E ⊆ DS.surface := by
    rintro _ ⟨⟨s, hs, rfl⟩, hE'⟩
    rwa [g.injective (hg.apply_eq hE' : g (g s) = g s)]
  obtain ⟨y₀, hy₀, ⟨a, ha, hside⟩, hpaths, hoff⟩ := DS.exists_piece_homotopic_into_surface hloc g hg
    hb hbE hE (fun w hw hwE c hc => C.frequently_sign DS rfl hw hwE hc) hmove
  have hy₀' : y₀ ∈ g '' DS.surface \ DS.surface := ⟨pathComponentIn_subset hy₀.1, hy₀.2⟩
  have hP : C.IsOneSided (pathComponentIn (g '' DS.surface \ DS.surface) y₀) := by
    refine ⟨DS, a, rfl, ha, fun p hp => ?_⟩
    rw [show (p : M) = DS.collar (⟨p, p.2.1⟩, 0) from (DS.collar_zero ⟨p, p.2.1⟩).symm,
      ← DS.isOpenEmbedding.map_nhds_eq, eventually_map]
    filter_upwards [hside p ⟨hp, p.2.1⟩] with q hq hqP h
    rw [show DS.coord ⟨_, h⟩ = q from DS.isOpenEmbedding.injective (DS.collar_coord ⟨_, h⟩)]
    exact hq hqP
  obtain ⟨z₁, hz₁⟩ :
      (closure (pathComponentIn (g '' DS.surface \ DS.surface) y₀) ∩ DS.surface).Nonempty := by
    by_contra hno
    have hTlp := (g.image DS.surface).symm.isOpenEmbedding.locallyPathConnectedSpace
    have hcl : IsClosed (pathComponentIn (g '' DS.surface \ DS.surface) y₀) :=
      closure_subset_iff_isClosed.1 fun y hy => SideCrossing.closure_piece_sdiff_subset
        (DS.isCompact.image g.continuous).isClosed DS.isCompact.isClosed
        ⟨hy, fun h => hno ⟨y, hy, h⟩⟩
    obtain ⟨γ, hγ⟩ := hy₀.1
    let γ' : C(unitInterval, ↥(g '' DS.surface)) := ⟨fun t => ⟨γ t, hγ t⟩, by fun_prop⟩
    have h0 : (γ' 0 : M) ∈ pathComponentIn (g '' DS.surface \ DS.surface) y₀ :=
      (isPreconnected_range γ'.continuous).subset_isClopen
        ⟨hcl.preimage continuous_subtype_val, SideCrossing.isOpen_piece DS.isCompact.isClosed⟩
        ⟨γ' 1, mem_range_self 1,
          show γ 1 ∈ pathComponentIn (g '' DS.surface \ DS.surface) y₀ from
            γ.target.symm ▸ mem_pathComponentIn_self hy₀'⟩ (mem_range_self 0)
    exact (pathComponentIn_subset h0).2 (show γ 0 ∈ DS.surface by rwa [γ.source])
  refine ⟨D', hD', y₀, hy₀', ⟨z₁, hz₁⟩, hoff, hpaths, hP, ?_⟩
  have hT := hSm.of_homeomorph (g.image DS.surface)
  revert hT hTE hy₀' hP hpaths hz₁ hoff C
  rw [← hD']
  intros
  exact exists_pieceRegion hM hπ₂ _ hSinj hjoin ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›

end Canon

end
