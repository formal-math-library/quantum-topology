/-
A spanning disc, or one in a covering, shows that the boundary is not injective.
-/
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.NormalDisc
import Canon.Other.Proofs.Lemmas.Topology.CircleMapLoop
import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion
import Canon.Other.Proofs.Manifold.NormalSurface
import Canon.Other.Proofs.Manifold.ThreeManifold.Incompressible

/-!
# Spanning discs and injectivity of the boundary

The rim of a spanning disc is null-homotopic in the manifold and not in the boundary, so the
boundary is not injective on fundamental groups.  The same holds when the disc lies in a covering,
as the preimage of an injective set under a covering map is injective.

## Main results

* `NormalSurfaces.Haken.not_isPi1Injective_boundary_of_isSpanningDisc`
* `NormalSurfaces.Haken.isPi1Injective_preimage`
* `NormalSurfaces.Haken.not_isPi1Injective_of_covering_spanningDisc`
* `NormalSurfaces.Haken.not_isPi1Injective_of_isOddSpanning`
-/

open Set Topology Metric

namespace NormalSurfaces.Haken

/-- A part of the boundary that holds the rim of a spanning disc is not injective on fundamental
groups. -/
theorem not_isPi1Injective_of_isSpanningDisc_subset {M : Type*} [TopologicalSpace M]
    {D S : Set M} (hD : Canon.IsSpanningDisc D) (hS : S ⊆ Canon.manifoldBoundary 3 M)
    (hDS : D ∩ Canon.manifoldBoundary 3 M ⊆ S) : ¬ Canon.IsPi1Injective S := by
  obtain ⟨-, -, ⟨h⟩, c, -, hr, hne⟩ := hD
  intro hinj
  have : ContractibleSpace D := by
    have : ContractibleSpace Canon.ClosedDisc :=
      (convex_closedBall (0 : ℂ) 1).contractibleSpace (nonempty_closedBall.2 zero_le_one)
    exact h.contractibleSpace
  have hmem : ∀ u, (c u : M) ∈ D := fun u => hr.subset (mem_range_self u)
  let c' : C(Circle, S) := ⟨fun u => ⟨c u, hDS ⟨hmem u, (c u).2⟩⟩,
    (continuous_subtype_val.comp c.continuous).subtype_mk _⟩
  have hc' : c'.Nullhomotopic :=
    Canon.nullhomotopic_of_injective ⟨Subtype.val, continuous_subtype_val⟩ c' (hinj _)
      (((id_nullhomotopic D).comp_left ⟨fun u => ⟨c u, hmem u⟩,
        (continuous_subtype_val.comp c.continuous).subtype_mk _⟩).comp_right
        (⟨Subtype.val, continuous_subtype_val⟩ : C(D, M)))
  exact hne (hc'.comp_right ⟨Set.inclusion hS, continuous_inclusion hS⟩)

/-- The boundary of a manifold with a spanning disc is not injective on fundamental groups. -/
theorem not_isPi1Injective_boundary_of_isSpanningDisc {M : Type*} [TopologicalSpace M]
    {D : Set M} (hD : Canon.IsSpanningDisc D) :
    ¬ Canon.IsPi1Injective (Canon.manifoldBoundary 3 M) :=
  not_isPi1Injective_of_isSpanningDisc_subset hD subset_rfl inter_subset_right

/-- The preimage of an injective set under a covering map is injective. -/
theorem isPi1Injective_preimage {E M : Type*} [TopologicalSpace E] [TopologicalSpace M]
    {p : E → M} (hp : IsCoveringMap p) {S : Set M} (hS : Canon.IsPi1Injective S) :
    Canon.IsPi1Injective (p ⁻¹' S) := by
  intro x
  have hres : IsCoveringMap (S.restrictPreimage p) := hp.restrictPreimage S
  refine (injective_iff_map_eq_one _).2 fun g hg => ?_
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  refine Path.Homotopic.Quotient.eq.2 (Path.Homotopic.Quotient.eq.1
    (hres.injective_path_homotopic_map x x ?_))
  have h1 := (Path.Homotopic.Quotient.eq.1 hg).map ⟨p, hp.continuous⟩
  refine (Canon.fundamentalGroup_map_injective_iff _ _).1 (hS (S.restrictPreimage p x))
    (Path.Homotopic.Quotient.mk (γ.map hres.continuous)) ?_
  exact Path.Homotopic.Quotient.eq.2 h1

/-- A covering map carries exactly the boundary to the boundary. -/
theorem manifoldBoundary_eq_preimage {n : ℕ} {E M : Type*} [TopologicalSpace E]
    [TopologicalSpace M] {p : E → M} (hp : IsCoveringMap p) :
    Canon.manifoldBoundary n E = p ⁻¹' Canon.manifoldBoundary n M := by
  ext x
  obtain ⟨e, hx, rfl⟩ := hp.isLocalHomeomorph x
  exact Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff e hx

/-- A spanning disc in a covering shows that the boundary below is not injective. -/
theorem not_isPi1Injective_of_covering_spanningDisc {E M : Type*} [TopologicalSpace E]
    [TopologicalSpace M] {p : E → M} (hp : IsCoveringMap p) {D : Set E}
    (hD : Canon.IsSpanningDisc D) : ¬ Canon.IsPi1Injective (Canon.manifoldBoundary 3 M) :=
  fun hinj => not_isPi1Injective_boundary_of_isSpanningDisc hD
    (manifoldBoundary_eq_preimage (n := 3) hp ▸ isPi1Injective_preimage hp hinj)

open Canon Triangulation TetraComplex in
/-- Admissible coordinates in a triangulated covering with a connected odd spanning pattern show
that the boundary below is not injective. -/
theorem not_isPi1Injective_of_isOddSpanning {E M : Type*} [TopologicalSpace E]
    [TopologicalSpace M] {p : E → M} (hp : IsCoveringMap p)
    (hE : IsTopologicalManifoldWithBoundary 3 E) [CompactSpace E] {T : Triangulation E}
    (hK : T.tetraComplex.IsPseudoManifold) {θ : (Fin T.numVertices → ℝ) → ℂ}
    {w : Fin T.numVertices → Fin T.numVertices → ZMod 2}
    (hθ : ContinuousOn θ (plBoundary 3 T.geometricComplex.space))
    (h0 : ∀ x ∈ plBoundary 3 T.geometricComplex.space, θ x ≠ 0) (hw : T.IsRootCocycle θ w)
    (v : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → ℕ)
    (hv : T.tetraComplex.IsAdmissible v)
    (hP : (ofVector hK hv).IsOddSpanning (T.tetraComplex.capEdges w))
    (hc : (ofVector hK hv).IsConnected) :
    ¬ Canon.IsPi1Injective (Canon.manifoldBoundary 3 M) := by
  obtain ⟨D, hD, -⟩ := exists_normal_disc hE hK hθ h0 hw v hv hP hc
  exact NormalSurfaces.Haken.not_isPi1Injective_of_covering_spanningDisc hp hD

end NormalSurfaces.Haken
