/-
The stages of an isotopy from the identity keep every boundary edge of an ideal triangulation.
-/
import Canon.Lemmas.Surface.IdealRealization.BoundaryComponents

/-!
# An isotopy from the identity keeps the boundary edges

Let `T` be an ideal triangulation of a space `S` and let `H : [0, 1] × S → S` be a continuous
family of homeomorphisms of `S` starting at the identity.  Every stage of `H` maps the boundary
of `S` onto itself, and the boundary edges of `T` are the connected components of the boundary;
as the family starts at the identity, every stage maps every boundary edge onto itself.

## Main statement

* `Surface.IdealTriangulation.image_edgeSet_of_isHomeomorph`: the statement above.
-/

open Set Topology
open scoped unitInterval

namespace Surface

namespace IdealTriangulation

variable {S F E : Type*} [TopologicalSpace S] (T : IdealTriangulation S F E)

/-- **An isotopy from the identity keeps the boundary edges.**  If `H` is a continuous family of
homeomorphisms of a space with an ideal triangulation, parametrised by the unit interval and
starting at the identity, then every stage of `H` maps every boundary edge onto itself. -/
theorem image_edgeSet_of_isHomeomorph (H : C(I × S, S)) (h0 : ∀ x, H (0, x) = x)
    (hH : ∀ t : I, IsHomeomorph fun x => H (t, x)) {e : E} (he : T.IsBoundaryEdge e) (t : I) :
    (fun x => H (t, x)) '' T.edgeSet e = T.edgeSet e := by
  classical
  have := T.finite_edges
  have hB := T.topBoundary_eq_iUnion_edgeSet
  -- every stage maps the boundary onto itself
  have hstage : ∀ t : I, (fun x => H (t, x)) '' TopManifold.boundary 2 S =
      TopManifold.boundary 2 S := fun t => TopManifold.image_boundary (hH t).homeomorph
  -- a point of a boundary edge stays in this edge
  have hstay : ∀ e' : E, T.IsBoundaryEdge e' → ∀ x ∈ T.edgeSet e', ∀ t : I,
      H (t, x) ∈ T.edgeSet e' := by
    intro e' he' x hx
    have hxB : x ∈ TopManifold.boundary 2 S := by
      rw [hB]
      exact mem_iUnion.2 ⟨⟨e', he'⟩, hx⟩
    have hγ : Continuous fun t : I => H (t, x) :=
      H.continuous.comp (Continuous.prodMk continuous_id continuous_const)
    have hγB : ∀ t : I, H (t, x) ∈ TopManifold.boundary 2 S := fun t => by
      rw [← hstage t]
      exact mem_image_of_mem _ hxB
    set A : Set I := {t | H (t, x) ∈ T.edgeSet e'} with hA
    have hAclosed : IsClosed A := (T.isClosed_edgeSet e').preimage hγ
    have hAc : Aᶜ = {t : I | H (t, x) ∈ ⋃ e'' ∈ {e'' : E | e'' ≠ e'}, T.edgeSet e''} := by
      ext t
      constructor
      · intro hne
        have h1 := hγB t
        rw [hB] at h1
        obtain ⟨e'', h2⟩ := mem_iUnion.1 h1
        refine mem_iUnion₂.2 ⟨e''.1, fun h => hne ?_, h2⟩
        change H (t, x) ∈ T.edgeSet e'
        rw [← h]
        exact h2
      · intro ht h3
        obtain ⟨e'', hne, h2⟩ := mem_iUnion₂.1 ht
        exact (T.edgeSet_disjoint hne).le_bot ⟨h2, h3⟩
    have hAopen : IsOpen A := by
      rw [← isClosed_compl_iff, hAc]
      exact ((toFinite {e'' : E | e'' ≠ e'}).isClosed_biUnion
        fun e'' _ => T.isClosed_edgeSet e'').preimage hγ
    have hAuniv : A = univ :=
      IsClopen.eq_univ ⟨hAclosed, hAopen⟩ ⟨0, by change H (0, x) ∈ T.edgeSet e'; rwa [h0]⟩
    intro t
    have : t ∈ A := hAuniv ▸ mem_univ t
    exact this
  refine Subset.antisymm (image_subset_iff.2 fun x hx => hstay e he x hx t) fun y hy => ?_
  have hyB : y ∈ TopManifold.boundary 2 S := by
    rw [hB]
    exact mem_iUnion.2 ⟨⟨e, he⟩, hy⟩
  rw [← hstage t] at hyB
  obtain ⟨x, hxB, rfl⟩ := hyB
  rw [hB] at hxB
  obtain ⟨⟨e', he'⟩, hx⟩ := mem_iUnion.1 hxB
  have h1 := hstay e' he' x hx t
  have hee' : e' = e := by
    by_contra hne
    exact (T.edgeSet_disjoint hne).le_bot ⟨h1, hy⟩
  exact ⟨x, hee' ▸ hx, rfl⟩

end IdealTriangulation

end Surface
