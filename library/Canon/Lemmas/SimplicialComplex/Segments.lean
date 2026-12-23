import Canon.Lemmas.SimplicialComplex.BasisRealization
import Mathlib.Topology.Algebra.Affine
import Mathlib.Topology.UnitInterval

/-!
# Segments in the polyhedron of a combinatorial manifold of positive dimension

* `Geometry.SimplicialComplex.exists_ne_segment_subset_space`: in a combinatorial manifold with
  boundary of positive dimension every point of the polyhedron is an end of a segment of the
  polyhedron whose other end is a different point.
* `Geometry.SimplicialComplex.exists_space_eq_segment`: an infinite polyhedron of a complex with
  two vertices is the segment between them, a face of the complex.
* `Geometry.SimplicialComplex.not_isOpen_singleton_of_segment_subset`: an end of such a segment in
  a set of a topological vector space is not an isolated point of the set.
-/

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- In a combinatorial manifold with boundary of positive dimension every point of the polyhedron
is an end of a segment of the polyhedron whose other end is a different point: a point of a
simplex with two vertices is joined to one of them, and a vertex is joined to a vertex of its
link, which has a point since a combinatorial ball or sphere has one. -/
theorem exists_ne_segment_subset_space [DecidableEq E] {K : SimplicialComplex ℝ E} {m : ℕ}
    (hK : K.IsCombinatorialManifoldWithBoundary (m + 1)) {y : E} (hy : y ∈ K.space) :
    ∃ w, w ≠ y ∧ segment ℝ y w ⊆ K.space := by
  obtain ⟨s, hs, hys⟩ := mem_space_iff.1 hy
  by_cases hsy : ∃ w ∈ s, w ≠ y
  · obtain ⟨w, hw, hwy⟩ := hsy
    exact ⟨w, hwy, ((convex_convexHull ℝ _).segment_subset hys (subset_convexHull ℝ _ hw)).trans
      (K.convexHull_subset_space hs)⟩
  · push Not at hsy
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
    have hyK : y ∈ K.vertices := hsy v hv ▸
      K.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
    have hlink : (K.link {y}).IsCombinatorialSphere m ∨ (K.link {y}).IsCombinatorialBall m :=
      hK.2 y hyK
    have hpoint : (K.link {y}).space.Nonempty := by
      rcases hlink with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
      · exact ⟨_, (e.invFun ⟨_, (single_zero_mem_space_stdSimplex_and_boundary m).2⟩).2⟩
      · exact ⟨_, (e.invFun ⟨_, (single_zero_mem_space_stdSimplex_and_boundary m).1⟩).2⟩
    obtain ⟨z, hz⟩ := hpoint
    obtain ⟨t, ht, -⟩ := mem_space_iff.1 hz
    obtain ⟨w, hw⟩ := (K.link {y}).nonempty_of_mem_faces ht
    have hwy : w ≠ y := fun h =>
      Finset.disjoint_left.1 ht.2.1 (Finset.mem_singleton_self y) (h ▸ hw)
    refine ⟨w, hwy, ((convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ ?_)
      (subset_convexHull ℝ _ ?_)).trans (K.convexHull_subset_space ht.2.2)⟩
    · exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_singleton_self y))
    · exact Finset.mem_coe.2 (Finset.mem_union_right _ hw)

/-- A complex with two vertices whose polyhedron is infinite is the edge between them. -/
theorem exists_space_eq_segment [DecidableEq E] {K : SimplicialComplex ℝ E}
    (hv : K.vertices.ncard = 2) (hinf : K.space.Infinite) :
    ∃ a b, a ≠ b ∧ {a, b} ∈ K.faces ∧ K.space = segment ℝ a b := by
  obtain ⟨a, b, hab, hvert⟩ := Set.ncard_eq_two.1 hv
  have hsub : ∀ t ∈ K.faces, t ⊆ {a, b} := by
    intro t ht x hx
    have : x ∈ K.vertices :=
      K.down_closed ht (Finset.singleton_subset_iff.2 hx) (Finset.singleton_nonempty x)
    rw [hvert] at this
    simpa using this
  have hedge : {a, b} ∈ K.faces := by
    by_contra hno
    refine hinf (((Set.finite_singleton b).insert a).subset fun x hx => ?_)
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.1 hx
    have hne : t ≠ {a, b} := fun h => hno (h ▸ ht)
    obtain ⟨v, rfl⟩ : ∃ v, t = {v} := by
      rw [← Finset.card_eq_one]
      have h1 := Finset.card_pos.2 (K.nonempty_of_mem_faces ht)
      have h2 := Finset.card_lt_card ((hsub t ht).ssubset_of_ne hne)
      have h3 := Finset.card_pair hab
      omega
    rw [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hxt
    simpa [hxt] using hsub _ ht (Finset.mem_singleton_self v)
  refine ⟨a, b, hab, hedge, Set.Subset.antisymm (fun x hx => ?_) ?_⟩
  · obtain ⟨t, ht, hxt⟩ := mem_space_iff.1 hx
    rw [← convexHull_pair]
    exact convexHull_mono (by simpa using Finset.coe_subset.2 (hsub t ht)) hxt
  · rw [← convexHull_pair]
    simpa using K.convexHull_subset_space hedge

/-- A point of a set in a topological vector space that is an end of a segment of the set, with
a different point as the other end, is not an isolated point of the set. -/
theorem not_isOpen_singleton_of_segment_subset [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] {S : Set E} {y w : E} (hy : y ∈ S) (hwy : w ≠ y)
    (hseg : segment ℝ y w ⊆ S) : ¬ IsOpen ({⟨y, hy⟩} : Set S) := by
  intro hopen
  have hmem : ∀ t : unitInterval, AffineMap.lineMap y w (t : ℝ) ∈ S := fun t =>
    hseg (segment_eq_image_lineMap ℝ y w ▸ Set.mem_image_of_mem _ t.2)
  have hcont : Continuous fun t : unitInterval => (⟨AffineMap.lineMap y w (t : ℝ), hmem t⟩ : S) :=
    (AffineMap.lineMap_continuous.comp continuous_subtype_val).subtype_mk _
  have hpre : (fun t : unitInterval => (⟨AffineMap.lineMap y w (t : ℝ), hmem t⟩ : S)) ⁻¹'
      {⟨y, hy⟩} = {0} := by
    ext t
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.mk.injEq,
      AffineMap.lineMap_eq_left_iff, hwy.symm, false_or]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  have hclopen : IsClopen ({0} : Set unitInterval) :=
    ⟨isClosed_singleton, hpre ▸ hopen.preimage hcont⟩
  rcases isClopen_iff.1 hclopen with h | h
  · exact Set.singleton_ne_empty _ h
  · exact zero_ne_one (Set.mem_singleton_iff.1 (h ▸ Set.mem_univ (1 : unitInterval))).symm

end Geometry.SimplicialComplex
