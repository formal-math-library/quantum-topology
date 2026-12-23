/-
The points of a coloured graph in the sphere, seen in its marks.
-/
import Canon.Lemmas.PlaneMaps.Deform.Context
import Canon.Lemmas.PlaneMaps.Germs

/-!
# The points of a set of marks

The figure of a drawing is found from its marks, in a way that respects deformations.

## Main results

* `GraphMarks.figure_marks`: the figure of a drawing from its marks.
-/

open CategoryTheory MonoidalCategory StringDiagram Filter Set Topology

universe t v u

namespace CategoryTheory.PivotalCategoryB.GraphMarks

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {L : Type t}
  {obj : L → C}

/-- The points of a set of marks: those of the strands, with their limits, and the vertices. -/
def figure (M : Set (Mark obj)) : Set (OnePoint ℂ) :=
  closure {x | ∃ s, .inl s ∈ M ∧ s.2.NeBot ∧ s.2 ≤ 𝓝 x} ∪ {x | ∃ t, .inr t ∈ M ∧ t.1 = x}

theorem figure_union (M N : Set (Mark obj)) : figure (M ∪ N) = figure M ∪ figure N := by
  have h₁ : {x | ∃ s, .inl s ∈ M ∪ N ∧ s.2.NeBot ∧ s.2 ≤ 𝓝 x} =
      {x | ∃ s, .inl s ∈ M ∧ s.2.NeBot ∧ s.2 ≤ 𝓝 x} ∪
        {x | ∃ s, .inl s ∈ N ∧ s.2.NeBot ∧ s.2 ≤ 𝓝 x} := by
    ext x
    simp only [mem_union, or_and_right, exists_or, mem_ofPred_eq]
  have h₂ : {x | ∃ t, .inr t ∈ M ∪ N ∧ t.1 = x} =
      {x | ∃ t, .inr t ∈ M ∧ t.1 = x} ∪ {x | ∃ t, .inr t ∈ N ∧ t.1 = x} := by
    ext x
    simp only [mem_union, or_and_right, exists_or, mem_ofPred_eq]
  rw [figure, h₁, h₂, closure_union, union_union_union_comm]
  rfl

/-- A homeomorphism carries the points of marks to the points of their images. -/
theorem figure_image (φ : OnePoint ℂ ≃ₜ OnePoint ℂ) (M : Set (Mark obj)) :
    figure (Mark.map φ '' M) = φ '' figure M := by
  rw [figure, figure, image_union, φ.image_closure]
  congr 2
  · ext x
    constructor
    · rintro ⟨_, ⟨⟨c, F⟩ | t, hm, e⟩, hF, hx⟩
      · obtain rfl := Sum.inl_injective e
        refine ⟨φ.symm x, ⟨(c, F), hm, map_neBot_iff _ |>.1 hF, ?_⟩, φ.apply_symm_apply x⟩
        rw [φ.isInducing.nhds_eq_comap, φ.apply_symm_apply]
        exact map_le_iff_le_comap.1 hx
      · cases e
    · rintro ⟨x, ⟨⟨c, F⟩, hm, hF, hx⟩, rfl⟩
      exact ⟨_, ⟨_, hm, rfl⟩, hF.map φ, (map_mono hx).trans (φ.continuous.tendsto x)⟩
  · ext x
    constructor
    · rintro ⟨_, ⟨s | t, hm, e⟩, rfl⟩
      · cases e
      · obtain rfl := Sum.inr_injective e
        exact ⟨t.1, ⟨t, hm, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, hm, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, hm, rfl⟩, rfl⟩

/-- Marks in a closed set have their points in it. -/
theorem figure_subset {M : Set (Mark obj)} {S : Set (OnePoint ℂ)} (hS : IsClosed S)
    (h : ∀ m ∈ M, m.In S) : figure M ⊆ S := by
  refine union_subset (closure_minimal ?_ hS) ?_
  · rintro x ⟨s, hs, hF, hx⟩
    exact hS.closure_eq ▸ mem_closure_iff_clusterPt.2
      (hF.mono (le_inf hx (le_principal_iff.2 (h _ hs))))
  · rintro _ ⟨t, ht, rfl⟩
    exact (h _ ht).1

variable (K : Empty → SignedCoupon obj) [PivotalCategoryB C]

/-- **The figure of a drawing** from its marks. -/
theorem figure_marks (D : drawingRow K [] ⟶ drawingRow K []) :
    figure (marks K D) = (↑) '' picture K D := by
  rw [coe_image_picture, marks_eq_union, figure]
  congr 2
  · ext x
    constructor
    · rintro ⟨s, ⟨_, hs, ⟨⟩⟩ | ⟨_, -, ⟨⟩⟩, -, hx⟩
      exact ⟨s, hs, hx⟩
    · rintro ⟨_, ⟨a, ha, u, hu, hne, rfl⟩, hx⟩
      exact ⟨_, .inl ⟨_, ⟨a, ha, u, hu, hne, rfl⟩, rfl⟩, segmentGerm_neBot _ _, hx⟩
  · ext x
    constructor
    · rintro ⟨t, ⟨_, -, ⟨⟩⟩ | ⟨_, ht, ⟨⟩⟩, rfl⟩
      exact ⟨t, ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, .inr ⟨t, ht, rfl⟩, rfl⟩

omit [PivotalCategoryB C] in
/-- The strands at the vertices lie on the figure. -/
theorem picture_mem_of_mem_drawnStars {a : Drawings K} : ∀ {b : Drawings K} (d : a ⟶ b),
    ∀ t ∈ drawnStars K d, ∀ F ∈ t.2.2, (↑) '' picture K d ∈ F
  | _, .nil, _, ht, _, _ => absurd ht List.not_mem_nil
  | _, .cons d ⟨(p, .inl v, q), h⟩, t, ht, F, hF => by
    obtain ht | ht := List.mem_append.1 ht
    · exact mem_of_superset (picture_mem_of_mem_drawnStars d t ht F hF)
        (image_mono subset_union_left)
    · obtain rfl := List.mem_singleton.1 ht
      obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.1 hF
      exact mem_of_superset (image_mem_map self_mem_nhdsWithin) (image_mono fun x hx =>
        (mem_of_mem_vertex_strand d ⟨(p, .inl v, q), h⟩ hj (.inr hx)).1.1)
  | _, .cons d ⟨(_, .inr _, _), _⟩, t, ht, F, hF =>
    mem_of_superset (picture_mem_of_mem_drawnStars d t ht F hF) (image_mono subset_union_left)

/-- A mark of a drawing lies in its figure. -/
theorem in_picture_of_mem_marks {D : drawingRow K [] ⟶ drawingRow K []} {m : Mark obj}
    (hm : m ∈ marks K D) : m.In ((↑) '' picture K D) := by
  rw [marks_eq] at hm
  have h := picture_eq_union D
  obtain ⟨a, ha, u, hu, -, rfl⟩ | ⟨t, ht, n, rfl⟩ := hm
  · refine mem_of_superset (image_mem_map self_mem_nhdsWithin) (image_mono fun x hx => ?_)
    exact h ▸ .inl (mem_biUnion ha ((convex_segment _ _).segment_subset hu (right_mem_segment ℝ _ _)
      (openSegment_subset_segment ℝ _ _ hx)))
  · refine ⟨image_mono (h.symm ▸ subset_union_right)
      ((map_fst_drawnStars D).1 (List.mem_map.2 ⟨t, ht, rfl⟩)), fun F hF => ?_⟩
    exact picture_mem_of_mem_drawnStars K D t ht F (List.mem_rotate.1 hF)

/-- Two sets in which a mark of a drawing lies have a common point. -/
theorem inter_nonempty_of_in {D : drawingRow K [] ⟶ drawingRow K []} {m : Mark obj}
    (hm : m ∈ marks K D) {S T : Set (OnePoint ℂ)} (hS : m.In S) (hT : m.In T) :
    (S ∩ T).Nonempty := by
  rw [marks_eq] at hm
  obtain ⟨a, ha, u, hu, -, rfl⟩ | ⟨t, ht, n, rfl⟩ := hm
  · exact (segmentGerm_neBot u a.2.2).nonempty_of_mem (inter_mem hS hT)
  · exact ⟨t.1, hS.1, hT.1⟩

end CategoryTheory.PivotalCategoryB.GraphMarks
