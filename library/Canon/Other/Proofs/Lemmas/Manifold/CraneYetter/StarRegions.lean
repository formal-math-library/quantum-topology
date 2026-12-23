import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.SolidTorusExtension
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.StarPicture

/-!
# The caps of the regions of a star picture

Every region contains, over the outside of its star, a cap: an open chart of the whole space,
which meets no other region and no solid torus. The picture carries what is left of a region to
the sphere less cones and cut strands, inside its star.

## Main definitions

* `Canon.CraneYetter.StarPicture.cap`

## Main results

* `Canon.CraneYetter.StarPicture.isOpenEmbedding_cap`
* `Canon.CraneYetter.StarPicture.mem_cutExterior`
-/

open Set Metric Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon.CraneYetter.StarPicture

open Link Link.IsOpenTubeFamily

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {L : Link} {κ ι τ Y : Type} [TopologicalSpace Y] {A : ArchSystem L κ}
  (P : StarPicture A ι τ Y)

/-- Off the outside of a star lies the closed star. -/
theorem mem_star_of_notMem_outer {i : ι} {q : SphereThree} (h : q ∉ P.outer i '' ball 0 1) :
    q ∈ P.star i '' closedBall 0 1 :=
  not_not.1 fun h' => h (P.image_outer i ▸ h')

/-- Off the open star lies the closed outside. -/
theorem mem_outer_of_notMem_star {i : ι} {q : SphereThree} (h : q ∉ P.star i '' ball 0 1) :
    q ∈ P.outer i '' closedBall 0 1 := by
  by_cases hq : q ∈ P.star i '' closedBall 0 1
  · obtain ⟨v, hv, rfl⟩ := hq
    have hv' : v ∈ sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm]
      exact le_antisymm (mem_closedBall_zero_iff.1 hv)
        (not_lt.1 fun hlt => h ⟨v, mem_ball_zero_iff.2 hlt, rfl⟩)
    exact ⟨v, sphere_subset_closedBall hv', P.outer_eq_star i v hv'⟩
  · exact image_mono ball_subset_closedBall (P.image_outer i ▸ hq)

/-- Only the sphere of a star is in the star and in the range of the chart of its outside, up to
radius one. -/
theorem exists_sphere_of_notMem {i : ι} {q : SphereThree} (h : q ∈ P.star i '' closedBall 0 1)
    (h' : q ∉ P.star i '' ball 0 1) :
    ∃ v ∈ sphere (0 : E) 1, P.star i v = q := by
  obtain ⟨v, hv, rfl⟩ := h
  exact ⟨v, mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hv)
    (not_lt.1 fun hlt => h' ⟨v, mem_ball_zero_iff.2 hlt, rfl⟩)), rfl⟩

/-- Cones lie in the open stars. -/
theorem cone_subset_ball (t : κ) (b : Bool) :
    A.openCone t b ∪ A.coneBoundary t b ⊆ P.star (P.side t b) '' ball 0 1 := fun q hq => by
  by_contra h
  obtain ⟨v, hv, rfl⟩ := P.exists_sphere_of_notMem (P.cone_subset t b hq) h
  exact disjoint_left.1 (P.disjoint_outer_cone t b)
    ⟨v, P.outer_eq_star _ v hv⟩ hq

/-- The picture of a region contains the chart of the outside of its star. -/
theorem range_outer_subset (i : ι) : range (P.outer i) ⊆ P.picture i '' P.region i := by
  intro q hq
  rw [P.image_picture i]
  rintro (h | h)
  · simp only [mem_iUnion] at h
    obtain ⟨t, b, rfl, h⟩ := h
    exact disjoint_left.1 (P.disjoint_outer_cone t b) hq (.inl h)
  · exact disjoint_left.1 (P.disjoint_outer_cutTubes i) hq h

/-- The sphere less cones and cut strands consists of the points in the pictures of all regions. -/
theorem mem_cutExterior_iff {q : SphereThree} :
    q ∈ A.cutExterior ↔ ∀ i, q ∈ P.picture i '' P.region i := by
  simp only [P.image_picture, mem_compl_iff, mem_union, mem_iUnion, ArchSystem.cutExterior,
    mem_sdiff, mem_inter_iff]
  refine ⟨fun h i => ?_, fun h => ⟨?_, ?_⟩⟩
  · rintro (⟨t, b, -, hq⟩ | ⟨hq, -⟩)
    exacts [h.1 ⟨t, b, hq⟩, h.2 hq]
  · rintro ⟨t, b, hq⟩
    exact h (P.side t b) (.inl ⟨t, b, rfl, hq⟩)
  · intro hq
    obtain ⟨i, hi⟩ := mem_iUnion.1 (P.cutTubes_subset hq)
    exact h i (.inr ⟨hq, hi⟩)

/-- The part of the picture of a region in its star avoids all cones and cut strands. -/
theorem mem_cutExterior {i : ι} {y : Y} (hy : y ∈ P.region i)
    (h : P.picture i y ∈ P.star i '' closedBall 0 1) : P.picture i y ∈ A.cutExterior := by
  refine P.mem_cutExterior_iff.2 fun j => ?_
  rcases eq_or_ne j i with rfl | hj
  · exact mem_image_of_mem _ hy
  · exact P.range_outer_subset j (image_subset_range _ _ (P.mem_outer_of_notMem_star fun h' =>
      disjoint_left.1 (P.disjoint_star hj) (image_mono ball_subset_closedBall h') h))

/-- The outsides of all stars avoid cones and cut strands. -/
theorem mem_cutExterior_of_notMem_stars {q : SphereThree}
    (h : q ∈ (⋃ i, P.star i '' ball 0 1)ᶜ) : q ∈ A.cutExterior :=
  P.mem_cutExterior_iff.2 fun j => P.range_outer_subset j (image_subset_range _ _
    (P.mem_outer_of_notMem_star fun h' => h (mem_iUnion.2 ⟨j, h'⟩)))

/-- The cap of a region: its part over the outside of the star. -/
def cap (i : ι) (v : E) : Y := (P.range_outer_subset i ⟨v, rfl⟩).choose

/-- A cap lies in its region. -/
theorem cap_mem (i : ι) (v : E) : P.cap i v ∈ P.region i :=
  (P.range_outer_subset i ⟨v, rfl⟩).choose_spec.1

/-- The picture of a cap is the chart of the outside of the star. -/
@[simp]
theorem picture_cap (i : ι) (v : E) : P.picture i (P.cap i v) = P.outer i v :=
  (P.range_outer_subset i ⟨v, rfl⟩).choose_spec.2

/-- A point of a region pictured outside the star is a point of the cap. -/
theorem cap_eq {i : ι} {y : Y} (hy : y ∈ P.region i) {v : E}
    (h : P.picture i y = P.outer i v) : P.cap i v = y :=
  P.injOn_picture i (P.cap_mem i v) hy (by rw [picture_cap, h])

/-- The caps are injective. -/
theorem injective_cap (i : ι) : Injective (P.cap i) := fun v w e =>
  (P.isOpenEmbedding_outer i).injective (by rw [← P.picture_cap, e, P.picture_cap])

/-- A cap meets no other region. -/
theorem eq_of_cap_mem {i j : ι} {v : E} (h : P.cap i v ∈ P.region j) : i = j := by
  by_contra hne
  obtain ⟨t, hface, hsub⟩ := P.mem_face_of_mem_inter i j hne _ ⟨P.cap_mem i v, h⟩
  obtain ⟨b, rfl⟩ := hsub (mem_insert i {j})
  exact disjoint_left.1 (P.disjoint_outer_cone t b) ⟨v, rfl⟩
    (.inr (P.picture_cap (P.side t b) v ▸ (P.mem_face_iff t b _ (P.cap_mem _ v)).1 hface))

/-- A cap meets no solid torus. -/
theorem cap_ne_torus {i : ι} {v : E} {Δ : τ} {p : Circle × ℂ} (hp : ‖p.2‖ ≤ 1) :
    P.cap i v ≠ P.torus Δ p := fun e => by
  have h := (P.picture_torus i Δ p hp (e ▸ P.cap_mem i v)).2.1
  rw [← e, picture_cap] at h
  exact h (mem_range_self v)

/-- A cap is continuous. -/
theorem continuous_cap (i : ι) : Continuous (P.cap i) := by
  refine continuous_iff_isClosed.2 fun C hC => ?_
  convert (((P.isCompact_region i).inter_right hC).image_of_continuousOn
    ((P.continuousOn_picture i).mono inter_subset_left)).isClosed.preimage
    (P.isOpenEmbedding_outer i).continuous using 1
  ext v
  refine ⟨fun hv => ⟨_, ⟨P.cap_mem i v, hv⟩, P.picture_cap i v⟩, ?_⟩
  rintro ⟨y, ⟨hy, hyC⟩, e⟩
  show P.cap i v ∈ C
  rwa [P.cap_eq hy e]

variable [T2Space Y] [Finite ι] [Finite τ]

/-- A cap is an open chart of the space. -/
theorem isOpenEmbedding_cap (i : ι) : IsOpenEmbedding (P.cap i) := by
  refine .of_continuous_injective_isOpenMap (P.continuous_cap i) (P.injective_cap i) fun U hU => ?_
  have hopen := (P.isOpenEmbedding_outer i).isOpenMap U hU
  have hclosed : IsClosed ((P.region i ∩ P.picture i ⁻¹' (P.outer i '' U)ᶜ) ∪
      (⋃ (j) (_ : j ≠ i), P.region j) ∪ ⋃ Δ, P.torus Δ '' solidSet) :=
    (((P.continuousOn_picture i).preimage_isClosed_of_isClosed (P.isCompact_region i).isClosed
      hopen.isClosed_compl).union (isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite
        fun _ => (P.isCompact_region j).isClosed)).union (isClosed_iUnion_of_finite fun Δ =>
      (isCompact_solidSet.image_of_continuousOn (P.continuousOn_torus Δ)).isClosed)
  convert hclosed.isOpen_compl using 1
  refine Subset.antisymm (image_subset_iff.2 fun v hv => ?_) fun y hy => ?_
  · rintro ((⟨-, h⟩ | h) | h)
    · exact h ⟨v, hv, (P.picture_cap i v).symm⟩
    · simp only [mem_iUnion] at h
      obtain ⟨j, hj, h⟩ := h
      exact hj (P.eq_of_cap_mem h).symm
    · obtain ⟨Δ, p, hp, e⟩ := mem_iUnion.1 h
      exact P.cap_ne_torus hp e.symm
  · rcases P.cover y with ⟨j, hj⟩ | ⟨Δ, p, hp, e⟩
    · obtain rfl : j = i :=
        by_contra fun hne => hy (.inl (.inr (mem_iUnion₂.2 ⟨j, hne, hj⟩)))
      obtain ⟨v, hv, e⟩ : P.picture j y ∈ P.outer j '' U :=
        by_contra fun h => hy (.inl (.inl ⟨hj, h⟩))
      exact ⟨v, hv, P.cap_eq hj e.symm⟩
    · exact absurd (.inr (mem_iUnion.2 ⟨Δ, p, hp, e⟩)) hy

end Canon.CraneYetter.StarPicture

end
