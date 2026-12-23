/-
The simplicial complex of dimension zero on a set of points.
-/
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The complex of dimension zero on a set of points

`Geometry.SimplicialComplex.ofPoints S` is the simplicial complex in a real vector space whose
faces are the singletons of the points of the set `S`. Its polyhedron is `S`, and it has finitely
many faces exactly when `S` is finite. For an infinite `S`, such as a segment, it is a complex
with infinitely many faces whose polyhedron is also that of a finite complex.

A complex with finitely many faces has an infinite polyhedron exactly when one of its faces has
two distinct vertices (`Geometry.SimplicialComplex.infinite_space_iff_exists_mem_faces_ne`).

The file depends on Mathlib alone.
-/

namespace Geometry.SimplicialComplex

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The complex whose faces are the singletons `{x}` of the points `x` of the set `S`. -/
def ofPoints (S : Set E) : SimplicialComplex ℝ E where
  faces := {t | ∃ x ∈ S, t = {x}}
  isRelLowerSet_faces := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨Finset.singleton_nonempty x, fun u hu hne => ⟨x, hx, ?_⟩⟩
    exact (Finset.subset_singleton_iff.1 hu).resolve_left hne.ne_empty
  indep := by
    rintro _ ⟨x, -, rfl⟩
    have : Subsingleton (({x} : Finset E) : Type _) :=
      ⟨fun a b => Subtype.ext
        ((Finset.mem_singleton.1 a.2).trans (Finset.mem_singleton.1 b.2).symm)⟩
    exact affineIndependent_of_subsingleton ℝ _
  inter_subset_convexHull := by
    rintro _ _ ⟨x, -, rfl⟩ ⟨y, -, rfl⟩
    simp only [Finset.coe_singleton, convexHull_singleton]
    rintro z ⟨hzx, hzy⟩
    rw [Set.mem_singleton_iff] at hzx hzy
    subst hzx
    subst hzy
    simp

/-- The faces of the complex of points of `S` are the singletons of the points of `S`. -/
theorem mem_faces_ofPoints {S : Set E} {t : Finset E} :
    t ∈ (ofPoints S).faces ↔ ∃ x ∈ S, t = {x} :=
  Iff.rfl

/-- The polyhedron of the complex of points of `S` is `S`. -/
theorem space_ofPoints (S : Set E) : (ofPoints S).space = S := by
  ext z
  rw [mem_space_iff]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hz⟩
    rw [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hz
    exact hz ▸ hx
  · intro hz
    refine ⟨{z}, ⟨z, hz, rfl⟩, ?_⟩
    rw [Finset.coe_singleton, convexHull_singleton]
    exact Set.mem_singleton z

/-- The complex of points of `S` has finitely many faces exactly when `S` is finite. -/
theorem finite_faces_ofPoints_iff (S : Set E) : (ofPoints S).faces.Finite ↔ S.Finite := by
  have h : (ofPoints S).faces = (fun x : E => ({x} : Finset E)) '' S := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
  rw [h]
  exact Set.finite_image_iff (Finset.singleton_injective.injOn)

/-- The polyhedron of a complex with a face that has two distinct vertices is infinite: it
contains the segment between them. -/
theorem infinite_space_of_mem_faces_of_ne {K : SimplicialComplex ℝ E} {s : Finset E}
    (hs : s ∈ K.faces) {p q : E} (hp : p ∈ s) (hq : q ∈ s) (hpq : p ≠ q) : K.space.Infinite := by
  have hseg : (segment ℝ p q).Infinite := by
    rw [segment_eq_image_lineMap]
    exact (Set.Icc_infinite zero_lt_one).image (AffineMap.lineMap_injective ℝ hpq).injOn
  refine hseg.mono fun x hx => K.convexHull_subset_space hs ?_
  exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ hp)
    (subset_convexHull ℝ _ hq) hx

/-- A complex with finitely many faces has an infinite polyhedron exactly when one of its faces
has two distinct vertices. -/
theorem infinite_space_iff_exists_mem_faces_ne {K : SimplicialComplex ℝ E}
    (hK : K.faces.Finite) :
    K.space.Infinite ↔ ∃ s ∈ K.faces, ∃ p ∈ s, ∃ q ∈ s, p ≠ q := by
  constructor
  · intro hinf
    by_contra hne
    push Not at hne
    refine hinf ((hK.biUnion fun s _ => s.finite_toSet).subset fun x hx => ?_)
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
    have hsv : (s : Set E) = {v} :=
      Set.eq_singleton_iff_unique_mem.2 ⟨hv, fun w hw => hne s hs w hw v hv⟩
    rw [hsv, convexHull_singleton, Set.mem_singleton_iff] at hxs
    exact Set.mem_biUnion hs (hxs ▸ hv)
  · rintro ⟨s, hs, p, hp, q, hq, hpq⟩
    exact infinite_space_of_mem_faces_of_ne hs hp hq hpq

/-- The faces of a complex with a finite polyhedron are the singletons of the points of the
polyhedron. -/
theorem faces_eq_image_singleton_of_finite_space {K : SimplicialComplex ℝ E}
    (hK : K.space.Finite) : K.faces = (fun x : E => ({x} : Finset E)) '' K.space := by
  have hsingle : ∀ s ∈ K.faces, ∃ v ∈ K.space, s = {v} := by
    intro s hs
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
    refine ⟨v, K.subset_space hs hv, Finset.eq_singleton_iff_unique_mem.2 ⟨hv, fun w hw => ?_⟩⟩
    by_contra hne
    exact infinite_space_of_mem_faces_of_ne hs hw hv hne hK
  ext s
  constructor
  · intro hs
    obtain ⟨v, hv, rfl⟩ := hsingle s hs
    exact ⟨v, hv, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
    obtain ⟨v, -, rfl⟩ := hsingle s hs
    rw [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hxs
    exact hxs ▸ hs

/-- A complex whose faces are the singletons of the points of a set `S` has the polyhedron
`S`. -/
theorem space_eq_of_faces_eq_image_singleton {K : SimplicialComplex ℝ E} {S : Set E}
    (hK : K.faces = (fun x : E => ({x} : Finset E)) '' S) : K.space = S := by
  ext x
  rw [mem_space_iff, hK]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, hx⟩
    rw [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hx
    exact hx ▸ hv
  · intro hx
    refine ⟨{x}, ⟨x, hx, rfl⟩, ?_⟩
    rw [Finset.coe_singleton, convexHull_singleton]
    exact Set.mem_singleton x

end Geometry.SimplicialComplex
