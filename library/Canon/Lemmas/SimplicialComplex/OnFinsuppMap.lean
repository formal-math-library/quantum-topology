/-
Standard realisations under a change of the vertex type.
-/
import Canon.Lemmas.SimplicialComplex.OnFinsupp

/-!
# Standard realisations under a map of the vertex type

A map `f : ι → κ` of vertex types induces the linear map `Finsupp.lmapDomain ℝ ℝ f` from
`ι →₀ ℝ` to `κ →₀ ℝ`, which sends the basis vector of `i` to the basis vector of `f i`.

* `Geometry.SimplicialComplex.image_lmapDomain_space_onFinsupp`: it takes the polyhedron of the
  standard realisation of an abstract complex `P` onto the polyhedron of the standard realisation
  of the image complex `P.map f`.
* `Geometry.SimplicialComplex.image_image_setOf_nonempty`: the images under an injective map of
  the nonempty finite sets are the nonempty finite sets in its range.
* `Geometry.SimplicialComplex.properFaces`: the abstract complex of the nonempty proper subsets
  of `Fin (n + 1)`, the boundary of the `n`-simplex.
* `Geometry.SimplicialComplex.image_succAbove_setOf_nonempty`,
  `Geometry.SimplicialComplex.image_succAbove_faces_properFaces`: the nonempty sets of vertices of
  `Fin (n + 2)` that miss the vertex `k`, and those of them that together with `k` are not all of
  `Fin (n + 2)`, are the images under `k.succAbove` of the nonempty subsets and of the nonempty
  proper subsets of `Fin (n + 1)`.

The file depends on Mathlib alone.
-/

open Set

namespace Geometry.SimplicialComplex

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The map induced by `f` takes the basis vectors indexed by `u` to the basis vectors indexed by
the image of `u`. -/
theorem image_lmapDomain_image_single (f : ι → κ) (u : Finset ι) :
    (u.image fun i => Finsupp.single i (1 : ℝ)).image (Finsupp.lmapDomain ℝ ℝ f) =
      (u.image f).image fun j => Finsupp.single j (1 : ℝ) := by
  rw [Finset.image_image, Finset.image_image]
  refine Finset.image_congr fun i _ => ?_
  simp [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- The map induced by `f` takes the polyhedron of the standard realisation of `P` onto the
polyhedron of the standard realisation of the image complex `P.map f`. -/
theorem image_lmapDomain_space_onFinsupp (P : PreAbstractSimplicialComplex ι) (f : ι → κ) :
    Finsupp.lmapDomain ℝ ℝ f '' (onFinsupp (𝕜 := ℝ) P).space =
      (onFinsupp (𝕜 := ℝ) (P.map f)).space := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.1 hx
    obtain ⟨u, hu, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp ht
    refine mem_space_iff.2 ⟨(u.image f).image fun j => Finsupp.single j (1 : ℝ),
      (image_single_mem_faces_onFinsupp _ _).2 ⟨u, hu, rfl⟩, ?_⟩
    rw [← image_lmapDomain_image_single, Finset.coe_image, ← LinearMap.image_convexHull]
    exact mem_image_of_mem _ hxt
  · intro hy
    obtain ⟨t, ht, hyt⟩ := mem_space_iff.1 hy
    obtain ⟨w, ⟨u, hu, rfl⟩, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp ht
    rw [← image_lmapDomain_image_single, Finset.coe_image, ← LinearMap.image_convexHull] at hyt
    obtain ⟨x, hx, rfl⟩ := hyt
    exact ⟨x, (onFinsupp (𝕜 := ℝ) P).convexHull_subset_space
      ((image_single_mem_faces_onFinsupp P u).2 hu) hx, rfl⟩

omit [DecidableEq ι] in
/-- The images under an injective map `f` of the nonempty finite sets are the nonempty finite
sets contained in the range of `f`. -/
theorem image_image_setOf_nonempty {f : ι → κ} (hf : Function.Injective f) :
    (fun u : Finset ι => u.image f) '' {u | u.Nonempty} =
      {t : Finset κ | t.Nonempty ∧ (t : Set κ) ⊆ Set.range f} := by
  ext t
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨hu.image f, fun x hx => ?_⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact mem_range_self i
  · rintro ⟨hne, hsub⟩
    have himg : (t.preimage f hf.injOn).image f = t := by
      classical
      rw [Finset.image_preimage]
      exact Finset.filter_true_of_mem fun x hx => hsub hx
    exact ⟨t.preimage f hf.injOn, Finset.image_nonempty.1 (himg ▸ hne), himg⟩

/-- The abstract complex of the nonempty proper subsets of `Fin (n + 1)`: the boundary of the
`n`-simplex. -/
def properFaces (n : ℕ) : PreAbstractSimplicialComplex (Fin (n + 1)) where
  faces := {s | s.Nonempty ∧ s ≠ Finset.univ}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨hs.1, fun t hts ht => ⟨ht, ?_⟩⟩
    rintro rfl
    exact hs.2 (Finset.univ_subset_iff.1 hts)

/-- The nonempty sets of vertices of `Fin (n + 2)` that miss `k` are the images under
`k.succAbove` of the nonempty sets of vertices of `Fin (n + 1)`. -/
theorem image_succAbove_setOf_nonempty (n : ℕ) (k : Fin (n + 2)) :
    (fun u : Finset (Fin (n + 1)) => u.image k.succAbove) '' {u | u.Nonempty} =
      {t : Finset (Fin (n + 2)) | t.Nonempty ∧ Disjoint t {k}} := by
  ext t
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨hu.image _, Finset.disjoint_singleton_right.2 fun hk => ?_⟩
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hk
    exact Fin.succAbove_ne k j hj
  · rintro ⟨hne, hk⟩
    rw [Finset.disjoint_singleton_right] at hk
    have himg : (Finset.univ.filter fun j => k.succAbove j ∈ t).image k.succAbove = t := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact hj
      · intro hx
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (x := x) (y := k) fun h => hk (h ▸ hx)
        exact ⟨j, hx, rfl⟩
    refine ⟨Finset.univ.filter fun j => k.succAbove j ∈ t, ?_, himg⟩
    exact Finset.image_nonempty.1 (himg ▸ hne)

/-- The nonempty sets of vertices of `Fin (n + 2)` that miss `k` and together with `k` are not
all of `Fin (n + 2)` are the images under `k.succAbove` of the nonempty proper subsets of
`Fin (n + 1)`. -/
theorem image_succAbove_faces_properFaces (n : ℕ) (k : Fin (n + 2)) :
    (fun u : Finset (Fin (n + 1)) => u.image k.succAbove) '' (properFaces n).faces =
      {t : Finset (Fin (n + 2)) |
        t.Nonempty ∧ Disjoint t {k} ∧ t ∪ {k} ∈ (properFaces (n + 1)).faces} := by
  ext t
  constructor
  · rintro ⟨u, ⟨hu, hne⟩, rfl⟩
    have hmem := (image_succAbove_setOf_nonempty n k).subset ⟨u, hu, rfl⟩
    refine ⟨hmem.1, hmem.2, hmem.1.mono Finset.subset_union_left, fun huniv => hne ?_⟩
    refine Finset.eq_univ_iff_forall.2 fun j => ?_
    have hj : k.succAbove j ∈ u.image k.succAbove ∪ {k} := huniv ▸ Finset.mem_univ _
    rcases Finset.mem_union.1 hj with h | h
    · obtain ⟨j', hj', hjj'⟩ := Finset.mem_image.1 h
      exact Fin.succAbove_right_injective hjj' ▸ hj'
    · exact absurd (Finset.mem_singleton.1 h) (Fin.succAbove_ne k j)
  · rintro ⟨hne, hk, -, huniv⟩
    obtain ⟨u, hu, rfl⟩ := (image_succAbove_setOf_nonempty n k).superset ⟨hne, hk⟩
    refine ⟨u, ⟨hu, fun h => huniv ?_⟩, rfl⟩
    refine Finset.eq_univ_iff_forall.2 fun x => ?_
    by_cases hx : x = k
    · exact Finset.mem_union_right _ (Finset.mem_singleton.2 hx)
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hx
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (h ▸ Finset.mem_univ j))

end Geometry.SimplicialComplex
