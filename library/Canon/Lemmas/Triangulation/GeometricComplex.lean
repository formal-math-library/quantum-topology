/-
Triangulations from finite families of simplices in a topological vector space.
-/
import Canon.Lemmas.Triangulation.Realization
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Triangulations from finite geometric simplicial complexes

A finite family of simplices in a topological vector space that is the injective image of the
realisation of an abstract complex is triangulated by that complex.

## Main results

* `TriangulationB.nonempty_of_homeomorph_iUnion_closedFace`: a family of nonempty sets of
  vertices, closed under nonempty subsets, on any finite type, with a homeomorphism from the union
  of the closed faces of its members onto a space, gives a triangulation of the space (the
  vertices that occur are renumbered).
* `TriangulationB.nonempty_of_injOn_linearCombination`: for points `p i` of a topological vector
  space such that the map taking barycentric coordinates to the combination of the points is
  injective on the union of the closed faces, the union of the convex hulls of the faces is
  triangulated.
-/

open Set

namespace TriangulationB

open AbstractSimplicialComplex

variable {X : Type*} [TopologicalSpace X]

section Renumber

variable {κ : Type*} {m : ℕ}

/-- Extension by zero of a family of coordinates along an injection of the index types. -/
noncomputable def extendZero (f : Fin m ↪ κ) (y : Fin m → ℝ) (k : κ) : ℝ :=
  letI := Classical.decEq κ
  ∑ i, if f i = k then y i else 0

/-- Extension by zero is continuous. -/
theorem continuous_extendZero (f : Fin m ↪ κ) : Continuous (extendZero f) := by
  classical
  refine continuous_pi fun k => continuous_finsetSum _ fun i _ => ?_
  by_cases h : f i = k
  · simpa [h] using continuous_apply i
  · simpa [h] using continuous_const

/-- The extension by zero has the given coordinate at an index in the range. -/
theorem extendZero_apply (f : Fin m ↪ κ) (y : Fin m → ℝ) (i : Fin m) :
    extendZero f y (f i) = y i := by
  classical
  unfold extendZero
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [if_neg fun h => hj (f.injective h)]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- The extension by zero vanishes at an index outside the range. -/
theorem extendZero_of_notMem (f : Fin m ↪ κ) (y : Fin m → ℝ) {k : κ} (hk : ∀ i, f i ≠ k) :
    extendZero f y k = 0 := by
  classical
  unfold extendZero
  exact Finset.sum_eq_zero fun i _ => if_neg (hk i)

variable [Fintype κ]

/-- Extension by zero keeps the sum of the coordinates. -/
theorem sum_extendZero (f : Fin m ↪ κ) (y : Fin m → ℝ) : ∑ k, extendZero f y k = ∑ i, y i := by
  classical
  unfold extendZero
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by simp

/-- Extension by zero takes the closed face spanned by `s` onto the closed face spanned by the
image of `s`. -/
theorem extendZero_image_closedFace (f : Fin m ↪ κ) (s : Finset (Fin m)) :
    extendZero f '' closedFace s = closedFace (s.map f) := by
  classical
  ext z
  constructor
  · rintro ⟨y, ⟨⟨h0, h1⟩, hy⟩, rfl⟩
    refine ⟨⟨fun k => Finset.sum_nonneg fun i _ => ?_, by rw [sum_extendZero, h1]⟩,
      fun k hk => Finset.sum_eq_zero fun i _ => ?_⟩
    · split_ifs
      exacts [h0 i, le_rfl]
    · split_ifs with h
      · exact hy i fun his => hk (Finset.mem_map.2 ⟨i, his, h⟩)
      · rfl
  · rintro ⟨⟨h0, h1⟩, hz⟩
    have hext : extendZero f (z ∘ f) = z := by
      funext k
      by_cases hk : ∃ i, f i = k
      · obtain ⟨i, rfl⟩ := hk
        exact extendZero_apply f _ i
      · rw [extendZero_of_notMem f _ fun i hi => hk ⟨i, hi⟩]
        refine (hz k fun hks => hk ?_).symm
        obtain ⟨i, -, hi⟩ := Finset.mem_map.1 hks
        exact ⟨i, hi⟩
    refine ⟨z ∘ f, ⟨⟨fun i => h0 (f i), ?_⟩, fun i hi => hz (f i) fun h => hi ?_⟩, hext⟩
    · rw [← sum_extendZero f, hext, h1]
    · obtain ⟨j, hj, hji⟩ := Finset.mem_map.1 h
      rwa [← f.injective hji]

/-- A family of nonempty sets of vertices that is closed under nonempty subsets, on any finite
type, together with a homeomorphism from the union of the closed faces of its members onto a
space, gives a triangulation of the space: the vertices that occur are renumbered. -/
theorem nonempty_of_homeomorph_iUnion_closedFace (K : PreAbstractSimplicialComplex κ)
    (e : ↥(⋃ s ∈ K.faces, closedFace s) ≃ₜ X) : Nonempty (TriangulationB X) := by
  classical
  -- the vertices that occur, numbered
  let V : Finset κ := Finset.univ.filter fun v => {v} ∈ K.faces
  let f : Fin V.card ↪ κ := V.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hfV : ∀ i, {f i} ∈ K.faces := fun i =>
    (Finset.mem_filter.1 (V.equivFin.symm i).2).2
  have hrange : ∀ v, {v} ∈ K.faces → ∃ i, f i = v := fun v hv =>
    ⟨V.equivFin ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩⟩, by simp [f]⟩
  let K' : AbstractSimplicialComplex (Fin V.card) :=
    { faces := {s | s.map f ∈ K.faces}
      isRelLowerSet_faces := fun {s} hs =>
        ⟨Finset.map_nonempty.1 (K.isRelLowerSet_faces hs).1, fun t hts ht =>
          (K.isRelLowerSet_faces hs).2 (Finset.map_subset_map.2 hts) (Finset.map_nonempty.2 ht)⟩
      singleton_mem := fun i => by
        change ({i} : Finset (Fin V.card)).map f ∈ K.faces
        rw [Finset.map_singleton]
        exact hfV i }
  let g : K'.stdRealization → (κ → ℝ) := fun y => extendZero f y
  have hg : Topology.IsClosedEmbedding g :=
    ((continuous_extendZero f).comp continuous_subtype_val).isClosedEmbedding fun y y' h =>
      Subtype.ext <| funext fun i => by
        have := congrFun h (f i)
        simpa only [Function.comp_apply, extendZero_apply] using this
  have hrange : range g = ⋃ s ∈ K.faces, closedFace s := by
    have : range g = extendZero f '' K'.stdRealization := by
      ext z
      simp [g]
    rw [this, stdRealization, image_iUnion₂]
    simp only [extendZero_image_closedFace]
    ext z
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨s, hs, hz⟩
      exact ⟨_, hs, hz⟩
    · rintro ⟨t, ht, hz⟩
      have hmap : (Finset.univ.filter fun i => f i ∈ t).map f = t := by
        ext k
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact hi
        · intro hk
          obtain ⟨i, rfl⟩ := hrange k
            ((K.isRelLowerSet_faces ht).2 (Finset.singleton_subset_iff.2 hk)
              (Finset.singleton_nonempty k))
          exact ⟨i, hk, rfl⟩
      exact ⟨_, show _ ∈ K.faces from hmap.symm ▸ ht, hmap.symm ▸ hz⟩
  exact ⟨ofHomeomorph K' ((hg.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)).trans
    e)⟩

end Renumber

variable {ι : Type*} [Fintype ι] {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The combinations of points `p i` with barycentric coordinates in the closed face spanned by
`s` fill the convex hull of the points `p i` with `i` in `s`. -/
theorem linearCombination_image_closedFace (p : ι → E) (s : Finset ι) :
    Fintype.linearCombination ℝ p '' closedFace s = convexHull ℝ (p '' (s : Set ι)) := by
  classical
  apply Subset.antisymm
  · rintro _ ⟨x, ⟨⟨h0, h1⟩, hx⟩, rfl⟩
    rw [Fintype.linearCombination_apply]
    have hsum : ∑ i, x i • p i = ∑ i ∈ s, x i • p i := by
      refine (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => ?_).symm
      rw [hx i hi, zero_smul]
    have hone : ∑ i ∈ s, x i = 1 := by
      rw [← h1]
      exact Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hx i hi
    rw [hsum]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => h0 i) hone
      fun i hi => subset_convexHull ℝ _ (mem_image_of_mem p hi)
  · refine convexHull_min ?_ ((convex_closedFace s).linear_image _)
    rintro _ ⟨i, hi, rfl⟩
    refine ⟨Pi.single i 1, single_mem_closedFace hi, ?_⟩
    rw [Fintype.linearCombination_apply]
    simp [Pi.single_apply]

variable [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] [T2Space E]

/-- Let `p i` be points of a Hausdorff topological vector space, indexed by a finite type, and let
`K` be a family of nonempty sets of indices that is closed under nonempty subsets, such that the
map taking barycentric coordinates to the combination of the points is injective on the union of
the closed faces of the members of `K`.  Then the union of the convex hulls of the members of `K`
is triangulated. -/
theorem nonempty_of_injOn_linearCombination (K : PreAbstractSimplicialComplex ι) (p : ι → E)
    (hp : InjOn (Fintype.linearCombination ℝ p) (⋃ s ∈ K.faces, closedFace s)) :
    Nonempty (TriangulationB ↥(⋃ s ∈ K.faces, convexHull ℝ (p '' (s : Set ι)))) := by
  have hcont : Continuous (Fintype.linearCombination ℝ p) := by
    have : (Fintype.linearCombination ℝ p : (ι → ℝ) → E) = fun x => ∑ i, x i • p i := by
      ext x
      exact Fintype.linearCombination_apply ℝ p x
    rw [this]
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  have : CompactSpace ↥(⋃ s ∈ K.faces, closedFace s) :=
    isCompact_iff_compactSpace.1
      ((Set.toFinite K.faces).isCompact_biUnion fun s _ => isCompact_closedFace s)
  let g : ↥(⋃ s ∈ K.faces, closedFace s) → E := fun x => Fintype.linearCombination ℝ p x
  have hg : Topology.IsClosedEmbedding g :=
    (hcont.comp continuous_subtype_val).isClosedEmbedding fun x y h => Subtype.ext (hp x.2 y.2 h)
  have hrange : range g = ⋃ s ∈ K.faces, convexHull ℝ (p '' (s : Set ι)) := by
    have : range g = Fintype.linearCombination ℝ p '' ⋃ s ∈ K.faces, closedFace s := by
      ext y
      simp [g]
    rw [this, image_iUnion₂]
    simp only [linearCombination_image_closedFace]
  exact nonempty_of_homeomorph_iUnion_closedFace K
    (hg.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange))

end TriangulationB
