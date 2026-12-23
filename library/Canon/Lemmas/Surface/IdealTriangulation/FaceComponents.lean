/-
The faces of an ideal triangulation are the pieces into which its edges cut the surface.
-/
import Canon.Lemmas.Skein.StripGluing

/-!
# The edges cut the surface into the faces

An ideal triangulation is given by triangles whose sides are glued.  Its edges decompose the surface
into open pieces, and the closures of these pieces are the faces.

## Main results

* `Surface.IdealTriangulation.range_faceSet`: the faces are the closures of the pieces.
* `Surface.IdealTriangulation.isClosed_faceSet`, `Surface.IdealTriangulation.injective_faceSet`: the
  faces are closed, and different faces are different subsets.
-/

open Set

namespace Surface

/-- The points of the ideal triangle off its sides form a preconnected set. -/
private theorem isPreconnected_pos :
    IsPreconnected {x : idealTriangle | ∀ i, 0 < (x : Fin 3 → ℝ) i} := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  have h : (Subtype.val '' {x : idealTriangle | ∀ i, 0 < (x : Fin 3 → ℝ) i}) =
      stdSimplex ℝ (Fin 3) ∩ {x : Fin 3 → ℝ | ∀ i, 0 < x i} := by
    ext x
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2.1, hx⟩
    · rintro ⟨hx, hpos⟩
      refine ⟨⟨x, hx, fun i hi => ?_⟩, hpos, rfl⟩
      have hs := hx.2
      rw [Fin.sum_univ_three] at hs
      have h0 := hpos 0
      have h1 := hpos 1
      have h2 := hpos 2
      fin_cases i <;> simp at hi <;> linarith
  rw [h]
  refine ((convex_stdSimplex ℝ (Fin 3)).inter ?_).isPreconnected
  rw [ofPred_forall]
  exact convex_iInter fun i => convex_halfSpace_gt (LinearMap.proj i).isLinear 0

/-- The points of the ideal triangle off its sides are dense. -/
private theorem mem_closure_pos (x : idealTriangle) :
    x ∈ closure {x : idealTriangle | ∀ i, 0 < (x : Fin 3 → ℝ) i} := by
  rw [closure_subtype]
  have hc : (fun _ : Fin 3 => (1 / 3 : ℝ)) ∈ stdSimplex ℝ (Fin 3) :=
    ⟨fun _ => by norm_num, by simp⟩
  refine closure_mono ?_ (segment_subset_closure_openSegment (left_mem_segment ℝ (x : Fin 3 → ℝ)
    fun _ : Fin 3 => (1 / 3 : ℝ)))
  rintro y ⟨a, b, ha, hb, hab, rfl⟩
  have hpos : ∀ i, 0 < (a • (x : Fin 3 → ℝ) + b • fun _ : Fin 3 => (1 / 3 : ℝ)) i := fun i => by
    have := mul_nonneg ha.le (x.2.1.1 i)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hmem := convex_stdSimplex ℝ (Fin 3) x.2.1 hc ha.le hb.le hab
  refine ⟨⟨_, hmem, fun i hi => ?_⟩, hpos, rfl⟩
  have hs := hmem.2
  rw [Fin.sum_univ_three] at hs
  have h0 := hpos 0
  have h1 := hpos 1
  have h2 := hpos 2
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi <;> linarith

namespace IdealTriangulation

variable {S F E : Type*} [TopologicalSpace S] (T : IdealTriangulation S F E)

/-- A point of a face lies on an edge exactly when one of its coordinates is zero. -/
private theorem faceMap_mem_iUnion_edgeSet_iff {f : F} {x : idealTriangle} :
    T.faceMap f x ∈ ⋃ e, T.edgeSet e ↔ ¬ ∀ i, 0 < (x : Fin 3 → ℝ) i := by
  refine ⟨fun h hx => ?_, fun h => ?_⟩
  · obtain ⟨e, he⟩ := mem_iUnion.1 h
    exact T.faceMap_notMem_edgeSet_of_pos hx e he
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have h0 : (x : Fin 3 → ℝ) (i + 1 + 2) = 0 := by
      rw [show i + 1 + 2 = i by fin_cases i <;> rfl]
      exact le_antisymm hi (x.2.1.1 i)
    exact mem_iUnion.2 ⟨_, T.faceMap_mem_edgeSet h0⟩

/-- The inner points of a face form an open set. -/
private theorem isOpen_image_pos (A : Set F) :
    IsOpen (⋃ f ∈ A, T.faceMap f '' {x | ∀ i, 0 < (x : Fin 3 → ℝ) i}) := by
  rw [T.isOpen_iff_faceMap]
  intro g
  have h : {x : idealTriangle | T.faceMap g x ∈
      ⋃ f ∈ A, T.faceMap f '' {x | ∀ i, 0 < (x : Fin 3 → ℝ) i}} =
      {x : idealTriangle | g ∈ A ∧ ∀ i, 0 < (x : Fin 3 → ℝ) i} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨f, hf, y, hy, h⟩
      obtain ⟨rfl, rfl⟩ := T.eq_of_faceMap_eq_of_pos hy h
      exact ⟨hf, hy⟩
    · exact fun h => ⟨g, h.1, x, h.2, rfl⟩
  rw [h]
  by_cases hg : g ∈ A
  · simp only [hg, true_and]
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)
  · simp [hg]

/-- A face is a closed subset of the surface. -/
theorem isClosed_faceSet (f : F) : IsClosed (T.faceSet f) := by
  rw [T.isClosed_iff]
  intro g
  by_cases hg : g = f
  · subst hg
    convert isClosed_univ
    exact eq_univ_of_forall fun x => ⟨x, rfl⟩
  · have h : {x : idealTriangle | T.faceMap g x ∈ T.faceSet f} =
        ⋃ k : {k : Fin 3 // ∃ l, T.side f l = T.side g k},
          {x : idealTriangle | (x : Fin 3 → ℝ) (k.1 + 2) = 0} := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · rintro ⟨y, hy⟩
        rcases T.faceMap_eq_faceMap_iff.1 hy with ⟨h, -⟩ | ⟨l, k, -, hlk, -, hk, -⟩
        · exact absurd h.symm hg
        · exact ⟨⟨k, l, hlk⟩, hk⟩
      · rintro ⟨⟨k, l, hlk⟩, hk⟩
        have hx := idealTriangle_pos_of_side x.2 hk
        refine ⟨⟨sideAt l ((x : Fin 3 → ℝ) k), sideAt_mem l hx.1 (idealTriangle_lt_one x.2 _)⟩,
          T.faceMap_eq_faceMap_iff.2 (Or.inr ⟨l, k, ?_, hlk, sideAt_add_two _ _, hk, ?_, ?_⟩)⟩
        · exact fun h => hg (congrArg Prod.fst h).symm
        · exact (sideAt_add_one _ _).symm
        · have hs := idealTriangle_sum x.2 k
          refine Eq.trans ?_ (sideAt_self _ _).symm
          linarith
    rw [h]
    exact isClosed_iUnion_of_finite fun k =>
      isClosed_eq ((continuous_apply _).comp continuous_subtype_val) continuous_const

/-- A face is the closure of the set of its inner points. -/
private theorem closure_image_pos (f : F) :
    closure (T.faceMap f '' {x | ∀ i, 0 < (x : Fin 3 → ℝ) i}) = T.faceSet f := by
  refine (closure_minimal (image_subset_range _ _) (T.isClosed_faceSet f)).antisymm ?_
  rintro s ⟨x, rfl⟩
  exact image_closure_subset_closure_image (T.continuous_faceMap f)
    (mem_image_of_mem _ (mem_closure_pos x))

/-- The piece of an inner point of a face, when the surface is cut along the edges. -/
private theorem connectedComponentIn_eq {f : F} {x : idealTriangle}
    (hx : ∀ i, 0 < (x : Fin 3 → ℝ) i) :
    connectedComponentIn (⋃ e, T.edgeSet e)ᶜ (T.faceMap f x) =
      T.faceMap f '' {x | ∀ i, 0 < (x : Fin 3 → ℝ) i} := by
  have hmem : T.faceMap f x ∈ (⋃ e, T.edgeSet e)ᶜ := fun h =>
    T.faceMap_mem_iUnion_edgeSet_iff.1 h hx
  refine Subset.antisymm ?_ ((isPreconnected_pos.image _
    (T.continuous_faceMap f).continuousOn).subset_connectedComponentIn ⟨x, hx, rfl⟩ ?_)
  · have hf := T.isOpen_image_pos {f}
    have hc := T.isOpen_image_pos {f}ᶜ
    rw [biUnion_singleton] at hf
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hf hc ?_ ?_
      ⟨_, mem_connectedComponentIn hmem, x, hx, rfl⟩
    · refine disjoint_left.2 ?_
      rintro s ⟨y, hy, rfl⟩ h
      obtain ⟨g, hg, z, hz, h⟩ := mem_iUnion₂.1 h
      exact hg (T.eq_of_faceMap_eq_of_pos hz h).1
    · intro s hs
      have hs := connectedComponentIn_subset _ _ hs
      obtain ⟨g, y, rfl⟩ := T.exists_faceMap_eq s
      have hy : ∀ i, 0 < (y : Fin 3 → ℝ) i :=
        not_not.1 fun h => hs (T.faceMap_mem_iUnion_edgeSet_iff.2 h)
      by_cases hg : g = f
      · subst hg
        exact Or.inl ⟨y, hy, rfl⟩
      · exact Or.inr (mem_iUnion₂.2 ⟨g, hg, y, hy, rfl⟩)
  · rintro s ⟨y, hy, rfl⟩ h
    exact T.faceMap_mem_iUnion_edgeSet_iff.1 h hy

/-- Different faces are different subsets of the surface. -/
theorem injective_faceSet : Function.Injective T.faceSet := by
  intro f g h
  have hc : (fun _ : Fin 3 => (1 / 3 : ℝ)) ∈ idealTriangle := by
    rw [mem_idealTriangle_iff]
    norm_num
  obtain ⟨y, hy⟩ : T.faceMap f ⟨_, hc⟩ ∈ T.faceSet g := h ▸ mem_range_self _
  exact (T.eq_of_faceMap_eq_of_pos (fun i => by norm_num) hy.symm).1

/-- **The edges cut the surface into the faces**: the faces are the closures of the components of
the complement of the edges. -/
theorem range_faceSet :
    range T.faceSet = {C | ∃ s ∉ ⋃ e, T.edgeSet e,
      C = closure (connectedComponentIn (⋃ e, T.edgeSet e)ᶜ s)} := by
  ext C
  constructor
  · rintro ⟨f, rfl⟩
    have hc : (fun _ : Fin 3 => (1 / 3 : ℝ)) ∈ idealTriangle := by
      rw [mem_idealTriangle_iff]
      norm_num
    have hpos : ∀ i, 0 < (fun _ : Fin 3 => (1 / 3 : ℝ)) i := fun i => by norm_num
    refine ⟨T.faceMap f ⟨_, hc⟩, fun h => T.faceMap_mem_iUnion_edgeSet_iff.1 h hpos, ?_⟩
    rw [T.connectedComponentIn_eq hpos, T.closure_image_pos]
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨f, x, rfl⟩ := T.exists_faceMap_eq s
    have hx : ∀ i, 0 < (x : Fin 3 → ℝ) i :=
      not_not.1 fun h => hs (T.faceMap_mem_iUnion_edgeSet_iff.2 h)
    exact ⟨f, by rw [T.connectedComponentIn_eq hx, T.closure_image_pos]⟩

end IdealTriangulation

end Surface
