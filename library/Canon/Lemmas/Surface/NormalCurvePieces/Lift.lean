/-
A piece of a curve between two edge crossings lifts to a face.
-/
import Canon.Lemmas.Skein.Cut.ProperLift
import Canon.Lemmas.Surface.IdealRealization.Chart
import Canon.Lemmas.Surface.IdealRealization.FaceEmbedding

/-!
# Lifting a piece of a curve to a face of an ideal triangulation

The complement of the edges of an ideal triangulation is the disjoint union of the open faces,
the images of the open triangle under the characteristic maps.  So a piece of a curve which
meets no edge between its two ends runs in one open face in between, and it lifts to a
continuous path of the triangle, ends included, because the characteristic map of a face is a
closed map with finite fibres.

## Main statements

* `Surface.IdealTriangulation.isOpen_image_faceMap_setOf_forall_pos`: the open faces are open.
* `Surface.IdealTriangulation.exists_mem_edgeSet_or_exists_mem_image`: every point lies on an
  edge or in an open face.
* `Surface.IdealTriangulation.exists_continuousOn_lift_of_notMem_edgeSet`: the lift.
-/

open Set

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} (T : IdealTriangulation S F E)

/-- The open faces of an ideal triangulation, the images of the open triangle, are open in the
surface. -/
theorem isOpen_image_faceMap_setOf_forall_pos (f : F) :
    IsOpen (T.faceMap f '' {x : idealTriangle | ∀ i, 0 < (x : Fin 3 → ℝ) i}) := by
  have h : T.faceMap f '' {x : idealTriangle | ∀ i, 0 < (x : Fin 3 → ℝ) i} =
      T.toHomeomorph '' IdealRealization.faceNhd T.side f := by
    ext s
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ⟨x, rfl, hx⟩, rfl⟩
    · rintro ⟨_, ⟨x, rfl, hx⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  rw [h]
  exact T.toHomeomorph.isOpenMap _ (IdealRealization.isOpen_faceNhd T.sideLeTwo f)

/-- Every point of a triangulated surface lies on an edge or in an open face. -/
theorem exists_mem_edgeSet_or_exists_mem_image (s : S) :
    (∃ e, s ∈ T.edgeSet e) ∨
      ∃ f, s ∈ T.faceMap f '' {x : idealTriangle | ∀ i, 0 < (x : Fin 3 → ℝ) i} := by
  obtain ⟨f, x, rfl⟩ := T.exists_faceMap_eq s
  by_cases h : ∀ i, 0 < (x : Fin 3 → ℝ) i
  · exact Or.inr ⟨f, x, h, rfl⟩
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have h0 : (x : Fin 3 → ℝ) (i + 1 + 2) = 0 := by
      have h3 : i + 1 + 2 = i := by
        fin_cases i <;> rfl
      rw [h3]
      exact le_antisymm hi (idealTriangle_nonneg x.2 i)
    exact Or.inl ⟨T.side f (i + 1), T.faceMap_mem_edgeSet h0⟩

/-- **Lifting a piece of a curve to a face.**  A piece of a curve of a triangulated surface
which meets no edge between its two ends lies in one face, and it is the image under the
characteristic map of this face of a continuous path of the triangle, ends included, which runs
in the open triangle between the ends. -/
theorem exists_continuousOn_lift_of_notMem_edgeSet {γ : ℝ → S} {u v : ℝ} (huv : u < v)
    (hγ : ContinuousOn γ (Icc u v)) (hm : ∀ s ∈ Ioo u v, ∀ e, γ s ∉ T.edgeSet e) :
    ∃ (f : F) (y : ℝ → Fin 3 → ℝ), ContinuousOn y (Icc u v) ∧
      (∀ s ∈ Icc u v, ∃ h : y s ∈ idealTriangle, T.faceMap f ⟨y s, h⟩ = γ s) ∧
      ∀ s ∈ Ioo u v, ∀ i, 0 < y s i := by
  classical
  set O : F → Set S :=
    fun f => T.faceMap f '' {x : idealTriangle | ∀ i, 0 < (x : Fin 3 → ℝ) i} with hO
  have hOopen : ∀ f, IsOpen (O f) := T.isOpen_image_faceMap_setOf_forall_pos
  -- between its ends the piece runs in the open faces
  have hcover : ∀ s ∈ Ioo u v, ∃ f, γ s ∈ O f := fun s hs => by
    rcases T.exists_mem_edgeSet_or_exists_mem_image (γ s) with ⟨e, he⟩ | h
    · exact absurd he (hm s hs e)
    · exact h
  -- in one of them, because it is connected
  have hmid : (u + v) / 2 ∈ Ioo u v := ⟨by linarith, by linarith⟩
  obtain ⟨f, hf⟩ := hcover _ hmid
  have hpre : IsPreconnected (γ '' Ioo u v) :=
    isPreconnected_Ioo.image γ (hγ.mono Ioo_subset_Icc_self)
  have hsub : γ '' Ioo u v ⊆ O f := by
    refine hpre.subset_left_of_subset_union (hOopen f)
      (isOpen_iUnion fun g => isOpen_iUnion fun _ : g ≠ f => hOopen g) ?_ ?_
      ⟨γ ((u + v) / 2), mem_image_of_mem γ hmid, hf⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ hs
      obtain ⟨g, hg⟩ := mem_iUnion.1 hs
      obtain ⟨hgf, x', -, hxx'⟩ := mem_iUnion.1 hg
      exact hgf (T.eq_of_faceMap_eq_of_pos hx hxx'.symm).1.symm
    · rintro _ ⟨s, hs, rfl⟩
      obtain ⟨g, hg⟩ := hcover s hs
      by_cases hgf : g = f
      · exact Or.inl (hgf ▸ hg)
      · exact Or.inr (mem_iUnion.2 ⟨g, mem_iUnion.2 ⟨hgf, hg⟩⟩)
  -- the ends lie in the face, which is closed
  have hclosed : IsClosed (T.faceSet f) := by
    have h := T.isClosedMap_faceMap f _ isClosed_univ
    rwa [image_univ] at h
  have hface : ∀ s ∈ Icc u v, γ s ∈ T.faceSet f := fun s hs => by
    have h1 : s ∈ closure (Ioo u v) := by
      rw [closure_Ioo huv.ne]
      exact hs
    have h2 : γ s ∈ closure (γ '' Ioo u v) :=
      ((hγ s hs).mono Ioo_subset_Icc_self).mem_closure_image h1
    exact closure_minimal (hsub.trans (image_subset_range _ _)) hclosed h2
  -- a point of the open face has one point above it
  have hinj : ∀ s ∈ Ioo u v, ∀ x : idealTriangle, T.faceMap f x = γ s →
      ∀ i, 0 < (x : Fin 3 → ℝ) i := fun s hs x hx => by
    obtain ⟨x₀, hx₀, hx₀s⟩ := hsub (mem_image_of_mem γ hs)
    rw [← (T.eq_of_faceMap_eq_of_pos hx₀ (hx₀s.trans hx.symm)).2]
    exact hx₀
  -- the characteristic map onto the face is closed, with finite fibres
  set j : idealTriangle → T.faceSet f := rangeFactorization (T.faceMap f) with hj
  have hjval : ∀ x, (j x : S) = T.faceMap f x := fun x => rfl
  have hjcl : IsClosedMap j := fun C hC => by
    have h : j '' C = Subtype.val ⁻¹' (T.faceMap f '' C) := by
      ext s
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, hxs⟩
        exact ⟨x, hx, Subtype.ext hxs⟩
    rw [h]
    exact (T.isClosedMap_faceMap f C hC).preimage continuous_subtype_val
  have hjfin : ∀ s, (j ⁻¹' {s}).Finite := fun s =>
    (T.finite_preimage_faceMap f s.1).subset fun x hx => congrArg Subtype.val hx
  set β : ℝ → T.faceSet f := fun s =>
    if h : γ s ∈ T.faceSet f then ⟨γ s, h⟩ else ⟨γ u, hface u (left_mem_Icc.2 huv.le)⟩ with hβ
  have hβval : ∀ s ∈ Icc u v, (β s : S) = γ s := fun s hs => by
    rw [hβ]
    simp only [dif_pos (hface s hs)]
  have hβc : ContinuousOn β (Icc u v) :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.2 (hγ.congr hβval)
  obtain ⟨g, hg, hgl⟩ := Skein.exists_continuousOn_lift_of_convex hjcl
    rangeFactorization_surjective hjfin (convex_Ioo u v) Ioo_subset_Icc_self
    (by rw [closure_Ioo huv.ne]) hβc fun p hp x x' hx hx' => by
      have h1 : T.faceMap f x = γ p :=
        (congrArg Subtype.val hx).trans (hβval p (Ioo_subset_Icc_self hp))
      have h2 : T.faceMap f x' = γ p :=
        (congrArg Subtype.val hx').trans (hβval p (Ioo_subset_Icc_self hp))
      exact (T.eq_of_faceMap_eq_of_pos (hinj p hp x h1) (h1.trans h2.symm)).2
  have hlift : ∀ s ∈ Icc u v, T.faceMap f (g s) = γ s := fun s hs =>
    (congrArg Subtype.val (hgl s hs)).trans (hβval s hs)
  exact ⟨f, fun s => (g s : Fin 3 → ℝ), continuous_subtype_val.comp_continuousOn hg,
    fun s hs => ⟨(g s).2, hlift s hs⟩,
    fun s hs => hinj s hs (g s) (hlift s (Ioo_subset_Icc_self hs))⟩

end IdealTriangulation

end Surface
