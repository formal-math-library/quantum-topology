/-
The free boundary of a gluing of open-closed cobordisms.
-/
import Canon.Lemmas.OpenClosedTFT.Marked.Basic
import Canon.Bordism.OpenClosed.Glue
import Canon.Lemmas.Manifold.HalfSpaceCurve

/-!
# The free boundary of a gluing

The free boundary of the marked surface of a cobordism is the free boundary of the cobordism, and
a point of either surface lies in the free boundary of a gluing exactly when it lies in the free
boundary of its surface.

## Main results

* `OpenClosedTFT.MarkedSurface.free_ofBordism`.
* `OpenClosedBordism.IsGluing.mem_freeBoundary_left_iff`,
  `OpenClosedBordism.IsGluing.mem_freeBoundary_right_iff`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace OpenClosedTFT

/-- The interior of a one-manifold cut into pieces: the circles and the open intervals. -/
theorem CurvePieces.mem_interior_iff {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 1) X] [IsManifold (𝓡∂ 1) ∞ X]
    {o : Manifold.Orientation (𝓡∂ 1) X} {γ α : Type} (P : CurvePieces o γ α) (x : X) :
    x ∈ (𝓡∂ 1).interior X ↔
      (∃ c, x ∈ range (P.circle c)) ∨
        ∃ a, ∃ s : Icc (0 : ℝ) 1, (s : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ P.interval a s = x := by
  constructor
  · intro hx
    rcases P.cover x with hc | ⟨a, s, rfl⟩
    · exact Or.inl hc
    · refine Or.inr ⟨a, s, ?_, rfl⟩
      have hs : s ∉ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) := fun hb =>
        ((𝓡∂ 1).isInteriorPoint_iff_not_isBoundaryPoint _).1 hx
          (((P.isLocalDiffeomorph_interval a s).isBoundaryPoint_iff (by simp)).1 hb)
      rw [boundary_Icc, mem_insert_iff, mem_singleton_iff] at hs
      push Not at hs
      exact ⟨lt_of_le_of_ne s.2.1 fun h => hs.1 (Subtype.ext h.symm),
        lt_of_le_of_ne s.2.2 fun h => hs.2 (Subtype.ext h)⟩
  · rintro (⟨c, z, rfl⟩ | ⟨a, s, hs, rfl⟩)
    · exact ((P.isLocalDiffeomorph_circle c z).isInteriorPoint_iff (by simp)).1
        BoundarylessManifold.isInteriorPoint
    · refine ((P.isLocalDiffeomorph_interval a s).isInteriorPoint_iff (by simp)).1 ?_
      rw [(𝓡∂ 1).isInteriorPoint_iff_not_isBoundaryPoint]
      intro hb
      have hb' : s ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) := hb
      rw [boundary_Icc, mem_insert_iff, mem_singleton_iff] at hb'
      rcases hb' with h | h
      · exact hs.1.ne' (congrArg Subtype.val h)
      · exact hs.2.ne (congrArg Subtype.val h)

/-- The free boundary of the marked surface of a cobordism is its free boundary. -/
theorem MarkedSurface.free_ofBordism {X Y : CompactOrientedCurve} {γ α γ' α' : Type}
    (W : OpenClosedBordism X Y) (P : CurvePieces X.orientation γ α)
    (Q : CurvePieces (-Y.orientation) γ' α') :
    (MarkedSurface.ofBordism W P Q).free = W.freeBoundary := by
  refine congrArg (Manifold.quarterPlane.boundary W.carrier \ ·) (Set.ext fun w => ?_)
  simp only [mem_union, mem_iUnion]
  constructor
  · rintro (⟨c | c, z, rfl⟩ | ⟨a | a, s, hs, rfl⟩)
    · exact Or.inl ⟨P.circle c z, (P.mem_interior_iff _).2 (Or.inl ⟨c, z, rfl⟩),
        (circleEnd_ofBordism_inl W P Q c z).symm⟩
    · exact Or.inr ⟨Q.circle c z, (Q.mem_interior_iff _).2 (Or.inl ⟨c, z, rfl⟩),
        (circleEnd_ofBordism_inr W P Q c z).symm⟩
    · exact Or.inl ⟨P.interval a s, (P.mem_interior_iff _).2 (Or.inr ⟨a, s, hs, rfl⟩),
        (intervalEnd_ofBordism_inl W P Q a s).symm⟩
    · exact Or.inr ⟨Q.interval a s, (Q.mem_interior_iff _).2 (Or.inr ⟨a, s, hs, rfl⟩),
        (intervalEnd_ofBordism_inr W P Q a s).symm⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · rcases (P.mem_interior_iff x).1 hx with ⟨c, z, rfl⟩ | ⟨a, s, hs, rfl⟩
      · exact Or.inl ⟨Sum.inl c, z, circleEnd_ofBordism_inl W P Q c z⟩
      · exact Or.inr ⟨Sum.inl a, s, hs, intervalEnd_ofBordism_inl W P Q a s⟩
    · rcases (Q.mem_interior_iff x).1 hx with ⟨c, z, rfl⟩ | ⟨a, s, hs, rfl⟩
      · exact Or.inl ⟨Sum.inr c, z, circleEnd_ofBordism_inr W P Q c z⟩
      · exact Or.inr ⟨Sum.inr a, s, hs, intervalEnd_ofBordism_inr W P Q a s⟩

end OpenClosedTFT

namespace OpenClosedBordism

variable {X Y Z : CompactOrientedCurve}

/-- An end of a cobordism lies in its boundary. -/
theorem mem_boundary_of_collar {W : Type} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)) W]
    {c : EuclideanHalfSpace 1 × Y.carrier → W}
    (hc : IsLocalDiffeomorph Manifold.quarterPlane Manifold.quarterPlane ∞ c) (y : Y.carrier) :
    c (Manifold.halfLineMk 0, y) ∈ Manifold.quarterPlane.boundary W := by
  refine ((hc (Manifold.halfLineMk 0, y)).isBoundaryPoint_iff (by simp)).1 ?_
  show (Manifold.halfLineMk 0, y) ∈
    ((𝓡∂ 1).prod (𝓡∂ 1)).boundary (EuclideanHalfSpace 1 × Y.carrier)
  rw [ModelWithCorners.boundary_prod]
  refine Or.inr ⟨?_, mem_univ y⟩
  rw [Manifold.mem_boundary_euclideanHalfSpace_iff]
  simp [Manifold.halfLineMk]

namespace IsGluing

variable {W₁ : OpenClosedBordism X Y} {W₂ : OpenClosedBordism Y Z} {V : OpenClosedBordism X Z}
  {j₁ : W₁.carrier → V.carrier} {j₂ : W₂.carrier → V.carrier} (h : IsGluing W₁ W₂ V j₁ j₂)

include h

/-- The two images of a point of the common end agree. -/
theorem apply_outEnd (y : Y.carrier) : j₁ (W₁.outEnd y) = j₂ (W₂.inEnd y) := by
  obtain ⟨⟨c₁, c₂, hc₁, hc₂, hs⟩, -, -⟩ := h
  exact (hs.2.2.1.2 _ _).2 ⟨y, (hc₁.2.2 y).symm, (hc₂.2.2 y).symm⟩

/-- The inclusions of the two surfaces are injective. -/
theorem injective_pair : Injective j₁ ∧ Injective j₂ := by
  obtain ⟨⟨c₁, c₂, hc₁, hc₂, hs⟩, -, -⟩ := h
  exact hs.2.1

/-- The inclusions of the two surfaces are continuous. -/
theorem continuous_pair : Continuous j₁ ∧ Continuous j₂ := by
  obtain ⟨⟨c₁, c₂, hc₁, hc₂, hs⟩, -, -⟩ := h
  exact hs.1

/-- The two surfaces cover their gluing. -/
theorem range_union : range j₁ ∪ range j₂ = univ := by
  obtain ⟨⟨c₁, c₂, hc₁, hc₂, hs⟩, -, -⟩ := h
  exact hs.2.2.1.1

/-- The inclusions of the two surfaces meet only at the common end. -/
theorem apply_eq_apply_iff (a : W₁.carrier) (b : W₂.carrier) :
    j₁ a = j₂ b ↔ ∃ y, a = W₁.outEnd y ∧ b = W₂.inEnd y := by
  obtain ⟨⟨c₁, c₂, hc₁, hc₂, hs⟩, -, -⟩ := h
  simp only [hs.2.2.1.2, hc₁.2.2, hc₂.2.2]

/-- Off the common end the inclusion of the first surface is a local diffeomorphism which
preserves orientation. -/
theorem left_off_seam {a : W₁.carrier} (ha : a ∉ range W₁.outEnd) :
    IsLocalDiffeomorphAt Manifold.quarterPlane Manifold.quarterPlane ∞ j₁ a ∧
      W₁.orientation.PreservesAt V.orientation j₁ a := by
  obtain ⟨⟨c₁, c₂, hc₁, hc₂, hs⟩, -, -⟩ := h
  refine hs.2.2.2.1 a ?_
  rw [image_zero_eq_range]
  simpa only [hc₁.2.2] using ha

/-- Off the common end the inclusion of the second surface is a local diffeomorphism which
preserves orientation. -/
theorem right_off_seam {b : W₂.carrier} (hb : b ∉ range W₂.inEnd) :
    IsLocalDiffeomorphAt Manifold.quarterPlane Manifold.quarterPlane ∞ j₂ b ∧
      W₂.orientation.PreservesAt V.orientation j₂ b := by
  obtain ⟨⟨c₁, c₂, hc₁, hc₂, hs⟩, -, -⟩ := h
  refine hs.2.2.2.2.1 b ?_
  rw [image_zero_eq_range]
  simpa only [hc₂.2.2] using hb

/-- A point of the seam is in the boundary of the gluing exactly when it is an end point. -/
theorem mem_boundary_seam_iff (y : Y.carrier) :
    j₁ (W₁.outEnd y) ∈ Manifold.quarterPlane.boundary V.carrier ↔
      y ∈ (𝓡∂ 1).boundary Y.carrier := by
  obtain ⟨⟨c₁, c₂, hc₁, hc₂, hs⟩, -, -⟩ := h
  have e : BordismB.seamBicollar c₁ c₂ j₁ j₂ (0, y) = j₁ (W₁.outEnd y) := by
    simp [BordismB.seamBicollar, hc₁.2.2]
  have hb := (hs.2.2.2.2.2.1 y).isBoundaryPoint_iff (by simp)
  rw [e] at hb
  refine hb.symm.trans ?_
  show ((0 : ℝ), y) ∈ (𝓘(ℝ, ℝ).prod (𝓡∂ 1)).boundary (ℝ × Y.carrier) ↔ _
  rw [ModelWithCorners.boundary_of_boundaryless_left]
  exact ⟨fun hy => hy.2, fun hy => ⟨mem_univ _, hy⟩⟩

/-- A point of the seam is free in the gluing exactly when it is an end point. -/
theorem mem_freeBoundary_seam_iff (y : Y.carrier) :
    j₁ (W₁.outEnd y) ∈ V.freeBoundary ↔ y ∈ (𝓡∂ 1).boundary Y.carrier := by
  refine ⟨fun hv => (h.mem_boundary_seam_iff y).1 hv.1,
    fun hy => ⟨(h.mem_boundary_seam_iff y).2 hy, ?_⟩⟩
  rintro (⟨x, -, hx⟩ | ⟨z, -, hz⟩)
  · rw [← h.2.1] at hx
    exact Set.disjoint_left.1 W₁.disjoint_range
      ⟨_, (W₁.inCollar_zero x).trans (h.injective_pair.1 hx)⟩ ⟨_, W₁.outCollar_zero y⟩
  · rw [← h.2.2, h.apply_outEnd] at hz
    exact Set.disjoint_left.1 W₂.disjoint_range
      ⟨_, (W₂.inCollar_zero y).trans (h.injective_pair.2 hz).symm⟩ ⟨_, W₂.outCollar_zero z⟩

/-- A point of the first surface is free in the gluing exactly when it is free. -/
theorem mem_freeBoundary_left_iff (a : W₁.carrier) :
    j₁ a ∈ V.freeBoundary ↔ a ∈ W₁.freeBoundary := by
  by_cases ha : a ∈ range W₁.outEnd
  · obtain ⟨y, rfl⟩ := ha
    refine (h.mem_freeBoundary_seam_iff y).trans ?_
    constructor
    · refine fun hy => ⟨W₁.outCollar_zero y ▸ mem_boundary_of_collar W₁.isLocalDiffeomorph_outCollar y, ?_⟩
      rintro (⟨x, -, hx⟩ | ⟨y', hy', hye⟩)
      · exact Set.disjoint_left.1 W₁.disjoint_range ⟨_, (W₁.inCollar_zero x).trans hx⟩
          ⟨_, W₁.outCollar_zero y⟩
      · rw [W₁.isClosedEmbedding_outEnd.injective hye] at hy'
        exact ((𝓡∂ 1).isInteriorPoint_iff_not_isBoundaryPoint _).1 hy' hy
    · intro hw
      by_contra hy
      exact hw.2 (Or.inr ⟨y, ((𝓡∂ 1).isInteriorPoint_iff_not_isBoundaryPoint _).2 hy, rfl⟩)
  · have hb := ((h.left_off_seam ha).1.isBoundaryPoint_iff (by simp)).symm
    have hseam : ∀ b, j₁ a ≠ j₂ b := fun b hab => by
      obtain ⟨y, rfl, -⟩ := (h.apply_eq_apply_iff _ _).1 hab
      exact ha ⟨y, rfl⟩
    refine and_congr hb (not_congr ⟨?_, ?_⟩)
    · rintro (⟨x, hx, hxe⟩ | ⟨z, -, hze⟩)
      · exact Or.inl ⟨x, hx, h.injective_pair.1 ((h.2.1 x).trans hxe)⟩
      · exact absurd ((h.2.2 z).trans hze).symm (hseam _)
    · rintro (⟨x, hx, rfl⟩ | ⟨y, -, rfl⟩)
      · exact Or.inl ⟨x, hx, (h.2.1 x).symm⟩
      · exact absurd ⟨y, rfl⟩ ha

/-- A point of the second surface is free in the gluing exactly when it is free. -/
theorem mem_freeBoundary_right_iff (b : W₂.carrier) :
    j₂ b ∈ V.freeBoundary ↔ b ∈ W₂.freeBoundary := by
  by_cases hb : b ∈ range W₂.inEnd
  · obtain ⟨y, rfl⟩ := hb
    refine ((Iff.of_eq (congrArg (· ∈ V.freeBoundary) (h.apply_outEnd y))).symm.trans
      (h.mem_freeBoundary_seam_iff y)).trans ?_
    constructor
    · refine fun hy => ⟨W₂.inCollar_zero y ▸ mem_boundary_of_collar W₂.isLocalDiffeomorph_inCollar y, ?_⟩
      rintro (⟨y', hy', hye⟩ | ⟨z, -, hz⟩)
      · rw [W₂.isClosedEmbedding_inEnd.injective hye] at hy'
        exact ((𝓡∂ 1).isInteriorPoint_iff_not_isBoundaryPoint _).1 hy' hy
      · exact Set.disjoint_left.1 W₂.disjoint_range ⟨_, W₂.inCollar_zero y⟩
          ⟨_, (W₂.outCollar_zero z).trans hz⟩
    · intro hw
      by_contra hy
      exact hw.2 (Or.inl ⟨y, ((𝓡∂ 1).isInteriorPoint_iff_not_isBoundaryPoint _).2 hy, rfl⟩)
  · have hbd := ((h.right_off_seam hb).1.isBoundaryPoint_iff (by simp)).symm
    have hseam : ∀ a, j₁ a ≠ j₂ b := fun a hab => by
      obtain ⟨y, -, rfl⟩ := (h.apply_eq_apply_iff _ _).1 hab
      exact hb ⟨y, rfl⟩
    refine and_congr hbd (not_congr ⟨?_, ?_⟩)
    · rintro (⟨x, -, hxe⟩ | ⟨z, hz, hze⟩)
      · exact absurd ((h.2.1 x).trans hxe) (hseam _)
      · exact Or.inr ⟨z, hz, h.injective_pair.2 ((h.2.2 z).trans hze)⟩
    · rintro (⟨y, -, rfl⟩ | ⟨z, hz, rfl⟩)
      · exact absurd ⟨y, rfl⟩ hb
      · exact Or.inr ⟨z, hz, (h.2.2 z).symm⟩

end IsGluing

end OpenClosedBordism
