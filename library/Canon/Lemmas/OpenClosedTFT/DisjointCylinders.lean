/-
The empty open-closed surface and the disjoint union of two cylinders.
-/
import Canon.Lemmas.OpenClosedTFT.AnnulusSurfaces
import Canon.Manifold.Orientation.Sum

/-!
# The empty surface and two disjoint cylinders

Two open-closed surfaces which are not connected.

* `OpenClosedAnnulus.emptySurface L`: the empty surface, whose boundary has no pieces.
* `OpenClosedAnnulus.twoCylinders L`: the disjoint union of two copies of the closed annulus
  `circle × [0, 1]`.  Its four boundary circles are closed string boundaries: the circles
  `circle × {0}` bear the mark `true`, the circles `circle × {1}` the mark `false`.
* `OpenClosedAnnulus.annulusHomeomorph`: the annulus is the product of the circle and the unit
  interval.
-/

open Set Surface.CutExamples
open scoped Manifold ContDiff

noncomputable section

namespace OpenClosedAnnulus

open OpenClosedBorderedSurface

universe u w

/-- The empty open-closed surface: no points and no pieces. -/
def emptySurface (L : Type w) : OpenClosedBorderedSurface.{u} L :=
  letI : ChartedSpace (EuclideanHalfSpace 2) PEmpty.{u + 1} := ChartedSpace.empty _ _
  { W := PEmpty.{u + 1}
    orientation := ⟨fun x => x.elim, fun x => x.elim⟩
    n := 0
    piece := Fin.elim0
    label := Fin.elim0
    isPieceOf := fun i => i.elim0
    boundary_subset := fun x => x.elim
    meet := fun i => i.elim0
    ends_subset := fun i => i.elim0 }

/-- The underlying surface of the empty open-closed surface has no points. -/
instance (L : Type w) : IsEmpty (emptySurface.{u} L).W :=
  inferInstanceAs (IsEmpty PEmpty.{u + 1})

/-- The annulus as the product of the circle and the unit interval. -/
def annulusHomeomorph : Annulus ≃ₜ Circle × unitInterval :=
  (Manifold.ModelChange.homeomorph _ (Circle × Set.Icc (0 : ℝ) 1) _).symm

/-- In a disjoint union, the component of a point of the first summand within a set is the image
of its component within the part of the set in the first summand. -/
theorem connectedComponentIn_inl_union {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {F : Set X} (G : Set Y) {x : X} (hx : x ∈ F) :
    connectedComponentIn (Sum.inl '' F ∪ Sum.inr '' G) (Sum.inl x) =
      Sum.inl '' connectedComponentIn F x := by
  have hxC : (Sum.inl x : X ⊕ Y) ∈
      connectedComponentIn (Sum.inl '' F ∪ Sum.inr '' G) (Sum.inl x) :=
    mem_connectedComponentIn (Or.inl ⟨x, hx, rfl⟩)
  have hpre : IsPreconnected (connectedComponentIn (Sum.inl '' F ∪ Sum.inr '' G)
      (Sum.inl x : X ⊕ Y)) := isPreconnected_connectedComponentIn
  have hsub : connectedComponentIn (Sum.inl '' F ∪ Sum.inr '' G) (Sum.inl x : X ⊕ Y) ⊆
      range Sum.inl :=
    hpre.subset_isClopen isClopen_range_inl ⟨Sum.inl x, hxC, mem_range_self x⟩
  apply Subset.antisymm
  · intro z hz
    obtain ⟨y, rfl⟩ := hsub hz
    refine ⟨y, ?_, rfl⟩
    have hT : IsPreconnected (Sum.inl ⁻¹' connectedComponentIn (Sum.inl '' F ∪ Sum.inr '' G)
        (Sum.inl x : X ⊕ Y)) := by
      rw [← (Topology.IsEmbedding.inl (X := X) (Y := Y)).isInducing.isPreconnected_image,
        image_preimage_eq_of_subset hsub]
      exact hpre
    have hTF : Sum.inl ⁻¹' connectedComponentIn (Sum.inl '' F ∪ Sum.inr '' G)
        (Sum.inl x : X ⊕ Y) ⊆ F := by
      intro w hw
      rcases connectedComponentIn_subset _ _ hw with ⟨w', hw', e⟩ | ⟨w', _, e⟩
      · rwa [← Sum.inl_injective e]
      · exact absurd e Sum.inr_ne_inl
    exact hT.subset_connectedComponentIn hxC hTF hz
  · have hpre' : IsPreconnected (Sum.inl '' connectedComponentIn F x : Set (X ⊕ Y)) :=
      isPreconnected_connectedComponentIn.image _ continuous_inl.continuousOn
    exact hpre'.subset_connectedComponentIn ⟨x, mem_connectedComponentIn hx, rfl⟩
      ((image_mono (connectedComponentIn_subset F x)).trans subset_union_left)

/-- The same for a point of the second summand. -/
theorem connectedComponentIn_inr_union {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : Set X) {G : Set Y} {y : Y} (hy : y ∈ G) :
    connectedComponentIn (Sum.inl '' F ∪ Sum.inr '' G) (Sum.inr y) =
      Sum.inr '' connectedComponentIn G y := by
  have hyC : (Sum.inr y : X ⊕ Y) ∈
      connectedComponentIn (Sum.inl '' F ∪ Sum.inr '' G) (Sum.inr y) :=
    mem_connectedComponentIn (Or.inr ⟨y, hy, rfl⟩)
  have hpre : IsPreconnected (connectedComponentIn (Sum.inl '' F ∪ Sum.inr '' G)
      (Sum.inr y : X ⊕ Y)) := isPreconnected_connectedComponentIn
  have hsub : connectedComponentIn (Sum.inl '' F ∪ Sum.inr '' G) (Sum.inr y : X ⊕ Y) ⊆
      range Sum.inr :=
    hpre.subset_isClopen isClopen_range_inr ⟨Sum.inr y, hyC, mem_range_self y⟩
  apply Subset.antisymm
  · intro z hz
    obtain ⟨w, rfl⟩ := hsub hz
    refine ⟨w, ?_, rfl⟩
    have hT : IsPreconnected (Sum.inr ⁻¹' connectedComponentIn (Sum.inl '' F ∪ Sum.inr '' G)
        (Sum.inr y : X ⊕ Y)) := by
      rw [← (Topology.IsEmbedding.inr (X := X) (Y := Y)).isInducing.isPreconnected_image,
        image_preimage_eq_of_subset hsub]
      exact hpre
    have hTG : Sum.inr ⁻¹' connectedComponentIn (Sum.inl '' F ∪ Sum.inr '' G)
        (Sum.inr y : X ⊕ Y) ⊆ G := by
      intro w hw
      rcases connectedComponentIn_subset _ _ hw with ⟨w', _, e⟩ | ⟨w', hw', e⟩
      · exact absurd e Sum.inl_ne_inr
      · rwa [← Sum.inr_injective e]
    exact hT.subset_connectedComponentIn hyC hTG hz
  · have hpre' : IsPreconnected (Sum.inr '' connectedComponentIn G y : Set (X ⊕ Y)) :=
      isPreconnected_connectedComponentIn.image _ continuous_inr.continuousOn
    exact hpre'.subset_connectedComponentIn ⟨y, mem_connectedComponentIn hy, rfl⟩
      ((image_mono (connectedComponentIn_subset G y)).trans subset_union_right)

/-- The pieces of `twoCylinders`: the two boundary circles of the first annulus, then those of
the second; the circles `circle × {0}` bear the mark `true`, the circles `circle × {1}` the
mark `false`. -/
def cylinderPiece : Fin 4 → Piece (Annulus ⊕ Annulus)
  | 0 => (Sum.inl '' range annulusPt, Sum.inl true)
  | 1 => (Sum.inl '' range annulusTopPt, Sum.inl false)
  | 2 => (Sum.inr '' range annulusPt, Sum.inl true)
  | 3 => (Sum.inr '' range annulusTopPt, Sum.inl false)

/-- The disjoint union of two closed annuli, with its four boundary circles as closed string
boundaries. -/
def twoCylinders (L : Type) : OpenClosedBorderedSurface.{0} L where
  W := Annulus ⊕ Annulus
  orientation := annulusOrientation.sum annulusOrientation
  n := 4
  piece := cylinderPiece
  label := fun _ => none
  isPieceOf := by
    intro i
    rw [ModelWithCorners.boundary_disjointUnion]
    fin_cases i
    · exact ⟨Sum.inl (annulusPt 0), Or.inl ⟨_, annulusPt_mem_boundary 0, rfl⟩, by
        rw [connectedComponentIn_inl_union _ (annulusPt_mem_boundary 0),
          connectedComponentIn_boundary_annulusPt]⟩
    · exact ⟨Sum.inl (annulusTopPt 0), Or.inl ⟨_, annulusTopPt_mem_boundary 0, rfl⟩, by
        rw [connectedComponentIn_inl_union _ (annulusTopPt_mem_boundary 0),
          connectedComponentIn_boundary_annulusTopPt]⟩
    · exact ⟨Sum.inr (annulusPt 0), Or.inr ⟨_, annulusPt_mem_boundary 0, rfl⟩, by
        rw [connectedComponentIn_inr_union _ (annulusPt_mem_boundary 0),
          connectedComponentIn_boundary_annulusPt]⟩
    · exact ⟨Sum.inr (annulusTopPt 0), Or.inr ⟨_, annulusTopPt_mem_boundary 0, rfl⟩, by
        rw [connectedComponentIn_inr_union _ (annulusTopPt_mem_boundary 0),
          connectedComponentIn_boundary_annulusTopPt]⟩
  boundary_subset := by
    rw [ModelWithCorners.boundary_disjointUnion, boundary_annulus_eq]
    rintro z (⟨x, hx | hx, rfl⟩ | ⟨x, hx | hx, rfl⟩)
    · exact mem_iUnion.2 ⟨0, ⟨x, hx, rfl⟩⟩
    · exact mem_iUnion.2 ⟨1, ⟨x, hx, rfl⟩⟩
    · exact mem_iUnion.2 ⟨2, ⟨x, hx, rfl⟩⟩
    · exact mem_iUnion.2 ⟨3, ⟨x, hx, rfl⟩⟩
  meet := by
    intro i j hij z hz
    exfalso
    have hd := Set.disjoint_left.1 disjoint_range_annulusPt_range_annulusTopPt
    fin_cases i <;> fin_cases j <;> first
      | exact hij rfl
      | (obtain ⟨⟨x, hx, rfl⟩, ⟨y, hy, e⟩⟩ := hz
         first
           | exact Sum.inl_ne_inr e
           | exact Sum.inr_ne_inl e
           | (rw [Sum.inl_injective e] at hy; exact hd hx hy)
           | (rw [Sum.inl_injective e] at hy; exact hd hy hx)
           | (rw [Sum.inr_injective e] at hy; exact hd hx hy)
           | (rw [Sum.inr_injective e] at hy; exact hd hy hx))
  ends_subset := by
    intro i z hz
    fin_cases i <;> exact absurd hz (Set.notMem_empty z)

end OpenClosedAnnulus

end
