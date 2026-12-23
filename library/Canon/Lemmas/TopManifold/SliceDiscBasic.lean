/-
First properties of slice discs, and the flat disc in the closed 4-ball.
-/
import Canon.TopManifold.SliceDisc
import Canon.Lemmas.TopManifold.Obstructions

/-!
# Slice discs: first properties and the standard example

Lemmas on the notions of `Canon/TopManifold/SliceDisc.lean`:

* the boundary of a slice disc lies in the disc, is a circle, and disc and boundary are compact;
* slice discs are carried to slice discs by homeomorphisms of the ambient space;
* the flat disc `x₂ = x₃ = 0` in the closed unit ball of `ℝ⁴` is a slice disc of the great circle
  that it cuts out of the unit sphere, which is therefore topologically slice;
* by invariance of domain, the boundary of a slice disc consists of the points of the disc with a
  chart of type (β) (`IsSliceDisc.mem_boundary_iff_hasBoundaryChartAt`), so it is the part of the
  disc on the boundary `TopManifold.boundary 4 X` of the ambient space
  (`IsSliceDisc.boundary_eq_inter_boundary`, and `IsSliceDisc.boundary_eq_inter_sphere` in the
  closed unit ball); a space without boundary has no slice discs
  (`not_isSliceDisc_of_boundary_eq_empty`);
* hence the boundary of a slice disc is determined by the disc (`IsSliceDisc.boundary_unique`),
  and the flat disc is a slice disc of the great circle only (`isSliceDisc_flatDisc_iff`);
* a slice disc is not three-dimensional, the closed flat disc in `ℝ⁴` is not a slice disc, and
  the boundary of a slice disc bounds a disc in the sense of `Canon/Surface/Curve.lean`
  (`IsSliceDisc.boundsDisk`);
* the boundary of a slice disc is the image of a locally flat knot in the boundary of the
  ambient space (`IsSliceDisc.isKnotImage_boundary`); so a subset of the boundary `3`-manifold
  that is topologically slice is the image of a locally flat knot there
  (`IsTopologicallySlice.isKnotImage_modelBoundary`,
  `IsTopologicallySlice.isKnotImage_sphere`);
* a point with a chart of type (α) has an open neighbourhood homeomorphic, as a pair, to
  `(ℝⁿ, ℝᵏ × 0)` (`HasFlatChartAt.exists_homeomorph_euclideanSpace`), so a slice disc is locally
  flat at the points off its boundary (`IsSliceDisc.exists_homeomorph_euclideanSpace`);
* the bulged disc `x₂ = 0`, `x₃ = 1 - x₀² - x₁²` of the closed unit ball of `ℝ⁴` is a disc bounded
  by the great circle, but not a slice disc (`not_isSliceDisc_bulgedDisc`);
* a continuous map from the ambient space to the circle is not injective on a topologically slice
  subset (`IsTopologicallySlice.not_injOn_of_continuous`); the circle `S¹ × {p}` is slice in
  `D² × S²` (`isSliceDisc_closedBall_prod_singleton`) and not slice in `S¹ × D³`
  (`not_isTopologicallySlice_circle_prod_singleton`), where it is the image of a locally flat
  knot in the boundary (`isKnotImage_boundary_circle_prod_singleton`).
-/

open Set Metric Topology

open scoped Manifold

namespace TopManifold

variable {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X']

/-- The boundary of a slice disc lies in the disc. -/
theorem IsSliceDisc.subset {D K : Set X} (h : IsSliceDisc D K) : K ⊆ D := by
  obtain ⟨-, e, rfl⟩ := h
  rintro _ ⟨p, -, rfl⟩
  exact (e p).2

/-- A slice disc is a proper `2`-dimensional submanifold. -/
theorem IsSliceDisc.isProperSubmanifold {D K : Set X} (h : IsSliceDisc D K) :
    IsProperSubmanifold 4 2 D :=
  h.1

/-- A slice disc is compact. -/
theorem IsSliceDisc.isCompact {D K : Set X} (h : IsSliceDisc D K) : IsCompact D := by
  obtain ⟨-, e, -⟩ := h
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have : CompactSpace D := e.compactSpace
  exact isCompact_iff_compactSpace.2 this

/-- The boundary of a slice disc is homeomorphic to the unit circle. -/
theorem IsSliceDisc.nonempty_homeomorph_circle {D K : Set X} (h : IsSliceDisc D K) :
    Nonempty (K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  obtain ⟨-, e, rfl⟩ := h
  have hinj : Function.Injective (fun p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
      ((e p : D) : X)) := Subtype.val_injective.comp e.injective
  have hemb : Topology.IsEmbedding (fun p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
      ((e p : D) : X)) := Topology.IsEmbedding.subtypeVal.comp e.isEmbedding
  let f : {p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 |
      ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1} ≃ₜ
      ((fun p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 => ((e p : D) : X)) ''
        {p | ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1}) :=
    (hemb.homeomorphImage _)
  let g : {p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 |
      ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1} ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    { toFun := fun p => ⟨p.1.1, mem_sphere_zero_iff_norm.2 p.2⟩
      invFun := fun q => ⟨⟨q.1, mem_closedBall_zero_iff.2 (le_of_eq
        (mem_sphere_zero_iff_norm.1 q.2))⟩, mem_sphere_zero_iff_norm.1 q.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨f.symm.trans g⟩

/-- The boundary of a slice disc is compact. -/
theorem IsSliceDisc.isCompact_boundary {D K : Set X} (h : IsSliceDisc D K) : IsCompact K := by
  obtain ⟨e⟩ := h.nonempty_homeomorph_circle
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have : CompactSpace K := e.symm.compactSpace
  exact isCompact_iff_compactSpace.2 this

/-- The boundary of a slice disc is not empty. -/
theorem IsSliceDisc.nonempty_boundary {D K : Set X} (h : IsSliceDisc D K) : K.Nonempty := by
  obtain ⟨e⟩ := h.nonempty_homeomorph_circle
  have hp : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by simp
  exact ⟨(e.symm ⟨_, hp⟩ : K), (e.symm ⟨_, hp⟩).2⟩

/-- The boundary of a slice disc is not a single point. -/
theorem IsSliceDisc.not_singleton (D : Set X) (x : X) : ¬ IsSliceDisc D {x} := by
  intro h
  obtain ⟨e⟩ := h.nonempty_homeomorph_circle
  have hp : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by simp
  have hq : -EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by simp
  have heq : e.symm ⟨_, hp⟩ = e.symm ⟨_, hq⟩ :=
    Subtype.ext ((e.symm ⟨_, hp⟩).2.trans (e.symm ⟨_, hq⟩).2.symm)
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0)
    (congrArg Subtype.val (e.symm.injective heq))
  simp only [PiLp.neg_apply, PiLp.single_apply, if_true] at h0
  norm_num at h0

/-- The empty set is not topologically slice. -/
theorem not_isTopologicallySlice_empty : ¬ IsTopologicallySlice (∅ : Set X) := by
  rintro ⟨D, hD⟩
  exact hD.nonempty_boundary.ne_empty rfl

/-- The image of a slice disc under a homeomorphism of ambient spaces is a slice disc of the
image of its boundary. -/
theorem IsSliceDisc.image_homeomorph (h : X ≃ₜ X') {D K : Set X} (hD : IsSliceDisc D K) :
    IsSliceDisc (h '' D) (h '' K) := by
  obtain ⟨hprop, e, rfl⟩ := hD
  refine ⟨hprop.image_homeomorph h, e.trans (h.image D), ?_⟩
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨((e p : D) : X), ⟨p, hp, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp, rfl⟩

/-- Being topologically slice is invariant under homeomorphisms of the ambient space. -/
theorem isTopologicallySlice_image_homeomorph (h : X ≃ₜ X') {K : Set X} :
    IsTopologicallySlice (h '' K) ↔ IsTopologicallySlice K := by
  constructor
  · rintro ⟨D, hD⟩
    have := hD.image_homeomorph h.symm
    rw [image_image, show (fun x => h.symm (h x)) = id from funext h.symm_apply_apply,
      image_id] at this
    exact ⟨_, this⟩
  · rintro ⟨D, hD⟩
    exact ⟨_, hD.image_homeomorph h⟩

/-- The flat disc `x₂ = x₃ = 0` in the closed unit ball of `ℝ⁴` is a slice disc of the great
circle that it cuts out of the unit sphere. -/
theorem isSliceDisc_flatDisc :
    IsSliceDisc {x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0}
      {x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0 ∧
          ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1} := by
  refine ⟨isProperSubmanifold_flatDisc_four_two, flatDiscHomeomorph, ?_⟩
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨(flatDiscHomeomorph p).2.1, (flatDiscHomeomorph p).2.2, ?_⟩
    rw [norm_flatDiscHomeomorph]
    exact hp
  · rintro ⟨h2, h3, h1⟩
    refine ⟨flatDiscHomeomorph.symm ⟨x, h2, h3⟩, ?_, ?_⟩
    · have := norm_flatDiscHomeomorph (flatDiscHomeomorph.symm ⟨x, h2, h3⟩)
      rw [Homeomorph.apply_symm_apply] at this
      change ‖((flatDiscHomeomorph.symm ⟨x, h2, h3⟩ :
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) : EuclideanSpace ℝ (Fin 2))‖ = 1
      rw [← this]
      exact h1
    · simp

/-- The great circle `x₂ = x₃ = 0` of the unit sphere, as a subset of the closed unit ball of
`ℝ⁴`, is topologically slice. -/
theorem isTopologicallySlice_greatCircle :
    IsTopologicallySlice {x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0 ∧
        ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1} :=
  ⟨_, isSliceDisc_flatDisc⟩

/-- The great circle `x₂ = x₃ = 0` of the unit sphere of `ℝ⁴`, viewed in the closed unit ball
through the inclusion of the sphere, is topologically slice. -/
theorem isTopologicallySlice_sphere_greatCircle :
    IsTopologicallySlice
      ({p | ∃ q ∈ {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0},
          (q : EuclideanSpace ℝ (Fin 4)) = p} :
        Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  have : ({p | ∃ q ∈ {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0},
          (q : EuclideanSpace ℝ (Fin 4)) = p} :
        Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
      {x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0 ∧
          ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1} := by
    ext p
    constructor
    · rintro ⟨q, ⟨h2, h3⟩, hq⟩
      refine ⟨hq ▸ h2, hq ▸ h3, ?_⟩
      rw [← hq]
      exact mem_sphere_zero_iff_norm.1 q.2
    · rintro ⟨h2, h3, h1⟩
      exact ⟨⟨p.1, mem_sphere_zero_iff_norm.2 h1⟩, ⟨h2, h3⟩, rfl⟩
  rw [this]
  exact isTopologicallySlice_greatCircle

/-! ### The boundary of a slice disc and the boundary of the ambient manifold -/

/-- The points of the boundary of a slice disc are those points of the disc at which it has a
chart of type (β). -/
theorem IsSliceDisc.mem_boundary_iff_hasBoundaryChartAt {D K : Set X} (h : IsSliceDisc D K)
    {x : X} (hx : x ∈ D) : x ∈ K ↔ HasBoundaryChartAt 4 2 D x := by
  obtain ⟨hprop, e, rfl⟩ := h
  have hxe : ((e (e.symm ⟨x, hx⟩) : D) : X) = x := by simp
  constructor
  · rintro ⟨q, hq, hqx⟩
    have hq' : q = e.symm ⟨x, hx⟩ := by
      rw [Homeomorph.eq_symm_apply]
      exact Subtype.ext hqx
    rcases hprop.2.2 x hx with hα | hβ
    · rw [← hxe] at hα
      have := norm_lt_one_of_hasFlatChartAt e _ hα
      rw [← hq'] at this
      exact absurd hq this.ne
    · exact hβ
  · intro hβ
    rw [← hxe] at hβ
    exact ⟨e.symm ⟨x, hx⟩, norm_eq_one_of_hasBoundaryChartAt e _ hβ, hxe⟩

/-- The points of a slice disc off its boundary are those points of the disc at which it has a
chart of type (α). -/
theorem IsSliceDisc.notMem_boundary_iff_hasFlatChartAt {D K : Set X} (h : IsSliceDisc D K)
    {x : X} (hx : x ∈ D) : x ∉ K ↔ HasFlatChartAt 4 2 D x := by
  rw [h.mem_boundary_iff_hasBoundaryChartAt hx]
  obtain ⟨hprop, e, rfl⟩ := h
  have hxe : ((e (e.symm ⟨x, hx⟩) : D) : X) = x := by simp
  constructor
  · intro hnβ
    rcases hprop.2.2 x hx with hα | hβ
    · exact hα
    · exact absurd hβ hnβ
  · intro hα hβ
    rw [← hxe] at hα hβ
    exact (norm_lt_one_of_hasFlatChartAt e _ hα).ne (norm_eq_one_of_hasBoundaryChartAt e _ hβ)

/-- The boundary of a slice disc is the boundary of the disc as a surface. -/
theorem IsSliceDisc.boundary_eq_image_boundary {D K : Set X} (h : IsSliceDisc D K) :
    K = Subtype.val '' boundary 2 D := by
  obtain ⟨-, e, rfl⟩ := h
  rw [← image_boundary e, boundary_closedBall, image_image]

/-- A slice disc meets the boundary of the ambient space exactly in its boundary. -/
theorem IsSliceDisc.boundary_eq_inter_boundary {D K : Set X} (h : IsSliceDisc D K) :
    K = D ∩ boundary 4 X := by
  ext x
  constructor
  · intro hx
    exact ⟨h.subset hx, ((h.mem_boundary_iff_hasBoundaryChartAt (h.subset hx)).1 hx).mem_boundary⟩
  · rintro ⟨hxD, hb⟩
    by_contra hxK
    exact ((h.notMem_boundary_iff_hasFlatChartAt hxD).1 hxK).notMem_boundary hb

/-- A slice disc in the closed unit ball of `ℝ⁴` meets the unit sphere exactly in its
boundary. -/
theorem IsSliceDisc.boundary_eq_inter_sphere
    {D K : Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : IsSliceDisc D K) :
    K = D ∩ {x | ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1} := by
  rw [← boundary_closedBall]
  exact h.boundary_eq_inter_boundary

/-- A topologically slice set lies in the boundary of the ambient space. -/
theorem IsTopologicallySlice.subset_boundary {K : Set X} (h : IsTopologicallySlice K) :
    K ⊆ boundary 4 X := by
  obtain ⟨D, hD⟩ := h
  rw [hD.boundary_eq_inter_boundary]
  exact inter_subset_right

/-- A space without boundary has no slice discs. -/
theorem not_isSliceDisc_of_boundary_eq_empty (hX : boundary 4 X = ∅) (D K : Set X) :
    ¬ IsSliceDisc D K := by
  intro h
  have hK := h.boundary_eq_inter_boundary
  rw [hX, inter_empty] at hK
  exact h.nonempty_boundary.ne_empty hK

/-- No subset of `ℝ⁴` is topologically slice in `ℝ⁴`. -/
theorem not_isTopologicallySlice_euclideanSpace (K : Set (EuclideanSpace ℝ (Fin 4))) :
    ¬ IsTopologicallySlice K := by
  rintro ⟨D, hD⟩
  exact not_isSliceDisc_of_boundary_eq_empty boundary_euclideanSpace D K hD

/-! ### The boundary is determined by the disc -/

/-- The boundary of a slice disc is determined by the disc: it does not depend on the
homeomorphism with the closed unit disc. -/
theorem IsSliceDisc.boundary_unique {D K K' : Set X} (h : IsSliceDisc D K)
    (h' : IsSliceDisc D K') : K = K' :=
  h.boundary_eq_inter_boundary.trans h'.boundary_eq_inter_boundary.symm

/-- The flat disc in the closed unit ball of `ℝ⁴` is a slice disc of the great circle only. -/
theorem isSliceDisc_flatDisc_iff (K : Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    IsSliceDisc {x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0} K ↔
      K = {x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0 ∧
          ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1} :=
  ⟨fun h => h.boundary_unique isSliceDisc_flatDisc, fun h => h ▸ isSliceDisc_flatDisc⟩

/-- The boundary of a slice disc is a proper part of the disc: the centre is not on it. -/
theorem IsSliceDisc.ssubset {D K : Set X} (h : IsSliceDisc D K) : K ⊂ D := by
  refine ⟨h.subset, ?_⟩
  obtain ⟨-, e, rfl⟩ := h
  intro hsub
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    simp
  obtain ⟨p, hp, hpe⟩ := hsub (e ⟨0, h0⟩).2
  have h1 : p = ⟨0, h0⟩ := e.injective (Subtype.ext hpe)
  rw [h1] at hp
  simp at hp

/-- A slice disc is not its own boundary. -/
theorem not_isSliceDisc_self (D : Set X) : ¬ IsSliceDisc D D := fun h =>
  h.ssubset.ne rfl

/-! ### Further non-examples, and the link with curves bounding discs -/

/-- A slice disc is two-dimensional: it is not a proper submanifold of dimension three. -/
theorem IsSliceDisc.not_isProperSubmanifold_three {D K : Set X} (h : IsSliceDisc D K) :
    ¬ IsProperSubmanifold 4 3 D := by
  obtain ⟨-, e, -⟩ := h
  exact not_isProperSubmanifold_of_homeomorph_disc le_rfl e

/-- The closed unit disc of the plane `x₂ = x₃ = 0` of `ℝ⁴` is not a slice disc in `ℝ⁴`, whatever
the boundary: it is a disc and a submanifold, but not a proper one. -/
theorem not_isSliceDisc_closedDisc (K : Set (EuclideanSpace ℝ (Fin 4))) :
    ¬ IsSliceDisc {x : EuclideanSpace ℝ (Fin 4) | ‖x‖ ≤ 1 ∧ x ∈ coordPlane 4 2} K := fun h =>
  not_isProperSubmanifold_closedDisc h.1

/-- The boundary of a slice disc bounds a disc in the sense of curves on surfaces. -/
theorem IsSliceDisc.boundsDisk {D K : Set X} (h : IsSliceDisc D K) : Surface.BoundsDisk K := by
  obtain ⟨-, e, rfl⟩ := h
  refine ⟨fun z => (e (Complex.closedBallHomeomorphEuclidean z) : X), ?_, ?_⟩
  · exact Topology.IsEmbedding.subtypeVal.comp
      (e.isEmbedding.comp Complex.closedBallHomeomorphEuclidean.isEmbedding)
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨Complex.closedBallHomeomorphEuclidean z, ?_, rfl⟩
      show ‖(Complex.closedBallHomeomorphEuclidean z : EuclideanSpace ℝ (Fin 2))‖ = 1
      rw [Complex.norm_closedBallHomeomorphEuclidean]
      exact hz
    · rintro ⟨p, hp, rfl⟩
      refine ⟨Complex.closedBallHomeomorphEuclidean.symm p, ?_, by simp⟩
      show ‖((Complex.closedBallHomeomorphEuclidean.symm p : closedBall (0 : ℂ) 1) : ℂ)‖ = 1
      rw [← Complex.norm_closedBallHomeomorphEuclidean, Homeomorph.apply_symm_apply]
      exact hp

/-- A topologically slice set bounds a disc in the sense of curves on surfaces. -/
theorem IsTopologicallySlice.boundsDisk {K : Set X} (h : IsTopologicallySlice K) :
    Surface.BoundsDisk K := by
  obtain ⟨D, hD⟩ := h
  exact hD.boundsDisk

/-! ### The boundary of a slice disc is the image of a knot in the boundary of the ambient space -/

/-- **The boundary of a slice disc is the image of a locally flat knot in the boundary of the
ambient space.** -/
theorem IsSliceDisc.isKnotImage_boundary {D K : Set X} (h : IsSliceDisc D K) :
    IsKnotImage (Subtype.val ⁻¹' K : Set (boundary 4 X)) := by
  have hK : (Subtype.val ⁻¹' K : Set (boundary 4 X)) = Subtype.val ⁻¹' D := by
    ext x
    rw [mem_preimage, mem_preimage, h.boundary_eq_inter_boundary]
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, x.2⟩⟩
  refine ⟨?_, ?_⟩
  · rw [hK]
    exact h.1.preimage_boundary
  · obtain ⟨e⟩ := h.nonempty_homeomorph_circle
    have himg : Subtype.val '' (Subtype.val ⁻¹' K : Set (boundary 4 X)) = K := by
      rw [Subtype.image_preimage_coe]
      exact inter_eq_right.2 (h.boundary_eq_inter_boundary ▸ inter_subset_right)
    exact ⟨((IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr himg)).trans e⟩

/-- If a space `Y` is embedded in `X` onto the boundary of `X`, then a subset of `Y` whose image
is topologically slice in `X` is the image of a locally flat knot in `Y`. -/
theorem IsTopologicallySlice.isKnotImage_of_isEmbedding {Y : Type*} [TopologicalSpace Y]
    {ι : Y → X} (hι : IsEmbedding ι) (hr : range ι = boundary 4 X) {K : Set Y}
    (h : IsTopologicallySlice (ι '' K)) : IsKnotImage K := by
  obtain ⟨D, hD⟩ := h
  have h1 := hD.isKnotImage_boundary
  let e : Y ≃ₜ boundary 4 X := hι.toHomeomorph.trans (Homeomorph.setCongr hr)
  have he : ∀ y, ((e y : boundary 4 X) : X) = ι y := fun y => rfl
  have hK : e '' K = (Subtype.val ⁻¹' (ι '' K) : Set (boundary 4 X)) := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, (he y).symm⟩
    · rintro ⟨y, hy, hyz⟩
      exact ⟨y, hy, Subtype.ext ((he y).trans hyz)⟩
  rw [← hK] at h1
  exact (isKnotImage_image_homeomorph e).1 h1

/-- In a `4`-manifold with boundary in Mathlib's sense, a subset of the boundary that is
topologically slice is the image of a locally flat knot in the boundary. -/
theorem IsTopologicallySlice.isKnotImage_modelBoundary
    [ChartedSpace (EuclideanHalfSpace 4) X] {K : Set ((𝓡∂ 4).boundary X)}
    (h : IsTopologicallySlice (Subtype.val '' K : Set X)) : IsKnotImage K :=
  h.isKnotImage_of_isEmbedding IsEmbedding.subtypeVal
    (by rw [Subtype.range_coe]; exact boundary_eq_modelBoundary.symm)

/-- A subset of the unit sphere of `ℝ⁴` that is topologically slice in the closed unit ball is
the image of a locally flat knot in the sphere. -/
theorem IsTopologicallySlice.isKnotImage_sphere
    {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : IsTopologicallySlice
      ({p | ∃ q ∈ K, (q : EuclideanSpace ℝ (Fin 4)) = p} :
        Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1))) :
    IsKnotImage K := by
  have hsub : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊆ closedBall 0 1 := sphere_subset_closedBall
  have himg : ({p | ∃ q ∈ K, (q : EuclideanSpace ℝ (Fin 4)) = p} :
      Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) = inclusion hsub '' K := by
    ext p
    constructor
    · rintro ⟨q, hq, hqp⟩
      exact ⟨q, hq, Subtype.ext hqp⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, hq, rfl⟩
  rw [himg] at h
  refine h.isKnotImage_of_isEmbedding (IsEmbedding.inclusion hsub) ?_
  rw [boundary_closedBall, range_inclusion]
  ext p
  exact mem_sphere_zero_iff_norm

/-! ### Flat pairs at the points off the boundary -/

/-- The radial homeomorphism of `ℝⁿ` onto a ball centred on the coordinate plane preserves the
coordinate plane. -/
theorem univBall_mem_coordPlane_iff {n k : ℕ} {c : EuclideanSpace ℝ (Fin n)}
    (hc : c ∈ coordPlane n k) {r : ℝ} (hr : 0 < r) (v : EuclideanSpace ℝ (Fin n)) :
    OpenPartialHomeomorph.univBall c r v ∈ coordPlane n k ↔ v ∈ coordPlane n k := by
  have happ : OpenPartialHomeomorph.univBall c r v = r • ((√(1 + ‖v‖ ^ 2))⁻¹ • v) + c := by
    rw [OpenPartialHomeomorph.univBall, dif_pos hr]
    rfl
  have hs : (√(1 + ‖v‖ ^ 2))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity))
  rw [happ]
  constructor
  · intro h i hi
    have h1 := h i hi
    rw [PiLp.add_apply, hc i hi, add_zero, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
      smul_eq_mul] at h1
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hr.ne')).resolve_left hs
  · intro h i hi
    rw [PiLp.add_apply, hc i hi, add_zero, PiLp.smul_apply, PiLp.smul_apply, h i hi, smul_zero,
      smul_zero]

/-- A point of `S` with a chart of type (α) has an open neighbourhood `U` in the ambient space
with a homeomorphism of pairs `(U, U ∩ S) ≅ (ℝⁿ, ℝᵏ × 0)` that sends the point to the origin. -/
theorem HasFlatChartAt.exists_homeomorph_euclideanSpace {n k : ℕ} {S : Set X} {x : X}
    (h : HasFlatChartAt n k S x) (hx : x ∈ S) :
    ∃ (U : Set X) (hxU : x ∈ U), IsOpen U ∧ ∃ e : U ≃ₜ EuclideanSpace ℝ (Fin n),
      e ⟨x, hxU⟩ = 0 ∧ ∀ y : U, (y : X) ∈ S ↔ e y ∈ coordPlane n k := by
  obtain ⟨Φ, hxs, hΦ⟩ := h
  have hc : Φ x ∈ coordPlane n k := (mem_iff_of_image_source_inter_eq Φ hΦ hxs).1 hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Φ.open_target (Φ x) (Φ.map_source hxs)
  have htarget := OpenPartialHomeomorph.univBall_target (E := EuclideanSpace ℝ (Fin n)) (Φ x) hr
  have hmemball : ∀ v : EuclideanSpace ℝ (Fin n),
      OpenPartialHomeomorph.univBall (Φ x) r v ∈ ball (Φ x) r := fun v => by
    rw [← htarget]
    exact (OpenPartialHomeomorph.univBall (Φ x) r).map_source (by simp)
  refine ⟨Φ.source ∩ Φ ⁻¹' ball (Φ x) r, ⟨hxs, mem_ball_self hr⟩,
    Φ.isOpen_inter_preimage isOpen_ball, ?_⟩
  let e : ↥(Φ.source ∩ Φ ⁻¹' ball (Φ x) r) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    { toFun := fun y => (OpenPartialHomeomorph.univBall (Φ x) r).symm (Φ y)
      invFun := fun v => ⟨Φ.symm (OpenPartialHomeomorph.univBall (Φ x) r v),
        Φ.map_target (hball (hmemball v)), by
          change Φ (Φ.symm _) ∈ ball (Φ x) r
          rw [Φ.right_inv (hball (hmemball v))]
          exact hmemball v⟩
      left_inv := fun y => by
        apply Subtype.ext
        change Φ.symm (OpenPartialHomeomorph.univBall (Φ x) r
          ((OpenPartialHomeomorph.univBall (Φ x) r).symm (Φ y))) = y
        rw [(OpenPartialHomeomorph.univBall (Φ x) r).right_inv (by rw [htarget]; exact y.2.2),
          Φ.left_inv y.2.1]
      right_inv := fun v => by
        change (OpenPartialHomeomorph.univBall (Φ x) r).symm
          (Φ (Φ.symm (OpenPartialHomeomorph.univBall (Φ x) r v))) = v
        rw [Φ.right_inv (hball (hmemball v)),
          (OpenPartialHomeomorph.univBall (Φ x) r).left_inv (by simp)]
      continuous_toFun := by
        refine (OpenPartialHomeomorph.continuousOn_univBall_symm (Φ x) r).comp_continuous
          ?_ fun y => y.2.2
        exact Φ.continuousOn.comp_continuous continuous_subtype_val fun y => y.2.1
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact Φ.symm.continuousOn.comp_continuous
          (OpenPartialHomeomorph.continuous_univBall (Φ x) r) fun v => hball (hmemball v) }
  refine ⟨e, OpenPartialHomeomorph.univBall_symm_apply_center (Φ x) r, fun y => ?_⟩
  rw [mem_iff_of_image_source_inter_eq Φ hΦ y.2.1, ← univBall_mem_coordPlane_iff hc hr (e y)]
  change _ ↔ OpenPartialHomeomorph.univBall (Φ x) r
    ((OpenPartialHomeomorph.univBall (Φ x) r).symm (Φ y)) ∈ coordPlane n k
  rw [(OpenPartialHomeomorph.univBall (Φ x) r).right_inv (by rw [htarget]; exact y.2.2)]

/-- **A slice disc is locally flat at its interior points.**  Every point of a slice disc off its
boundary has an open neighbourhood `U` in the ambient space with a homeomorphism of pairs
`(U, U ∩ D) ≅ (ℝ⁴, ℝ² × 0)` that sends the point to the origin. -/
theorem IsSliceDisc.exists_homeomorph_euclideanSpace {D K : Set X} (h : IsSliceDisc D K) {x : X}
    (hx : x ∈ D) (hxK : x ∉ K) :
    ∃ (U : Set X) (hxU : x ∈ U), IsOpen U ∧ ∃ e : U ≃ₜ EuclideanSpace ℝ (Fin 4),
      e ⟨x, hxU⟩ = 0 ∧ ∀ y : U, (y : X) ∈ D ↔ e y ∈ coordPlane 4 2 :=
  ((h.notMem_boundary_iff_hasFlatChartAt hx).1 hxK).exists_homeomorph_euclideanSpace hx

/-! ### The bulged disc: a disc that touches the sphere at its centre -/

/-- The map `ℝ² → ℝ⁴`, `(a, b) ↦ (a, b, 0, 1 - a² - b²)`, whose image is a paraboloid in the
hyperplane `x₂ = 0`. -/
noncomputable def bulgeIncl (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[p 0, p 1, 0, 1 - p 0 ^ 2 - p 1 ^ 2]

/-- The paraboloid map is continuous. -/
theorem continuous_bulgeIncl : Continuous bulgeIncl := by
  unfold bulgeIncl
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  fin_cases j <;> simp <;> fun_prop

/-- The square of the norm of a vector of `ℝ⁴` is the sum of the squares of its coordinates. -/
theorem norm_sq_eq_four (x : EuclideanSpace ℝ (Fin 4)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp

/-- The square of the norm of a vector of `ℝ²` is the sum of the squares of its coordinates. -/
theorem norm_sq_eq_two (p : EuclideanSpace ℝ (Fin 2)) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp

/-- The closed unit disc of `ℝ²` is homeomorphic to the bulged disc `x₂ = 0`,
`x₃ = 1 - x₀² - x₁²` of the closed unit ball of `ℝ⁴`, by `(a, b) ↦ (a, b, 0, 1 - a² - b²)`. -/
noncomputable def bulgedDiscHomeomorph :
    closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ
      {x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 =
          1 - (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 - (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2} where
  toFun p := ⟨⟨bulgeIncl p, by
    have hp : ‖(p : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ 1 := by
      have := mem_closedBall_zero_iff.1 p.2
      nlinarith [norm_nonneg (p : EuclideanSpace ℝ (Fin 2))]
    rw [norm_sq_eq_two] at hp
    have h0 := sq_nonneg ((p : EuclideanSpace ℝ (Fin 2)) 0)
    have h1 := sq_nonneg ((p : EuclideanSpace ℝ (Fin 2)) 1)
    have hn : ‖bulgeIncl p‖ ^ 2 ≤ 1 := by
      rw [norm_sq_eq_four]
      simp only [bulgeIncl, Fin.isValue, PiLp.toLp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons]
      nlinarith
    rw [mem_closedBall_zero_iff]
    nlinarith [norm_nonneg (bulgeIncl p)]⟩, by simp [bulgeIncl], by simp [bulgeIncl]⟩
  invFun x := ⟨planeProj x.1, by
    have hx : ‖(x.1 : EuclideanSpace ℝ (Fin 4))‖ ^ 2 ≤ 1 := by
      have := mem_closedBall_zero_iff.1 x.1.2
      nlinarith [norm_nonneg (x.1 : EuclideanSpace ℝ (Fin 4))]
    rw [norm_sq_eq_four] at hx
    have hn : ‖planeProj x.1‖ ^ 2 ≤ 1 := by
      rw [norm_sq_eq_two]
      simp only [planeProj, Fin.isValue, PiLp.toLp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      nlinarith [sq_nonneg ((x.1 : EuclideanSpace ℝ (Fin 4)) 2),
        sq_nonneg ((x.1 : EuclideanSpace ℝ (Fin 4)) 3)]
    rw [mem_closedBall_zero_iff]
    nlinarith [norm_nonneg (planeProj x.1)]⟩
  left_inv p := by
    apply Subtype.ext
    ext j
    fin_cases j <;> simp [planeProj, bulgeIncl]
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    ext j
    fin_cases j <;> simp [planeProj, bulgeIncl, x.2.1, x.2.2]
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact continuous_bulgeIncl.comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_planeProj.comp (continuous_subtype_val.comp continuous_subtype_val)

/-- `bulgedDiscHomeomorph` is `(a, b) ↦ (a, b, 0, 1 - a² - b²)`. -/
theorem bulgedDiscHomeomorph_apply (p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ((bulgedDiscHomeomorph p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = bulgeIncl p :=
  rfl

/-- The boundary circle of the bulged disc is the great circle `x₂ = x₃ = 0` of the unit
sphere. -/
theorem bulgedDiscHomeomorph_image_unitCircle :
    (fun p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
        ((bulgedDiscHomeomorph p : _) : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) ''
      {p | ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1} =
    {x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0 ∧
        ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1} := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hp' : (p : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 + (p : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 = 1 := by
      rw [← norm_sq_eq_two, show ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1 from hp, one_pow]
    have h3 : bulgeIncl p 3 = 0 := by
      simp only [bulgeIncl, Fin.isValue, PiLp.toLp_apply, Matrix.cons_val_three,
        Matrix.tail_cons, Matrix.head_cons]
      linarith
    refine ⟨by simp [bulgedDiscHomeomorph_apply, bulgeIncl], h3, ?_⟩
    have hn : ‖bulgeIncl p‖ ^ 2 = 1 := by
      rw [norm_sq_eq_four, h3]
      simp only [bulgeIncl, Fin.isValue, PiLp.toLp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      nlinarith
    have h0 := norm_nonneg (bulgeIncl p)
    change ‖bulgeIncl p‖ = 1
    nlinarith
  · rintro ⟨h2, h3, hn⟩
    have hx : (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 = 1 := by
      have := norm_sq_eq_four (x : EuclideanSpace ℝ (Fin 4))
      rw [hn, h2, h3] at this
      linarith
    have hmem : x ∈ {x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 =
          1 - (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 - (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2} :=
      ⟨h2, by rw [h3]; linarith⟩
    refine ⟨bulgedDiscHomeomorph.symm ⟨x, hmem⟩, ?_, ?_⟩
    · change ‖planeProj (x : EuclideanSpace ℝ (Fin 4))‖ = 1
      rw [norm_planeProj h2 h3, hn]
    · simp

/-- The bulged disc `x₂ = 0`, `x₃ = 1 - x₀² - x₁²` of the closed unit ball of `ℝ⁴` is not a slice
disc of anything.  It is a closed disc whose boundary circle is the great circle `x₂ = x₃ = 0`,
but its centre `(0, 0, 0, 1)` lies on the unit sphere, while a slice disc meets the sphere
exactly in its boundary circle. -/
theorem not_isSliceDisc_bulgedDisc (K : Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ¬ IsSliceDisc {x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 =
        1 - (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 - (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2} K := by
  intro h
  have hK := h.boundary_eq_inter_sphere
  obtain ⟨e⟩ := h.nonempty_homeomorph_circle
  have h1 : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    refine isConnected_iff_connectedSpace.1 (isConnected_sphere ?_ 0 zero_le_one)
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have : ConnectedSpace K := e.symm.surjective.connectedSpace e.symm.continuous
  -- the centre and a point of the great circle
  have hN : ‖(EuclideanSpace.single (3 : Fin 4) (1 : ℝ))‖ ≤ 1 := by simp
  have hE : ‖(EuclideanSpace.single (0 : Fin 4) (1 : ℝ))‖ ≤ 1 := by simp
  have hNK : (⟨EuclideanSpace.single (3 : Fin 4) (1 : ℝ), mem_closedBall_zero_iff.2 hN⟩ :
      closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ K := by
    rw [hK]
    refine ⟨⟨by simp, by simp⟩, by simp⟩
  have hEK : (⟨EuclideanSpace.single (0 : Fin 4) (1 : ℝ), mem_closedBall_zero_iff.2 hE⟩ :
      closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ K := by
    rw [hK]
    refine ⟨⟨by simp, by simp⟩, by simp⟩
  have hf : Continuous fun x : K =>
      ((x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) 3 := by
    fun_prop
  obtain ⟨x, hx⟩ := intermediate_value_univ (⟨_, hEK⟩ : K) ⟨_, hNK⟩ hf
    (show (1 / 2 : ℝ) ∈ Icc _ _ by simp; norm_num)
  obtain ⟨⟨h2, h3⟩, hn⟩ := hK.subset x.2
  have hsq := norm_sq_eq_four ((x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    EuclideanSpace ℝ (Fin 4))
  have hx' : ((x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) 3 =
      1 / 2 := hx
  rw [show ‖((x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))‖ = 1
    from hn, h2, hx'] at hsq
  rw [hx'] at h3
  nlinarith

/-! ### Circles in products: slice in `D² × S²`, not slice in `S¹ × D³` -/

/-- No continuous map from the closed unit disc of `ℝ²` to the circle is injective on the unit
circle: the map lifts to the real line, and a continuous real function on a circle is not
injective. -/
theorem not_injOn_unitCircle_of_continuous_closedBall
    {g : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → Circle} (hg : Continuous g) :
    ¬ InjOn g {p | ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1} := by
  intro hinj
  -- radial retraction of the plane onto the closed unit disc
  have hmaxpos : ∀ x : EuclideanSpace ℝ (Fin 2), 0 < max 1 ‖x‖ := fun x =>
    lt_of_lt_of_le one_pos (le_max_left _ _)
  have hmem : ∀ x : EuclideanSpace ℝ (Fin 2),
      (max 1 ‖x‖)⁻¹ • x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro x
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (hmaxpos x).le,
      inv_mul_le_iff₀ (hmaxpos x), mul_one]
    exact le_max_right _ _
  let ρ : EuclideanSpace ℝ (Fin 2) → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun x =>
    ⟨(max 1 ‖x‖)⁻¹ • x, hmem x⟩
  have hρ : Continuous ρ :=
    Continuous.subtype_mk (((continuous_const.max continuous_norm).inv₀
      fun x => (hmaxpos x).ne').smul continuous_id) _
  have hρ1 : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ = 1 →
      ((ρ x : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) : EuclideanSpace ℝ (Fin 2)) = x := by
    intro x hx
    change (max 1 ‖x‖)⁻¹ • x = x
    rw [hx, max_self, inv_one, one_smul]
  -- lift `g ∘ ρ` through the exponential
  obtain ⟨F, hF⟩ := Circle.exists_lift_of_forall_map_eq_one
    (⟨fun x => g (ρ x), hg.comp hρ⟩ : C(EuclideanSpace ℝ (Fin 2), Circle)) 0
    (fun α => by rw [Subsingleton.elim α 1, map_one])
  refine Circle.not_injective_of_continuous
    (f := fun z => F (Circle.homeomorphEuclideanSphere z : EuclideanSpace ℝ (Fin 2)))
    (F.continuous.comp (continuous_subtype_val.comp Circle.homeomorphEuclideanSphere.continuous))
    ?_
  intro z w hzw
  have hz : ‖(Circle.homeomorphEuclideanSphere z : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
    mem_sphere_zero_iff_norm.1 (Circle.homeomorphEuclideanSphere z).2
  have hw : ‖(Circle.homeomorphEuclideanSphere w : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
    mem_sphere_zero_iff_norm.1 (Circle.homeomorphEuclideanSphere w).2
  have h1 : g (ρ (Circle.homeomorphEuclideanSphere z)) =
      g (ρ (Circle.homeomorphEuclideanSphere w)) := by
    have := congrArg Circle.exp hzw
    rwa [hF, hF] at this
  have hz' : ρ (Circle.homeomorphEuclideanSphere z) ∈
      {p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 | ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1} := by
    change ‖(ρ _ : EuclideanSpace ℝ (Fin 2))‖ = 1
    rw [hρ1 _ hz]
    exact hz
  have hw' : ρ (Circle.homeomorphEuclideanSphere w) ∈
      {p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 | ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1} := by
    change ‖(ρ _ : EuclideanSpace ℝ (Fin 2))‖ = 1
    rw [hρ1 _ hw]
    exact hw
  have h2 := hinj hz' hw' h1
  have h3 : (Circle.homeomorphEuclideanSphere z : EuclideanSpace ℝ (Fin 2)) =
      Circle.homeomorphEuclideanSphere w := by
    rw [← hρ1 _ hz, ← hρ1 _ hw, h2]
  exact Circle.homeomorphEuclideanSphere.injective (Subtype.ext h3)

/-- A continuous map from the ambient space to the circle is not injective on a topologically
slice subset: the subset bounds a disc, over which the map lifts to the real line. -/
theorem IsTopologicallySlice.not_injOn_of_continuous {K : Set X} (h : IsTopologicallySlice K)
    {f : X → Circle} (hf : Continuous f) : ¬ InjOn f K := by
  obtain ⟨D, -, e, rfl⟩ := h
  intro hinj
  refine not_injOn_unitCircle_of_continuous_closedBall (g := fun p => f (e p))
    (hf.comp (continuous_subtype_val.comp e.continuous)) ?_
  intro p hp q hq hpq
  exact e.injective (Subtype.ext (hinj ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ hpq))

/-- The slice `Y × {p}` of a product is homeomorphic to `Y`. -/
def homeomorphUnivProdSingleton (Y : Type*) [TopologicalSpace Y] (p : X) :
    Y ≃ₜ (univ ×ˢ {p} : Set (Y × X)) where
  toFun a := ⟨(a, p), mk_mem_prod (mem_univ a) rfl⟩
  invFun q := q.1.1
  left_inv _ := rfl
  right_inv q := by
    obtain ⟨⟨a, b⟩, -, hb⟩ := q
    obtain rfl : b = p := hb
    rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- In `D² × S²`, the product of the closed unit disc with the unit sphere of `ℝ³`, each disc
`D² × {p}` is a slice disc, bounded by the circle `S¹ × {p}`. -/
theorem isSliceDisc_closedBall_prod_singleton {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1) :
    IsSliceDisc
      {q : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        (q.2 : EuclideanSpace ℝ (Fin 3)) = p}
      {q | ‖(q.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 ∧ (q.2 : EuclideanSpace ℝ (Fin 3)) = p} := by
  have hset : {q : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | (q.2 : EuclideanSpace ℝ (Fin 3)) = p} =
      univ ×ˢ {(⟨p, mem_sphere_zero_iff_norm.2 hp⟩ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)} := by
    ext q
    simp [Subtype.ext_iff]
  obtain ⟨Φ, hΦ, -⟩ := exists_sphere_euclideanChart (n := 2)
    (⟨p, mem_sphere_zero_iff_norm.2 hp⟩ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  rw [hset]
  refine ⟨isProperSubmanifold_prod_singleton_of_halfSpace (k := 2) (m := 2)
    exists_closedBall_chart ⟨Φ, hΦ⟩, homeomorphUnivProdSingleton _ _, ?_⟩
  ext q
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨ha, rfl⟩
  · rintro ⟨hq1, hq2⟩
    exact ⟨q.1, hq1, Prod.ext rfl (Subtype.ext hq2.symm)⟩

/-- In `S¹ × D³`, the product of the circle with the closed unit ball of `ℝ³`, no circle
`S¹ × {b}` is topologically slice: the projection to the circle is injective on it. -/
theorem not_isTopologicallySlice_circle_prod_singleton (b : EuclideanSpace ℝ (Fin 3)) :
    ¬ IsTopologicallySlice
      {q : Circle × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        (q.2 : EuclideanSpace ℝ (Fin 3)) = b} := by
  intro h
  refine h.not_injOn_of_continuous (f := Prod.fst) continuous_fst ?_
  rintro ⟨a, c⟩ hc ⟨a', c'⟩ hc' haa
  have h1 : (c : EuclideanSpace ℝ (Fin 3)) = b := hc
  have h2 : (c' : EuclideanSpace ℝ (Fin 3)) = b := hc'
  exact Prod.ext haa (Subtype.ext (h1.trans h2.symm))

/-- In `S¹ × S²`, the product of the circle with the unit sphere of `ℝ³`, each circle `S¹ × {p}`
is the image of a locally flat knot. -/
theorem isKnotImage_circle_prod_singleton (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    IsKnotImage (univ ×ˢ {p} : Set (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  obtain ⟨Φ, hp, -⟩ := exists_sphere_euclideanChart (n := 2) p
  exact ⟨isProperSubmanifold_prod_singleton (k := 1) (m := 2) exists_chart_circle ⟨Φ, hp⟩,
    ⟨(homeomorphUnivProdSingleton _ p).symm.trans Circle.homeomorphEuclideanSphere⟩⟩

/-- The boundary of `S¹ × D³`, the product of the circle with the closed unit ball of `ℝ³`, is
`S¹ × S²`. -/
theorem boundary_circle_prod_closedBall :
    boundary 4 (Circle × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) =
      {q | ‖(q.2 : EuclideanSpace ℝ (Fin 3))‖ = 1} := by
  ext ⟨a, c⟩
  have h := mem_boundary_prod_iff' (k := 3) (m := 1) (x := a) (y := c) (exists_chart_circle a)
    (exists_closedBall_chart c)
  rw [boundary_closedBall] at h
  exact h

/-- The homeomorphism of `S¹ × S²` with the boundary of `S¹ × D³`. -/
noncomputable def circleProdSphereHomeomorphBoundary :
    Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      boundary 4 (Circle × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  toFun q := ⟨(q.1, ⟨q.2, sphere_subset_closedBall q.2.2⟩), by
    rw [boundary_circle_prod_closedBall]
    exact mem_sphere_zero_iff_norm.1 q.2.2⟩
  invFun z := (z.1.1, ⟨z.1.2,
    mem_sphere_zero_iff_norm.2 (boundary_circle_prod_closedBall.subset z.2)⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- For a unit vector `b` of `ℝ³`, the circle `S¹ × {b}` is the image of a locally flat knot in
the boundary of `S¹ × D³`. -/
theorem isKnotImage_boundary_circle_prod_singleton {b : EuclideanSpace ℝ (Fin 3)}
    (hb : ‖b‖ = 1) :
    IsKnotImage
      {z : boundary 4 (Circle × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) |
        ((z : Circle × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).2 :
          EuclideanSpace ℝ (Fin 3)) = b} := by
  have h := isKnotImage_circle_prod_singleton ⟨b, mem_sphere_zero_iff_norm.2 hb⟩
  have himg : circleProdSphereHomeomorphBoundary ''
      (univ ×ˢ {(⟨b, mem_sphere_zero_iff_norm.2 hb⟩ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}) =
      {z : boundary 4 (Circle × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) |
        ((z : Circle × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).2 :
          EuclideanSpace ℝ (Fin 3)) = b} := by
    ext z
    constructor
    · rintro ⟨q, ⟨-, hq⟩, rfl⟩
      have hq' : q.2 = ⟨b, mem_sphere_zero_iff_norm.2 hb⟩ := hq
      exact congrArg Subtype.val hq'
    · intro hz
      refine ⟨circleProdSphereHomeomorphBoundary.symm z, ⟨mem_univ _, ?_⟩, by simp⟩
      exact Subtype.ext hz
  rw [← himg]
  exact (isKnotImage_image_homeomorph circleProdSphereHomeomorphBoundary).2 h

end TopManifold
