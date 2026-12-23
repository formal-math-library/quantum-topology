/-
Two discs glued along their common boundary, or along an arc of it.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.CellDouble
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Cells.SimplexCells
import Canon.Lemmas.SimplicialComplex.BasisRealization
import Canon.Topology.PiecewiseLinear.PiecewiseLinearManifold
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.BoundaryComplex
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.CellUnion
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.SphereLinks

/-!
# Links in a union of two complexes

In complexes on a finite set of vertices, realised on the basis vectors, two 2-balls that meet
in the boundary of both form a 2-sphere, and two that meet in an arc of both boundaries form a
2-ball.  These are the links of the vertices of two 3-manifolds glued along surfaces in their
boundaries.

## Main results

* `isCombinatorialBall_of_card_two_free`: a link with a free edge is a ball.
* `isCombinatorialSphere_union`: two balls glued along their boundaries.
* `isCombinatorialBall_union`: two balls glued along an arc of their boundaries.
* `isCombinatorialSphere_and_ball_image`: spheres and balls under injective maps of vertices.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends HandleCalculus

namespace ShortProofs.TuraevViroExtended

variable {V : Type*} [Fintype V] [DecidableEq V] {P Q R C D : PreAbstractSimplicialComplex V}

/-- The standard realisation realises its complex on the basis vectors. -/
theorem isBasisRealization_standard (P : PreAbstractSimplicialComplex V) :
    IsBasisRealization (standardRealization P) P :=
  rfl

/-- The standard realisation of a finite complex has finitely many faces. -/
theorem finite_standard (P : PreAbstractSimplicialComplex V) :
    (standardRealization P).faces.Finite :=
  (isBasisRealization_standard P).finite_faces

/-- The polyhedron of a union of two complexes is the union of their polyhedra. -/
theorem space_standard_union (hR : R.faces = P.faces ∪ Q.faces) :
    (standardRealization R).space =
      (standardRealization P).space ∪ (standardRealization Q).space := by
  ext x
  simp only [mem_union, (isBasisRealization_standard _).mem_space_iff, hR]
  exact ⟨fun ⟨s, hs, h⟩ => hs.imp (fun hs => ⟨s, hs, h⟩) (fun hs => ⟨s, hs, h⟩),
    fun h => h.elim (fun ⟨s, hs, h⟩ => ⟨s, Or.inl hs, h⟩) fun ⟨s, hs, h⟩ => ⟨s, Or.inr hs, h⟩⟩

/-- The polyhedron of the common part of two complexes is the common part of their polyhedra. -/
theorem space_standard_inter (hC : C.faces = P.faces ∩ Q.faces) :
    (standardRealization C).space =
      (standardRealization P).space ∩ (standardRealization Q).space := by
  ext x
  simp only [mem_inter_iff, (isBasisRealization_standard _).mem_space_iff, hC]
  constructor
  · rintro ⟨s, hs, h⟩
    exact ⟨⟨s, hs.1, h⟩, s, hs.2, h⟩
  · rintro ⟨⟨s, hs, hx, hsum, hout⟩, t, ht, -, -, hout'⟩
    let u := s.filter fun i => x i ≠ 0
    have hu : ∑ i ∈ u, x i = 1 := by rw [Finset.sum_filter_ne_zero]; exact hsum
    have hne : u.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h => by simp [h] at hu
    have hut : u ⊆ t := fun i hi => by_contra fun h => (Finset.mem_filter.1 hi).2 (hout' i h)
    refine ⟨u, ⟨(P.isRelLowerSet_faces hs).2 (Finset.filter_subset _ _) hne,
      (Q.isRelLowerSet_faces ht).2 hut hne⟩, hx, hu, fun i hi => ?_⟩
    by_cases his : i ∈ s
    · exact not_not.1 fun h => hi (Finset.mem_filter.2 ⟨his, h⟩)
    · exact hout i his

/-- The boundary of a complex of dimension `n` consists of the simplices below its free
`(n - 1)`-simplices. -/
theorem space_boundary_standard (n : ℕ)
    (hC : ∀ t, t ∈ C.faces ↔ t ∈ P.faces ∧ ∃ e ∈ P.faces, t ⊆ e ∧ e.card = n ∧
      ∃! w, w ∈ P.faces ∧ e ⊆ w ∧ w.card = n + 1) :
    ((standardRealization P).boundary n).space = (standardRealization C).space := by
  have hP := isBasisRealization_standard P
  have hi : Function.Injective fun v : V => (Pi.single v 1 : V → ℝ) := single_one_injective'
  have key : IsBasisRealization ((standardRealization P).boundary n) C := by
    show _ = _
    ext s
    constructor
    · rintro ⟨hs, u, hu, hsu, huc, w, ⟨hw, huw, hwc⟩, huniq⟩
      rw [hP] at hs hu hw
      obtain ⟨t, ht, rfl⟩ := hs
      obtain ⟨e, he, rfl⟩ := hu
      obtain ⟨w, hw, rfl⟩ := hw
      refine ⟨t, (hC t).2 ⟨ht, e, he, (Finset.image_subset_image_iff hi).1 hsu, ?_, w,
        ⟨hw, (Finset.image_subset_image_iff hi).1 huw, ?_⟩, fun y ⟨hy, hey, hyc⟩ => ?_⟩, rfl⟩
      · rwa [Finset.card_image_of_injective _ hi] at huc
      · rwa [Finset.card_image_of_injective _ hi] at hwc
      · exact Finset.image_injective hi (huniq (y.image _) ⟨(hP.image_mem_faces_iff y).2 hy,
          Finset.image_subset_image hey, by rw [Finset.card_image_of_injective _ hi, hyc]⟩)
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨ht, e, he, hte, hec, w, ⟨hw, hew, hwc⟩, huniq⟩ := (hC t).1 ht
      refine ⟨(hP.image_mem_faces_iff t).2 ht, e.image _, (hP.image_mem_faces_iff e).2 he,
        Finset.image_subset_image hte, by rw [Finset.card_image_of_injective _ hi, hec],
        w.image _, ⟨(hP.image_mem_faces_iff w).2 hw, Finset.image_subset_image hew,
          by rw [Finset.card_image_of_injective _ hi, hwc]⟩, fun y hy => ?_⟩
      obtain ⟨hy, hey, hyc⟩ := hy
      rw [hP] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      rw [huniq z ⟨hz, (Finset.image_subset_image_iff hi).1 hey,
        by rwa [Finset.card_image_of_injective _ hi] at hyc⟩]
  ext x
  rw [key.mem_space_iff, (isBasisRealization_standard C).mem_space_iff]

/-- A 2-sphere or 2-ball with a free edge is a ball. -/
theorem isCombinatorialBall_of_card_two_free
    (h : (standardRealization P).IsCombinatorialSphere 2 ∨
      (standardRealization P).IsCombinatorialBall 2)
    {e : Finset V} (he : e ∈ P.faces) (hec : e.card = 2)
    (hfree : ∃! w, w ∈ P.faces ∧ e ⊆ w ∧ w.card = 3) :
    (standardRealization P).IsCombinatorialBall 2 := by
  refine h.resolve_left fun hs => ?_
  obtain ⟨ψ, hψ⟩ := exists_bijOn_plSphere (finite_standard P) hs
  have hempty := plBoundary_eq_empty_of_plSphere hψ
  rw [HandleCalculus.plBoundary_eq_space_boundary
    (isCombinatorialManifoldWithBoundary_sphere_or_ball (m := 1) (finite_standard P) (Or.inl hs))]
    at hempty
  have hP := isBasisRealization_standard P
  have hi : Function.Injective fun v : V => (Pi.single v 1 : V → ℝ) := single_one_injective'
  obtain ⟨w, ⟨hw, hew, hwc⟩, huniq⟩ := hfree
  have hmem : e.image (fun v => (Pi.single v 1 : V → ℝ)) ∈
      ((standardRealization P).boundary 2).faces := by
    refine ⟨(hP.image_mem_faces_iff e).2 he, _, (hP.image_mem_faces_iff e).2 he, subset_rfl,
      by rw [Finset.card_image_of_injective _ hi, hec],
      w.image _, ⟨(hP.image_mem_faces_iff w).2 hw, Finset.image_subset_image hew,
        by rw [Finset.card_image_of_injective _ hi, hwc]⟩, fun y hy => ?_⟩
    obtain ⟨hy, hey, hyc⟩ := hy
    rw [hP] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [huniq z ⟨hz, (Finset.image_subset_image_iff hi).1 hey,
      by rwa [Finset.card_image_of_injective _ hi] at hyc⟩]
  obtain ⟨v, hv⟩ := (P.isRelLowerSet_faces he).1
  exact (Set.eq_empty_iff_forall_notMem.1 hempty) _ (mem_space_iff.2 ⟨_, hmem,
    subset_convexHull ℝ _ (Finset.mem_image_of_mem _ hv)⟩)

/-- A complex whose polyhedron is a disc is a combinatorial ball. -/
theorem isCombinatorialBall_of_isPLCell {n : ℕ} {B : Set (V → ℝ)}
    (h : IsPLCell n (standardRealization R).space B) :
    (standardRealization R).IsCombinatorialBall (n + 1) := by
  classical
  obtain ⟨j, p, hj, hp, -⟩ := h.exists_chart
  obtain ⟨i, hi, -⟩ := Canon.ShadowRow.isPLCell_faceComplex n
  exact isCombinatorialBall_of_bijOn (finite_standard R) finite_faceComplex (hi.comp hp)
    (isCombinatorialBall_faceComplex _ (card_verts (n + 1)))

/-- **Two discs glued along their boundaries form a sphere.** -/
theorem isCombinatorialSphere_union (hR : R.faces = P.faces ∪ Q.faces)
    (hC : C.faces = P.faces ∩ Q.faces) (hP : (standardRealization P).IsCombinatorialBall 2)
    (hQ : (standardRealization Q).IsCombinatorialBall 2)
    (hPC : ((standardRealization P).boundary 2).space = (standardRealization C).space)
    (hQC : ((standardRealization Q).boundary 2).space = (standardRealization C).space) :
    (standardRealization R).IsCombinatorialSphere 2 := by
  have hA := Canon.ShadowRow.isPLCell_of_isCombinatorialBall (n := 1) (finite_standard P) hP
  have hB := Canon.ShadowRow.isPLCell_of_isCombinatorialBall (n := 1) (finite_standard Q) hQ
  rw [hPC] at hA
  rw [hQC] at hB
  obtain ⟨φ, hφ⟩ := hA.exists_bijOn_plSphere_union hB (space_standard_inter hC).ge
  rw [← space_standard_union hR] at hφ
  exact isCombinatorialSphere_of_plSphere (finite_standard R) hφ

/-- **Two discs glued along an arc of their boundaries form a disc.** -/
theorem isCombinatorialBall_union (hR : R.faces = P.faces ∪ Q.faces)
    (hC : C.faces = P.faces ∩ Q.faces) (hP : (standardRealization P).IsCombinatorialBall 2)
    (hQ : (standardRealization Q).IsCombinatorialBall 2)
    (hPC : (standardRealization C).space ⊆ ((standardRealization P).boundary 2).space)
    (hQC : ((standardRealization Q).boundary 2).space =
      (standardRealization C).space ∪ (standardRealization D).space)
    {Z : Set (V → ℝ)} (hCarc : IsPLCell 0 (standardRealization C).space Z)
    (hDarc : IsPLCell 0 (standardRealization D).space Z)
    (hCD : (standardRealization C).space ∩ (standardRealization D).space = Z) :
    (standardRealization R).IsCombinatorialBall 2 := by
  have hA := Canon.ShadowRow.isPLCell_of_isCombinatorialBall (n := 1) (finite_standard P) hP
  have hB := Canon.ShadowRow.isPLCell_of_isCombinatorialBall (n := 1) (finite_standard Q) hQ
  rw [hQC] at hB
  obtain ⟨B, hB'⟩ := (exists_isPLCell_union_iff (m := 0)
    ⟨_, finite_standard P, rfl⟩ hB hCarc hDarc hCD (space_standard_inter hC).symm
    (hPC.trans hA.subset_plBoundary)).1 ⟨_, hA⟩
  rw [← space_standard_union hR] at hB'
  exact isCombinatorialBall_of_isPLCell hB'

section Image

variable {U : Type*} [Fintype U] [DecidableEq U] {A : PreAbstractSimplicialComplex U}

/-- Reading coordinates through an injective map of vertices carries the polyhedron of the image
of a complex onto that of the complex. -/
theorem isPiecewiseAffineBijOn_comp {f : U → V} (hf : Function.Injective f)
    (hP : P.faces = (fun u => u.image f) '' A.faces) :
    IsPiecewiseAffineBijOn (fun x : V → ℝ => x ∘ f) (standardRealization P).space
      (standardRealization A).space := by
  let g : (V → ℝ) →ᴬ[ℝ] (U → ℝ) := (ContinuousLinearMap.pi fun u : U =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) (f u)).toContinuousAffineMap
  refine IsPiecewiseAffineBijOn.of_affine g ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [(isBasisRealization_standard P).mem_space_iff, hP] at hx
    obtain ⟨_, ⟨u, hu, rfl⟩, hnn, hsum, hout⟩ := hx
    rw [(isBasisRealization_standard A).mem_space_iff]
    refine ⟨u, hu, fun i => hnn (f i), ?_, fun i hi => hout _ fun h => hi ?_⟩
    · rwa [Finset.sum_image hf.injOn] at hsum
    · obtain ⟨j, hj, he⟩ := Finset.mem_image.1 h
      exact hf he ▸ hj
  · intro x hx y hy he
    rw [(isBasisRealization_standard P).mem_space_iff, hP] at hx hy
    obtain ⟨_, ⟨u, -, rfl⟩, -, -, hout⟩ := hx
    obtain ⟨_, ⟨u', -, rfl⟩, -, -, hout'⟩ := hy
    funext v
    by_cases hv : v ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hv
      exact congrFun he i
    · rw [hout v fun h => hv ?_, hout' v fun h => hv ?_]
      all_goals
        obtain ⟨j, -, he⟩ := Finset.mem_image.1 h
        exact ⟨j, he⟩
  · intro y hy
    rw [(isBasisRealization_standard A).mem_space_iff] at hy
    obtain ⟨u, hu, hnn, hsum, hout⟩ := hy
    refine ⟨Function.extend f y (0 : V → ℝ), ?_, funext fun i => hf.extend_apply y (0 : V → ℝ) i⟩
    rw [(isBasisRealization_standard P).mem_space_iff, hP]
    refine ⟨u.image f, ⟨u, hu, rfl⟩, fun v => ?_, ?_, fun v hv => ?_⟩
    · by_cases h : ∃ i, f i = v
      · obtain ⟨i, rfl⟩ := h
        rw [hf.extend_apply]
        exact hnn i
      · rw [Function.extend_apply' (g := y) (e' := (0 : V → ℝ)) v h]
        exact le_rfl
    · rw [Finset.sum_image hf.injOn]
      simpa only [hf.extend_apply] using hsum
    · by_cases h : ∃ i, f i = v
      · obtain ⟨i, rfl⟩ := h
        rw [hf.extend_apply]
        exact hout i fun hi => hv (Finset.mem_image_of_mem f hi)
      · rw [Function.extend_apply' (g := y) (e' := (0 : V → ℝ)) v h]
        rfl

/-- An injective map of vertices carries spheres to spheres and balls to balls. -/
theorem isCombinatorialSphere_and_ball_image {f : U → V} (hf : Function.Injective f)
    (hP : P.faces = (fun u => u.image f) '' A.faces) {n : ℕ} :
    ((standardRealization A).IsCombinatorialSphere n →
        (standardRealization P).IsCombinatorialSphere n) ∧
      ((standardRealization A).IsCombinatorialBall n →
        (standardRealization P).IsCombinatorialBall n) :=
  ⟨isCombinatorialSphere_of_bijOn (finite_standard P) (finite_standard A)
      (isPiecewiseAffineBijOn_comp hf hP),
    isCombinatorialBall_of_bijOn (finite_standard P) (finite_standard A)
      (isPiecewiseAffineBijOn_comp hf hP)⟩

end Image

end ShortProofs.TuraevViroExtended
