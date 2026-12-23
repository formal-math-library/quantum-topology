/-
The coordinate triangle in Euclidean three-space: manifold, orientation and boundary.
-/
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Boundary
import Canon.Lemmas.SimplicialComplex.TriangleDisc
import Canon.Lemmas.SimplicialComplex.ImageOrientation
import Canon.Lemmas.Topology.PiecewiseLinear.StandardSimplex

/-!
# The coordinate triangle

The triangle spanned by the unit vectors of `ℝ³` with its euclidean norm, with all its faces. It
is a combinatorial surface with boundary, oriented by the order of the coordinates, and its
boundary is the image of the boundary of the standard triangle.

* `Geometry.SimplicialComplex.CoordinateTriangle.complex`
* `isCombinatorialManifoldWithBoundary_complex`, `orientation`, `boundary_space`
-/

open Set

noncomputable section

namespace Geometry.SimplicialComplex.CoordinateTriangle

open scoped Classical

/-- The coordinates of a finitely supported function on `Fin 3`, as a euclidean vector. -/
def toEuclid : (Fin (2 + 1) →₀ ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin 3)).trans (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm

/-- The coordinates of `toEuclid`. -/
theorem toEuclid_apply (y : Fin (2 + 1) →₀ ℝ) (k : Fin 3) : toEuclid y k = y k := rfl

/-- The unit vector of a coordinate. -/
def vertex (k : Fin 3) : EuclideanSpace ℝ (Fin 3) := toEuclid (Finsupp.single k 1)

/-- Different coordinates have different unit vectors. -/
theorem vertex_injective : Function.Injective vertex :=
  toEuclid.injective.comp (Finsupp.single_left_injective one_ne_zero)

/-- The triangle. -/
def complex : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)) :=
  (stdSimplex 2).imageOfInjOn toEuclid.toLinearMap toEuclid.injective.injOn

/-- The faces are the nonempty sets of unit vectors. -/
theorem mem_faces (s : Finset (EuclideanSpace ℝ (Fin 3))) :
    s ∈ complex.faces ↔ ∃ u : Finset (Fin 3), u.Nonempty ∧ s = u.image vertex := by
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨u, hu, ?_⟩
    show Finset.image _ (Finset.image _ u) = _
    rw [Finset.image_image]
    rfl
  · rintro ⟨u, hu, rfl⟩
    refine ⟨_, ⟨u, hu, rfl⟩, ?_⟩
    show Finset.image _ (Finset.image _ u) = _
    rw [Finset.image_image]
    rfl

/-- The triangle is a combinatorial surface with boundary. -/
theorem isCombinatorialManifoldWithBoundary_complex :
    complex.IsCombinatorialManifoldWithBoundary 2 :=
  isCombinatorialManifoldWithBoundary_stdSimplex_two.imageOfInjOn _ toEuclid.injective

/-- The matrix of a listing relative to the unit vectors. -/
def incidence (f : Fin (2 + 1) → EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j => if f j = vertex i then 1 else 0

/-- The vertices of a listing of the triangle are the unit vectors, permuted. -/
theorem exists_perm_of_isOrderedFace {f : Fin (2 + 1) → EuclideanSpace ℝ (Fin 3)}
    (hf : complex.IsOrderedFace f) : ∃ π : Equiv.Perm (Fin 3), f = vertex ∘ π := by
  obtain ⟨u, -, hu⟩ := (mem_faces _).1 hf.2
  have h : ∀ j, ∃ i, vertex i = f j := fun j => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (hu ▸ Finset.mem_image_of_mem f (Finset.mem_univ j))
    exact ⟨i, hi⟩
  choose p hp using h
  have hinj : Function.Injective p := fun j j' hjj' =>
    hf.1 ((hp j).symm.trans ((congrArg vertex hjj').trans (hp j')))
  exact ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.1 hinj), funext fun j => (hp j).symm⟩

/-- Every permutation of the unit vectors lists the triangle. -/
theorem isOrderedFace_vertex (π : Equiv.Perm (Fin 3)) : complex.IsOrderedFace (vertex ∘ π) := by
  refine ⟨vertex_injective.comp π.injective, (mem_faces _).2
    ⟨Finset.univ, Finset.univ_nonempty, ?_⟩⟩
  rw [← Finset.image_image, Finset.image_univ_equiv]

/-- The determinant of the incidence matrix of permuted unit vectors is the sign. -/
theorem det_incidence (π : Equiv.Perm (Fin 3)) :
    (incidence (vertex ∘ π)).det = (Equiv.Perm.sign π : ℤ) := by
  have h : incidence (vertex ∘ π) = (1 : Matrix (Fin 3) (Fin 3) ℤ).submatrix id π := by
    ext i j
    simp [incidence, vertex_injective.eq_iff, Matrix.one_apply, eq_comm]
  rw [h, Matrix.det_permute', Matrix.det_one, mul_one]
  rfl

/-- The orientation in which the unit vectors are listed positively in their order. -/
def orientation : complex.Orientation 2 where
  toFun f := if complex.IsOrderedFace f then (incidence f).det else 0
  toFun_eq_zero f hf := if_neg hf
  toFun_eq_one_or f hf := by
    obtain ⟨π, rfl⟩ := exists_perm_of_isOrderedFace hf
    rw [if_pos hf, det_incidence]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  toFun_comp_perm f σ := by
    by_cases hf : complex.IsOrderedFace f
    · obtain ⟨π, rfl⟩ := exists_perm_of_isOrderedFace hf
      rw [if_pos hf, show (vertex ∘ π) ∘ σ = vertex ∘ ⇑(π * σ) from rfl,
        if_pos (isOrderedFace_vertex _), det_incidence, det_incidence, map_mul, Units.val_mul,
        mul_comm]
    · rw [if_neg hf, if_neg, mul_zero]
      intro h
      obtain ⟨π, hπ⟩ := exists_perm_of_isOrderedFace h
      refine hf ?_
      have : f = vertex ∘ ⇑(π * σ⁻¹) := by
        funext j
        have := congrFun hπ (σ⁻¹ j)
        simpa using this
      exact this ▸ isOrderedFace_vertex _
  opposite a b g hab _ ha hb := by
    obtain ⟨π, hπ⟩ := exists_perm_of_isOrderedFace ha
    obtain ⟨π', hπ'⟩ := exists_perm_of_isOrderedFace hb
    have hs : ∀ j : Fin 2, π j.succ = π' j.succ := fun j =>
      vertex_injective ((congrFun hπ j.succ).symm.trans (congrFun hπ' j.succ))
    have h0 : π'.symm (π 0) = 0 := by
      rcases Fin.eq_zero_or_eq_succ (π'.symm (π 0)) with h | ⟨j, hj⟩
      · exact h
      · have h1 : π 0 = π j.succ := by rw [hs, ← hj, π'.apply_symm_apply]
        exact absurd (π.injective h1) (Fin.succ_ne_zero j).symm
    have h3 := congrArg π' h0
    rw [π'.apply_symm_apply] at h3
    exact absurd ((congrFun hπ 0).trans
      ((congrArg vertex h3).trans (congrFun hπ' 0).symm)) hab

/-- The unit vectors in their order, or cyclically moved on, are listed positively. -/
theorem orientation_vertex (k : Fin 3) :
    orientation.toFun ![vertex (k + 2), vertex k, vertex (k + 1)] = 1 := by
  have e : (![vertex (k + 2), vertex k, vertex (k + 1)] : Fin (2 + 1) → _) =
      vertex ∘ ⇑(Equiv.addRight (k + 2)) := by
    funext i
    fin_cases i <;> simp [add_comm, add_left_comm, add_assoc]
  rw [e]
  show (if complex.IsOrderedFace _ then _ else _) = (1 : ℤ)
  rw [if_pos (isOrderedFace_vertex _), det_incidence]
  fin_cases k <;> decide

/-- Two unit vectors span an edge of the boundary. -/
theorem edge_mem_boundary {u : Finset (Fin 3)} (hu : u.card = 2) :
    u.image vertex ∈ (complex.boundary 2).faces := by
  have hne : u.Nonempty := Finset.card_pos.1 (by omega)
  have hf : u.image vertex ∈ complex.faces := (mem_faces _).2 ⟨u, hne, rfl⟩
  refine ⟨hf, _, hf, subset_rfl, by rw [Finset.card_image_of_injective _ vertex_injective, hu],
    Finset.univ.image vertex, ⟨(mem_faces _).2 ⟨_, Finset.univ_nonempty, rfl⟩,
      Finset.image_subset_image (Finset.subset_univ _),
      by rw [Finset.card_image_of_injective _ vertex_injective]; simp⟩, ?_⟩
  rintro w ⟨hw, -, hwc⟩
  obtain ⟨v, -, rfl⟩ := (mem_faces _).1 hw
  rw [Finset.card_image_of_injective _ vertex_injective] at hwc
  rw [Finset.eq_univ_of_card v (by simpa using hwc)]

/-- The points of the boundary are the images of those of the standard circle. -/
theorem boundary_space :
    (complex.boundary 2).space = toEuclid '' (stdSimplexBoundary 2).space := by
  ext x
  constructor
  · intro hx
    obtain ⟨t, ⟨-, w, hw, htw, hwc, -⟩, hxt⟩ := mem_space_iff.1 hx
    obtain ⟨u, hu, rfl⟩ := (mem_faces _).1 hw
    have hx' : x ∈ convexHull ℝ ((u.image vertex : Finset _) : Set (EuclideanSpace ℝ (Fin 3))) :=
      convexHull_mono (Finset.coe_subset.2 htw) hxt
    rw [Finset.coe_image, show vertex = toEuclid.toLinearMap ∘ fun k => Finsupp.single k (1 : ℝ)
      from rfl, Set.image_comp, ← LinearMap.image_convexHull] at hx'
    obtain ⟨y, hy, rfl⟩ := hx'
    refine ⟨y, mem_space_iff.2 ⟨u.image fun k => Finsupp.single k 1, ⟨u, ⟨hu, ?_⟩, rfl⟩, ?_⟩, rfl⟩
    · rintro rfl
      rw [Finset.card_image_of_injective _ vertex_injective] at hwc
      simp at hwc
    · rw [Finset.coe_image]; exact hy
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨s, ⟨u, ⟨hu, hu'⟩, rfl⟩, hys⟩ := mem_space_iff.1 hy
    obtain ⟨m, hm⟩ : ∃ m, m ∉ u := by
      by_contra h
      push Not at h
      exact hu' (Finset.eq_univ_of_forall h)
    refine mem_space_iff.2 ⟨_, edge_mem_boundary (u := Finset.univ.erase m) (by simp), ?_⟩
    rw [Finset.coe_image, show vertex = toEuclid.toLinearMap ∘ fun k => Finsupp.single k (1 : ℝ)
      from rfl, Set.image_comp, ← LinearMap.image_convexHull]
    refine ⟨y, convexHull_mono ?_ hys, rfl⟩
    intro z hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
    exact ⟨k, Finset.mem_erase.2 ⟨fun h => hm (h ▸ hk), Finset.mem_univ k⟩, rfl⟩

/-- The boundary lies in the triangle. -/
theorem toEuclid_mem_space (y : Fin (2 + 1) →₀ ℝ) (hy : y ∈ (stdSimplexBoundary 2).space) :
    toEuclid y ∈ complex.space := by
  obtain ⟨t, ht, hxt⟩ := mem_space_iff.1 (boundary_space.ge (mem_image_of_mem toEuclid hy))
  exact mem_space_iff.2 ⟨t, ht.1, hxt⟩

/-- The triangle has only one face of three vertices. -/
theorem eq_of_card_three {s t : Finset (EuclideanSpace ℝ (Fin 3))} (hs : s ∈ complex.faces)
    (hs' : s.card = 3) (ht : t ∈ complex.faces) (ht' : t.card = 3) : s = t := by
  obtain ⟨u, -, rfl⟩ := (mem_faces _).1 hs
  obtain ⟨v, -, rfl⟩ := (mem_faces _).1 ht
  rw [Finset.card_image_of_injective _ vertex_injective] at hs' ht'
  rw [Finset.eq_univ_of_card u (by simpa using hs'), Finset.eq_univ_of_card v (by simpa using ht')]

end Geometry.SimplicialComplex.CoordinateTriangle

end
