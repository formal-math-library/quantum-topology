/-
A flat triangle in a slab of four-space, for the tests of gleams.
-/
import Canon.Lemmas.SimplicialComplex.LinearBijOn
import Canon.Lemmas.SimplicialComplex.TriangleDisc
import Canon.Lemmas.Topology.PiecewiseLinear.OctahedronShadow
import Canon.Lemmas.Topology.PiecewiseLinear.SignedVolumeLaws
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Boundary
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Positive
import Canon.Topology.PiecewiseLinear.Shadow.Embedding

/-!
# The flat triangle in a slab of four-space

The triangle `y₀ + y₁ + y₂ = 1`, `y ≥ 0` of `ℝ³` mapped by `y ↦ (y₀, y₁, 0, 0)` into the slab
`x 3 = 0` of the box `[-2, 2]⁴`.

* `Geometry.SimplicialComplex.GleamModel.twoBelow`, `planesAndPoints`: half planes on the two
  sides of a plane.
* `Geometry.SimplicialComplex.GleamModel.isPositiveCube_translate`: translations are positive.
-/

noncomputable section

namespace Geometry.SimplicialComplex.GleamModel

open Set Topology Filter Function OctahedronShadow SpineModel Orientation
open scoped Classical

/-- The coordinates of a finitely supported function. -/
def coords : (Fin (2 + 1) →₀ ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
  Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin 3)

/-- The triangle spanned by the unit vectors. -/
def triangle : SimplicialComplex ℝ (Fin 3 → ℝ) :=
  (stdSimplex 2).imageOfInjOn coords.toLinearMap coords.injective.injOn

/-- Its map to four-space. -/
def sheet : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  LinearMap.pi ![LinearMap.proj 0, LinearMap.proj 1, 0, 0]

/-- The part of the hyperplane `x 3 = 0` in the box. -/
def slab : Set (Fin 4 → ℝ) :=
  {z | z 3 = 0} ∩ box

/-- The open triangle in four-space. -/
def openSheet : Set (Fin 4 → ℝ) :=
  sheet '' (triangle.space \ (triangle.boundary 2).space)

/-- The centre of the triangle. -/
def centre : Fin 3 → ℝ :=
  fun _ => 1 / 3

/-- The plane `z 2 = 0` of the hyperplane `z 3 = 0` with one half plane above it and two below. -/
def twoBelow : Set (Fin 4 → ℝ) :=
  {z | z 3 = 0 ∧ (z 2 = 0 ∨ z 1 = 0 ∨ (z 2 < 0 ∧ z 1 = z 2))}

/-- The plane `z 2 = 0` of the hyperplane `z 3 = 0` with one half plane on each side, and two
points far from the origin. -/
def planesAndPoints : Set (Fin 4 → ℝ) :=
  {z | z 3 = 0 ∧ (z 2 = 0 ∨ z 1 = 0)} ∪ {![0, 5, 5, 0], ![0, 5, -5, 0]}

/-- Half of a coordinate plane meets a cube about the origin in a connected set. -/
theorem isPreconnected_wing {δ σ : ℝ} {S : Set (Fin 4 → ℝ)}
    (h : ∀ q, q ∈ S ↔ ‖q‖ ≤ δ ∧ (q 3 = 0 ∧ q 1 = 0) ∧ 0 < σ * q 2) : IsPreconnected S := by
  refine Convex.isPreconnected fun x hx y hy a b ha hb hab => (h _).2 ?_
  obtain ⟨xn, ⟨x3, x1⟩, x2⟩ := (h x).1 hx
  obtain ⟨yn, ⟨y3, y1⟩, y2⟩ := (h y).1 hy
  refine ⟨?_, ⟨by simp [x3, y3], by simp [x1, y1]⟩, ?_⟩
  · simpa [mem_closedBall_zero_iff] using convex_closedBall (0 : Fin 4 → ℝ) δ
      (mem_closedBall_zero_iff.2 xn) (mem_closedBall_zero_iff.2 yn) ha hb hab
  · have e : σ * (a • x + b • y) 2 = a • (σ * x 2) + b • (σ * y 2) := by simp; ring
    rw [e]
    exact convex_Ioi (0 : ℝ) x2 y2 ha hb hab

theorem sheet_apply (y : Fin 3 → ℝ) : sheet y = ![y 0, y 1, 0, 0] := by
  ext l; fin_cases l <;> simp [sheet]

theorem mem_triangle {y : Fin 3 → ℝ} :
    y ∈ triangle.space ↔ (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 := by
  rw [triangle, space_imageOfInjOn]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact sum_eq_one_of_mem_space_onFinsupp hz
  · rintro ⟨h0, h1⟩
    refine ⟨coords.symm y, ?_, by simp⟩
    refine (mem_space_onFinsupp _ _).2 ⟨Finset.univ, Finset.univ_nonempty, ?_, ?_, ?_⟩
    · intro i; simpa [coords] using h0 i
    · simpa [coords] using h1
    · intro i hi; exact absurd (Finset.mem_univ i) hi

theorem abs_le_one {y : Fin 3 → ℝ} (hy : y ∈ triangle.space) (i : Fin 3) : |y i| ≤ 1 := by
  obtain ⟨h0, h1⟩ := mem_triangle.1 hy
  rw [abs_of_nonneg (h0 i), ← h1]
  exact Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)

theorem injOn_sheet : InjOn sheet triangle.space := fun x hx y hy h => by
  rw [sheet_apply, sheet_apply] at h
  have e0 : x 0 = y 0 := by simpa using congrFun h 0
  have e1 : x 1 = y 1 := by simpa using congrFun h 1
  have hx1 := (mem_triangle.1 hx).2
  have hy1 := (mem_triangle.1 hy).2
  rw [Fin.sum_univ_three] at hx1 hy1
  ext l
  fin_cases l
  · exact e0
  · exact e1
  · simp only [Fin.reduceFinMk]; linarith

/-- The triangle is a combinatorial surface with boundary. -/
theorem isCombinatorialManifoldWithBoundary_triangle :
    triangle.IsCombinatorialManifoldWithBoundary 2 :=
  isCombinatorialManifoldWithBoundary_stdSimplex_two.imageOfInjOn _ coords.injective

theorem isPLMap_sheet : triangle.IsPLMap fun y => sheet y :=
  isPLMap_of_linear isCombinatorialManifoldWithBoundary_triangle.1 sheet fun _ => rfl

/-- The points of the boundary have a coordinate zero. -/
theorem exists_eq_zero_of_mem_boundary {y : Fin 3 → ℝ} (hy : y ∈ (triangle.boundary 2).space) :
    ∃ k, y k = 0 := by
  obtain ⟨t, ⟨-, u, hu, htu, hcard, -⟩, hyt⟩ := mem_space_iff.1 hy
  obtain ⟨_, ⟨a, -, rfl⟩, rfl⟩ := hu
  obtain ⟨k, hk⟩ : ∃ k, k ∉ a := by
    by_contra! h
    obtain rfl : a = Finset.univ := Finset.eq_univ_iff_forall.2 h
    change Finset.card (Finset.image _ (Finset.image _ _)) = 2 at hcard
    rw [Finset.card_image_of_injective _ (show Injective ⇑coords.toLinearMap from coords.injective),
      Finset.card_image_of_injective _ (Finsupp.single_left_injective one_ne_zero)] at hcard
    simp at hcard
  refine ⟨k, convexHull_min (t := {z : Fin 3 → ℝ | z k = 0}) ?_
    ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).ker.convex) hyt⟩
  intro z hz
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (Finset.coe_subset.2 htu hz)
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hw
  show coords (Finsupp.single j 1) k = 0
  simp [coords, Finsupp.single_apply, show j ≠ k from fun h => hk (h ▸ hj)]

theorem centre_mem : centre ∈ triangle.space \ (triangle.boundary 2).space := by
  refine ⟨mem_triangle.2 ⟨fun _ => by norm_num [centre], by norm_num [centre]⟩, fun h => ?_⟩
  obtain ⟨k, hk⟩ := exists_eq_zero_of_mem_boundary h
  norm_num [centre] at hk

/-- The boundary is not empty. -/
theorem boundary_nonempty : (triangle.boundary 2).space.Nonempty := by
  let img : Finset (Fin 3) → Finset (Fin 3 → ℝ) :=
    fun a => (a.image fun k => Finsupp.single k (1 : ℝ)).image coords.toLinearMap
  have hmem : ∀ a : Finset (Fin 3), a.Nonempty → img a ∈ triangle.faces := fun a ha =>
    ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  have hcard : ∀ a : Finset (Fin 3), (img a).card = a.card := fun a => by
    show Finset.card (Finset.image _ (Finset.image _ _)) = _
    rw [Finset.card_image_of_injective _ (show Injective ⇑coords.toLinearMap from coords.injective),
      Finset.card_image_of_injective _ (Finsupp.single_left_injective one_ne_zero)]
  have hmono : ∀ a b : Finset (Fin 3), a ⊆ b → img a ⊆ img b := fun a b h =>
    Finset.image_subset_image (Finset.image_subset_image h)
  refine ⟨coords (Finsupp.single 0 1), mem_space_iff.2 ⟨img {0}, ⟨hmem _ (by simp),
    img {0, 1}, hmem _ (by simp), hmono _ _ (by simp), by rw [hcard]; rfl,
    img Finset.univ, ⟨hmem _ Finset.univ_nonempty, hmono _ _ (Finset.subset_univ _),
      by rw [hcard]; rfl⟩, ?_⟩, subset_convexHull ℝ _ (by simp [img])⟩⟩
  rintro w ⟨⟨_, ⟨a, -, rfl⟩, rfl⟩, -, hw⟩
  have ha : a = Finset.univ := Finset.eq_univ_of_card a (by
    rw [← hcard]; exact hw)
  subst ha
  rfl

/-- A polyhedron with finitely many simplices has finitely many components. -/
theorem finite_components {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) :
    {C | ∃ y ∈ K.space, C = connectedComponentIn K.space y}.Finite := by
  refine (hK.biUnion fun s _ => s.finite_toSet.image (connectedComponentIn K.space)).subset ?_
  rintro C ⟨y, hy, rfl⟩
  obtain ⟨s, hs, hys⟩ := mem_space_iff.1 hy
  obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
  refine mem_biUnion hs ⟨v, hv, connectedComponentIn_eq ?_⟩
  exact (convex_convexHull ℝ (s : Set E)).isPreconnected.subset_connectedComponentIn
    (subset_convexHull ℝ _ hv) (K.convexHull_subset_space hs) hys

/-- The box is the space of a finite complex. -/
theorem exists_space_eq_box :
    ∃ W : SimplicialComplex ℝ (Fin 4 → ℝ), W.faces.Finite ∧ W.space = box := by
  obtain ⟨T, hTf, hT, -⟩ := exists_space_eq_Icc (fun _ : Fin 4 => (-2 : ℝ)) (fun _ => 2)
    (L := ∅) finite_empty
  exact ⟨T, hTf, hT⟩

theorem sheet_add_mem_box {y : Fin 3 → ℝ} (hy : y ∈ triangle.space) {p : Fin 4 → ℝ}
    (hp : p ∈ Icc (-1) 1) : sheet y + p ∈ box := by
  refine mem_box.2 fun l => (abs_add_le _ _).trans ?_
  have h1 : |p l| ≤ 1 := abs_le.2 ⟨hp.1 l, hp.2 l⟩
  have h0 : |sheet y l| ≤ 1 := by
    rw [sheet_apply]
    fin_cases l
    · simpa using abs_le_one hy 0
    · simpa using abs_le_one hy 1
    all_goals simp
  linarith

/-- The translated cube at a point of the sheet covers the sheet. -/
theorem sheet_sub_mem_cube {x y : Fin 3 → ℝ} (hx : x ∈ triangle.space) (hy : y ∈ triangle.space)
    {t : ℝ} (ht : |t| ≤ 1) : sheet y - sheet x + Pi.single 2 t ∈ Icc (-1 : Fin 4 → ℝ) 1 := by
  have h : ∀ i, |y i - x i| ≤ 1 := fun i => by
    have := (mem_triangle.1 hx).1 i; have := (mem_triangle.1 hy).1 i
    have := abs_le.1 (abs_le_one hx i); have := abs_le.1 (abs_le_one hy i)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [mem_Icc, Pi.le_def, Pi.le_def, ← forall_and]
  intro l
  refine abs_le.1 ?_
  rw [sheet_apply, sheet_apply]
  fin_cases l
  · simpa using h 0
  · simpa using h 1
  · simpa using ht
  · simp

/-- A translated cube in a finite complex of `ℝⁿ` is positive. -/
theorem isPositiveCube_translate {n : ℕ} (K : SimplicialComplex ℝ (Fin n → ℝ))
    (hK : K.faces.Finite) (x : Fin n → ℝ) (h : (fun p => x + p) '' Icc (-1) 1 ⊆ K.space) :
    (euclideanOrientation K).IsPositiveCube fun p => x + p :=
  isPositiveCube_of_rowsDet hK (isPLEmbeddingOn_translate x) h zero_le_one fun p => by
    simpa using rowsDet_homothety x 1 p

end Geometry.SimplicialComplex.GleamModel
