/-
The boundary of the unit tetrahedron as a sphere in four-space, with a line field across it.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.CoordinateSurface
import Canon.Lemmas.Topology.PiecewiseLinear.CubeEmbedding
import Canon.Lemmas.Topology.PiecewiseLinear.SquareKinds
import Canon.Topology.PiecewiseLinear.Shadow.Gleam

/-!
# The boundary of the tetrahedron in four-space

The points of `ℝ⁴` with nonnegative coordinates of sum `1`, one of which vanishes, form a sphere
in the hyperplane `∑ x = 1` of the box `[-2, 2]⁴`.  Near a point with a large coordinate `k` the
other three, taken up to their minimum, and the sum are a chart in which it is a plane.

* `Geometry.SimplicialComplex.TetrahedralSphere.isFlat`: it is flat in the box.
* `Geometry.SimplicialComplex.TetrahedralSphere.regionAt_sphere`: it is one region.
* `Geometry.SimplicialComplex.TetrahedralSphere.lineField`: the line across it along
  `(1, 1, 1, 1)`, which has no singular point.
-/

noncomputable section

namespace Geometry.SimplicialComplex.TetrahedralSphere

open Set Topology Filter CoordinateSurface SpineModel

/-- The sphere. -/
def sphere : SimplicialComplex ℝ (Fin 4 → ℝ) :=
  realised tetraFaces

/-- The box round it. -/
def box : Set (Fin 4 → ℝ) :=
  Icc (fun _ => -2) fun _ => 2

/-- The size of the charts. -/
def size : ℝ :=
  1 / 64

theorem exists_big {x : Fin 4 → ℝ} (hx : x ∈ sphere.space) : ∃ k, 1 / 4 ≤ x k := by
  by_contra! h
  obtain ⟨-, h1, -⟩ := mem_space_tetra.1 hx
  rw [Fin.sum_univ_four] at h1
  linarith [h 0, h 1, h 2, h 3]

/-- The coordinate `k.succAbove m` before the shift, at the position `q`. -/
def side (x : Fin 4 → ℝ) (k : Fin 4) (m : Fin 3) : (Fin 4 → ℝ) →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ _ (x (k.succAbove m)) +
    (size • ![(LinearMap.proj 0 : (Fin 4 → ℝ) →ₗ[ℝ] ℝ), LinearMap.proj 1, 0] m).toAffineMap

theorem side_apply (x : Fin 4 → ℝ) (k : Fin 4) (m : Fin 3) (q : Fin 4 → ℝ) :
    side x k m q = x (k.succAbove m) + size * ![q 0, q 1, 0] m := by
  fin_cases m <;> simp [side]

/-- The least of the three. -/
def least (x : Fin 4 → ℝ) (k : Fin 4) (q : Fin 4 → ℝ) : ℝ :=
  min (side x k 0 q) (min (side x k 1 q) (side x k 2 q))

/-- The chart at `x`: the three coordinates shifted to have the least one `size * q 2`, and all
moved along `(1, 1, 1, 1)` by `size * q 3`. -/
def chart (x : Fin 4 → ℝ) (k : Fin 4) (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  k.insertNth (1 - ∑ m, (side x k m q - least x k q + size * q 2) + size * q 3)
    fun m => side x k m q - least x k q + size * q 2 + size * q 3

theorem chart_succAbove (x : Fin 4 → ℝ) (k : Fin 4) (q : Fin 4 → ℝ) (m : Fin 3) :
    chart x k q (k.succAbove m) = side x k m q - least x k q + size * q 2 + size * q 3 := by
  rw [chart, Fin.insertNth_apply_succAbove]

theorem chart_same (x : Fin 4 → ℝ) (k : Fin 4) (q : Fin 4 → ℝ) :
    chart x k q k = 1 - ∑ m, (side x k m q - least x k q + size * q 2) + size * q 3 := by
  rw [chart, Fin.insertNth_apply_same]

theorem sum_chart (x : Fin 4 → ℝ) (k : Fin 4) (q : Fin 4 → ℝ) :
    ∑ i, chart x k q i = 1 + 4 * (size * q 3) := by
  rw [Fin.sum_univ_succAbove _ k, chart_same]
  simp only [chart_succAbove, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem injective_chart (x : Fin 4 → ℝ) (k : Fin 4) : Function.Injective (chart x k) := by
  intro p q h
  have hs : (size : ℝ) ≠ 0 := by norm_num [size]
  have e3 : p 3 = q 3 := by
    have := congrArg (fun z : Fin 4 → ℝ => ∑ i, z i) h
    simp only [sum_chart] at this
    exact mul_left_cancel₀ hs (by linarith)
  have hd : ∀ m, side x k m p - least x k p + size * p 2 =
      side x k m q - least x k q + size * q 2 := fun m => by
    have := congrFun h (k.succAbove m)
    rw [chart_succAbove, chart_succAbove, e3] at this
    linarith
  have d0 := hd 0; have d1 := hd 1; have d2 := hd 2
  have f2 : side x k 2 p = side x k 2 q := by simp [side_apply]
  simp only [side_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at d0 d1 d2 f2
  have e0 : p 0 = q 0 := mul_left_cancel₀ hs (by linarith)
  have e1 : p 1 = q 1 := mul_left_cancel₀ hs (by linarith)
  have hl : least x k p = least x k q := by simp [least, side_apply, e0, e1]
  have e2 : p 2 = q 2 := mul_left_cancel₀ hs (by linarith)
  ext l
  fin_cases l <;> assumption

theorem abs_le_of_mem {p : Fin 4 → ℝ} (hp : p ∈ Icc (-1) 1) (l : Fin 4) : |size * p l| ≤ size := by
  have h1 := abs_le.2 ⟨hp.1 l, hp.2 l⟩
  simp only [Pi.one_apply] at h1
  rw [abs_mul, abs_of_pos (show (0 : ℝ) < size by norm_num [size])]
  exact mul_le_of_le_one_right (by norm_num [size]) h1

/-- The three shifted coordinates are near those of `x`, and the least is near `0`. -/
theorem near {x : Fin 4 → ℝ} (hx : x ∈ sphere.space) {k : Fin 4} (hk : 1 / 4 ≤ x k)
    {p : Fin 4 → ℝ} (hp : p ∈ Icc (-1) 1) :
    |least x k p| ≤ size ∧ ∀ m, |side x k m p - x (k.succAbove m)| ≤ size := by
  have hside : ∀ m, |side x k m p - x (k.succAbove m)| ≤ size := fun m => by
    rw [side_apply, add_sub_cancel_left]
    fin_cases m
    · simpa using abs_le_of_mem hp 0
    · simpa using abs_le_of_mem hp 1
    · simp [size]
  refine ⟨?_, hside⟩
  obtain ⟨h0, -, i, hi⟩ := mem_space_tetra.1 hx
  obtain ⟨m₀, rfl⟩ := Fin.exists_succAbove_eq (show i ≠ k by rintro rfl; linarith)
  have hlow : -size ≤ least x k p := by
    have : ∀ m, -size ≤ side x k m p := fun m => by
      linarith [(abs_le.1 (hside m)).1, h0 (k.succAbove m)]
    exact le_min (this 0) (le_min (this 1) (this 2))
  have hle : least x k p ≤ side x k m₀ p := by
    fin_cases m₀
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  exact abs_le.2 ⟨hlow, hle.trans (by linarith [(abs_le.1 (hside m₀)).2])⟩

theorem chart_same_pos {x : Fin 4 → ℝ} (hx : x ∈ sphere.space) {k : Fin 4} (hk : 1 / 4 ≤ x k)
    {p : Fin 4 → ℝ} (hp : p ∈ Icc (-1) 1) : 0 < chart x k p k := by
  obtain ⟨hl, hm⟩ := near hx hk hp
  obtain ⟨-, h1, -⟩ := mem_space_tetra.1 hx
  rw [Fin.sum_univ_succAbove _ k, Fin.sum_univ_three] at h1
  rw [chart_same, Fin.sum_univ_three]
  have := abs_le.1 hl; have := abs_le.1 (hm 0); have := abs_le.1 (hm 1); have := abs_le.1 (hm 2)
  have := abs_le.1 (abs_le_of_mem hp 2); have := abs_le.1 (abs_le_of_mem hp 3)
  simp only [size] at *
  linarith

theorem chart_mem_box {x : Fin 4 → ℝ} (hx : x ∈ sphere.space) {k : Fin 4} (hk : 1 / 4 ≤ x k)
    {p : Fin 4 → ℝ} (hp : p ∈ Icc (-1) 1) : chart x k p ∈ box := by
  obtain ⟨hl, hm⟩ := near hx hk hp
  obtain ⟨h0, h1, -⟩ := mem_space_tetra.1 hx
  have := abs_le.1 hl; have := abs_le.1 (abs_le_of_mem hp 2)
  have := abs_le.1 (abs_le_of_mem hp 3)
  have key : ∀ i, -2 ≤ chart x k p i ∧ chart x k p i ≤ 2 := fun i => by
    rcases Fin.eq_self_or_eq_succAbove k i with rfl | ⟨m, rfl⟩
    · rw [Fin.sum_univ_succAbove _ i, Fin.sum_univ_three] at h1
      rw [chart_same, Fin.sum_univ_three]
      have := abs_le.1 (hm 0); have := abs_le.1 (hm 1); have := abs_le.1 (hm 2)
      have := h0 (i.succAbove 0); have := h0 (i.succAbove 1); have := h0 (i.succAbove 2)
      simp only [size] at *
      constructor <;> linarith
    · rw [chart_succAbove]
      have := abs_le.1 (hm m)
      have := h0 (k.succAbove m)
      have : x (k.succAbove m) ≤ 1 :=
        h1 ▸ Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ _)
      simp only [size] at *
      constructor <;> linarith
  exact ⟨fun i => (key i).1, fun i => (key i).2⟩

theorem chart_zero {x : Fin 4 → ℝ} (hx : x ∈ sphere.space) {k : Fin 4} (hk : 1 / 4 ≤ x k) :
    chart x k 0 = x := by
  obtain ⟨h0, h1, i, hi⟩ := mem_space_tetra.1 hx
  obtain ⟨m₀, rfl⟩ := Fin.exists_succAbove_eq (show i ≠ k by rintro rfl; linarith)
  have hs : ∀ m, side x k m 0 = x (k.succAbove m) := fun m => by
    fin_cases m <;> simp [side_apply]
  have hl : least x k 0 = 0 := by
    rw [least, hs, hs, hs]
    refine le_antisymm ?_ (le_min (h0 _) (le_min (h0 _) (h0 _)))
    fin_cases m₀ <;> simp_all
  ext j
  rcases Fin.eq_self_or_eq_succAbove k j with rfl | ⟨m, rfl⟩
  · rw [Fin.sum_univ_succAbove _ j] at h1
    simp only [chart_same, hs, hl, Pi.zero_apply, mul_zero, sub_zero, add_zero]
    linarith
  · simp [chart_succAbove, hs, hl]

theorem chart_mem_sphere_iff {x : Fin 4 → ℝ} (hx : x ∈ sphere.space) {k : Fin 4}
    (hk : 1 / 4 ≤ x k) {p : Fin 4 → ℝ} (hp : p ∈ Icc (-1) 1) :
    chart x k p ∈ sphere.space ↔ p 2 = 0 ∧ p 3 = 0 := by
  have hpos := chart_same_pos hx hk hp
  have hs : (0 : ℝ) < size := by norm_num [size]
  have hmin : ∀ m, 0 ≤ side x k m p - least x k p := fun m => by
    refine sub_nonneg.2 ?_
    fin_cases m
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨m₁, hm₁⟩ : ∃ m, side x k m p = least x k p := by
    unfold least
    rcases min_choice (side x k 0 p) (min (side x k 1 p) (side x k 2 p)) with h | h
    · exact ⟨0, h.symm⟩
    · rcases min_choice (side x k 1 p) (side x k 2 p) with h' | h'
      · exact ⟨1, (h.trans h').symm⟩
      · exact ⟨2, (h.trans h').symm⟩
  rw [sphere, mem_space_tetra, sum_chart]
  constructor
  · rintro ⟨hn, hsum, i, hi⟩
    have h3 : p 3 = 0 := by
      have : size * p 3 = 0 := by linarith
      simpa [hs.ne'] using this
    refine ⟨?_, h3⟩
    obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq (show i ≠ k by rintro rfl; linarith)
    rw [chart_succAbove, h3] at hi
    have h := hn (k.succAbove m₁)
    rw [chart_succAbove, h3, hm₁] at h
    have : size * p 2 = 0 := by linarith [hmin m]
    simpa [hs.ne'] using this
  · rintro ⟨h2, h3⟩
    refine ⟨fun i => ?_, by simp [h3], k.succAbove m₁, by simp [chart_succAbove, h2, h3, hm₁]⟩
    rcases Fin.eq_self_or_eq_succAbove k i with rfl | ⟨m, rfl⟩
    · exact hpos.le
    · simpa [chart_succAbove, h2, h3] using hmin m

/-- On the cells of the comparisons of the three coordinates the chart is affine. -/
theorem isPLEmbeddingOn_comp {n : ℕ} {a c : Fin n → ℝ} (x : Fin 4 → ℝ) (k : Fin 4)
    (ι : (Fin n → ℝ) →ᵃ[ℝ] (Fin 4 → ℝ)) (hi : InjOn (fun z => chart x k (ι z)) (Icc a c)) :
    IsPLEmbeddingOn (Icc a c) fun z => chart x k (ι z) := by
  classical
  obtain ⟨T, hT, hsp, hsign⟩ := exists_space_eq_Icc a c (toFinite ({(side x k 0 - side x k 1).comp ι,
    (side x k 0 - side x k 2).comp ι, (side x k 1 - side x k 2).comp ι} : Set _))
  refine isPLEmbeddingOn_of_cells T hT hsp hi fun σ hσ => ?_
  have s1 := hsign σ hσ _ (Or.inl rfl)
  have s2 := hsign σ hσ _ (Or.inr (Or.inl rfl))
  have s3 := hsign σ hσ _ (Or.inr (Or.inr rfl))
  simp only [AffineMap.comp_apply, AffineMap.coe_sub, Pi.sub_apply] at s1 s2 s3
  obtain ⟨m, hm⟩ : ∃ m, ∀ z ∈ convexHull ℝ (σ : Set (Fin n → ℝ)),
      least x k (ι z) = side x k m (ι z) := by
    unfold least
    rcases s1 with s1 | s1
    · rcases s3 with s3 | s3
      · exact ⟨2, fun z hz => by have := s1 z hz; have := s3 z hz; grind⟩
      · exact ⟨1, fun z hz => by have := s1 z hz; have := s3 z hz; grind⟩
    · rcases s2 with s2 | s2
      · exact ⟨2, fun z hz => by have := s1 z hz; have := s2 z hz; grind⟩
      · exact ⟨0, fun z hz => by have := s1 z hz; have := s2 z hz; grind⟩
  let h : Fin 4 → (Fin 4 → ℝ) →ᵃ[ℝ] ℝ := fun l =>
    (size • (LinearMap.proj l : (Fin 4 → ℝ) →ₗ[ℝ] ℝ)).toAffineMap
  refine ⟨(AffineMap.pi (k.insertNth
    (AffineMap.const ℝ _ 1 - (side x k 0 - side x k m + h 2 + (side x k 1 - side x k m + h 2) +
      (side x k 2 - side x k m + h 2)) + h 3)
    fun l => side x k l - side x k m + h 2 + h 3)).comp ι, fun z hz => ?_⟩
  ext j
  rcases Fin.eq_self_or_eq_succAbove k j with rfl | ⟨l, rfl⟩
  · simp [chart_same, Fin.sum_univ_three, hm z hz, h]
  · simp [chart_succAbove, hm z hz, h]

theorem isPLEmbeddingOn_chart (x : Fin 4 → ℝ) (k : Fin 4) :
    IsPLEmbeddingOn (Icc (-1) 1) (chart x k) :=
  isPLEmbeddingOn_comp x k (AffineMap.id ℝ _) (injective_chart x k).injOn

theorem image_chart_mem_nhds {x : Fin 4 → ℝ} (hx : x ∈ sphere.space) {k : Fin 4}
    (hk : 1 / 4 ≤ x k) : chart x k '' Icc (-1) 1 ∈ 𝓝 x :=
  mem_interior_iff_mem_nhds.1 (by
    have h := mem_interior_image_cube (Module.finrank_fin_fun ℝ) (isPLEmbeddingOn_chart x k)
    rwa [chart_zero hx hk] at h)

theorem kind_disc {x : Fin 4 → ℝ} (hx : x ∈ sphere.space) :
    IsPLPointOfKind sphere.space disc x := by
  obtain ⟨k, hk⟩ := exists_big hx
  let ι : (Fin 3 → ℝ) →ᵃ[ℝ] (Fin 4 → ℝ) := (LinearMap.pi ![LinearMap.proj 0, LinearMap.proj 1,
    (0 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ), 0]).toAffineMap
  have hι : ∀ y, ι y = ![y 0, y 1, 0, 0] := fun y => by ext l; fin_cases l <;> simp [ι]
  have hmem : ∀ y ∈ disc, ι y ∈ Icc (-1 : Fin 4 → ℝ) 1 := fun y ⟨_, h1, h2⟩ => by
    rw [abs_le] at h1 h2
    rw [hι]
    constructor <;> intro l <;> fin_cases l <;> simp <;> linarith
  have hi : InjOn (fun y => chart x k (ι y)) disc := fun y hy z hz h => by
    have h' := injective_chart x k h
    rw [hι, hι] at h'
    ext l
    fin_cases l
    · simpa using congrFun h' 0
    · simpa using congrFun h' 1
    · exact hy.1.trans hz.1.symm
  refine ⟨fun y => chart x k (ι y), ?_, ?_, ?_, ?_⟩
  · rw [disc_eq_Icc] at hi ⊢
    exact isPLEmbeddingOn_comp x k ι hi
  · show chart x k (ι 0) = x
    rw [show ι 0 = 0 by rw [hι]; ext l; fin_cases l <;> simp, chart_zero hx hk]
  · rintro _ ⟨y, hy, rfl⟩
    exact (chart_mem_sphere_iff hx hk (hmem y hy)).2 ⟨by simp [hι], by simp [hι]⟩
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (image_chart_mem_nhds hx hk)]
      with y hy hy'
    obtain ⟨p, hp, rfl⟩ := hy'
    obtain ⟨h2, h3⟩ := (chart_mem_sphere_iff hx hk hp).1 hy
    refine ⟨![p 0, p 1, 0], ⟨by simp, by simpa using abs_le.2 ⟨hp.1 0, hp.2 0⟩,
      by simpa using abs_le.2 ⟨hp.1 1, hp.2 1⟩⟩, congrArg _ ?_⟩
    rw [hι]
    ext l
    fin_cases l <;> simp [h2, h3]

/-- The sphere is flat in the box. -/
theorem isFlat : IsFlatSimpleSubpolyhedron sphere.space box := by
  refine ⟨⟨⟨basis 0, mem_space_tetra.2 ⟨fun i => ?_, by simp [basis], 1, by simp [basis]⟩⟩,
    ⟨sphere, CoordinateSurface.finite_faces _, rfl⟩, fun x hx => .inl (kind_disc hx)⟩,
    fun x hx => ?_⟩
  · simp [basis, Pi.single_apply]
    split_ifs <;> norm_num
  obtain ⟨k, hk⟩ := exists_big hx
  refine ⟨chart x k, disc, by simp, isPLEmbeddingOn_chart x k, chart_zero hx hk, ?_,
    mem_nhdsWithin_of_mem_nhds (image_chart_mem_nhds hx hk), fun p hp => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩; exact chart_mem_box hx hk hp
  · rw [chart_mem_sphere_iff hx hk hp]
    have h1 := abs_le.2 (show -1 ≤ p 0 ∧ p 0 ≤ 1 from ⟨hp.1 0, hp.2 0⟩)
    have h2 := abs_le.2 (show -1 ≤ p 1 ∧ p 1 ≤ 1 from ⟨hp.1 1, hp.2 1⟩)
    simp [disc, h1, h2]

theorem discPoints_sphere : discPoints sphere.space = sphere.space :=
  Subset.antisymm (sep_subset _ _) fun _ hx => ⟨hx, kind_disc hx⟩

theorem isPreconnected_sphere : IsPreconnected sphere.space := by
  let F : Fin 4 → Set (Fin 4 → ℝ) := fun i =>
    convexHull ℝ (((Finset.univ.erase i).image basis : Finset (Fin 4 → ℝ)) : Set (Fin 4 → ℝ))
  have hF : sphere.space = ⋃ i, F i := by
    refine Subset.antisymm (fun y hy => ?_) (iUnion_subset fun i => ?_)
    · obtain ⟨t, ht, hyt⟩ := SimplicialComplex.mem_space_iff.1 hy
      obtain ⟨u, ⟨-, hu⟩, rfl⟩ := mem_faces_iff.1 ht
      obtain ⟨i, hi⟩ : ∃ i, i ∉ u := by
        by_contra! h; exact hu (Finset.eq_univ_iff_forall.2 h)
      refine mem_iUnion.2 ⟨i, convexHull_mono (Finset.coe_subset.2
        (Finset.image_subset_image fun j hj => Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩)) hyt⟩
      rintro rfl; exact hi hj
    · exact sphere.convexHull_subset_space (image_basis_mem_faces_iff.2
        ((show ∀ i : Fin 4, (Finset.univ.erase i).Nonempty ∧ Finset.univ.erase i ≠ Finset.univ by
          decide) i))
  rw [hF]
  refine IsPreconnected.iUnion_of_reflTransGen (fun i => (convex_convexHull ℝ _).isPreconnected)
    fun i j => Relation.ReflTransGen.single ?_
  obtain ⟨m, hmi, hmj⟩ :=
    (show ∀ i j : Fin 4, ∃ m, m ≠ i ∧ m ≠ j by decide) i j
  exact ⟨basis m, subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _
    (Finset.mem_erase.2 ⟨hmi, Finset.mem_univ _⟩))), subset_convexHull ℝ _
      (Finset.mem_coe.2 (Finset.mem_image_of_mem _
        (Finset.mem_erase.2 ⟨hmj, Finset.mem_univ _⟩)))⟩

/-- The sphere is one region. -/
theorem regionAt_sphere {x : Fin 4 → ℝ} (hx : x ∈ discPoints sphere.space) :
    regionAt sphere.space x = sphere.space := by
  rw [regionAt, discPoints_sphere]
  exact isPreconnected_sphere.connectedComponentIn (discPoints_sphere.le hx)

/-- The pairs across the sphere along `(1, 1, 1, 1)`. -/
def pair (y : Fin 4 → ℝ) (s : ℝ) : Sym2 (Fin 4 → ℝ) :=
  s(fun i => y i + s, fun i => y i - s)

theorem chart_shift (x : Fin 4 → ℝ) (k : Fin 4) (u v t : ℝ) :
    chart x k ![u, v, 0, t] = fun i => chart x k ![u, v, 0, 0] i + size * t := by
  have hl : least x k ![u, v, 0, t] = least x k ![u, v, 0, 0] := by simp [least, side_apply]
  ext i
  rcases Fin.eq_self_or_eq_succAbove k i with rfl | ⟨m, rfl⟩
  · simp [chart_same, hl, side_apply]
  · simp [chart_succAbove, hl, side_apply]

theorem isPushOffAt {x : Fin 4 → ℝ} (hx : x ∈ sphere.space) :
    IsPushOffAt box sphere.space sphere.space ∅ id pair x := by
  obtain ⟨k, hk⟩ := exists_big hx
  let d : Fin 3 → (Fin 4 → ℝ) → ℝ := fun m y =>
    ((y (k.succAbove m) - y (k.succAbove 2)) - (x (k.succAbove m) - x (k.succAbove 2))) / size
  have hs : (0 : ℝ) < size := by norm_num [size]
  have hrec : ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, ∀ m : Fin 3,
      d m (chart x k p) = ![p 0, p 1, 0] m := fun p _ m => by
    simp only [d, chart_succAbove, side_apply]
    field_simp
    fin_cases m <;> simp
  let N := sphere.space ∩ chart x k '' Icc (-1) 1
  have hN : ∀ y ∈ N, chart x k ![d 0 y, d 1 y, 0, 0] = y ∧ |d 0 y| ≤ 1 ∧ |d 1 y| ≤ 1 := by
    rintro _ ⟨hy, p, hp, rfl⟩
    obtain ⟨h2, h3⟩ := (chart_mem_sphere_iff hx hk hp).1 hy
    rw [hrec p hp, hrec p hp]
    refine ⟨?_, by simpa using abs_le.2 ⟨hp.1 0, hp.2 0⟩, by simpa using abs_le.2 ⟨hp.1 1, hp.2 1⟩⟩
    congr 1
    ext l
    fin_cases l <;> simp [h2, h3]
  let a : (Fin 4 → ℝ) → ℝ → Fin 4 → ℝ := fun y s => ![d 0 y, d 1 y, 0, s / size]
  have hmem : ∀ y ∈ N, ∀ s, |s| ≤ size → a y s ∈ Icc (-1 : Fin 4 → ℝ) 1 := fun y hy s h => by
    obtain ⟨-, h0, h1⟩ := hN y hy
    have key : ∀ l, |a y s l| ≤ 1 := fun l => by
      fin_cases l <;> simp [a, h0, h1, abs_div, abs_of_pos hs, div_le_one hs, h]
    exact ⟨fun l => (abs_le.1 (key l)).1, fun l => (abs_le.1 (key l)).2⟩
  have hga : ∀ y ∈ N, ∀ s, chart x k (a y s) = fun i => y i + s := fun y hy s => by
    simp only [a]
    rw [chart_shift, (hN y hy).1]
    ext i
    rw [mul_div_cancel₀ _ hs.ne']
  refine ⟨chart x k, N, size, a, fun y s => a y (-s), ⟨isPLEmbeddingOn_chart x k, ?_, ?_,
    chart_zero hx hk, fun y hy => hy.1, ?_, injOn_id _,
    fun y hy => ⟨![d 0 y, d 1 y, 0, 0], ?_, by simp [normalCoord, Complex.ext_iff], (hN y hy).1⟩,
    fun p hp h => ((chart_mem_sphere_iff hx hk hp).1 h).2⟩, fun h => absurd h (notMem_empty x),
    hs, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩; exact chart_mem_box hx hk hp
  · exact mem_nhdsWithin_of_mem_nhds (image_chart_mem_nhds hx hk)
  · exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (image_chart_mem_nhds hx hk))
  · simpa [a] using hmem y hy 0 (by simp [hs.le])
  · have hc : Continuous fun z : (Fin 4 → ℝ) × ℝ => (a z.1 z.2, a z.1 (-z.2)) := by
      refine Continuous.prodMk ?_ ?_ <;> refine continuous_pi fun l => ?_ <;>
        fin_cases l <;> simp [a, d] <;> fun_prop
    exact hc.continuousOn
  · intro y hy
    simp only [neg_zero]
    have h0 := hmem y hy 0 (by simp [hs.le])
    exact ⟨h0, h0, by simp [hga y hy], by simp [hga y hy]⟩
  · intro y hy s hs'
    have h : |s| ≤ size := abs_le.2 ⟨by linarith [hs'.1], hs'.2⟩
    have hoff : ∀ t, t ≠ 0 → |t| ≤ size → chart x k (a y t) ∉ sphere.space := fun t ht ht' hX => by
      have := ((chart_mem_sphere_iff hx hk (hmem y hy t ht')).1 hX).2
      simp [a, hs.ne', ht] at this
    refine ⟨hmem y hy s h, hmem y hy (-s) (by rwa [abs_neg]), ?_, ?_, ?_,
      fun h => absurd h (notMem_empty y), fun _ => ⟨hoff s hs'.1.ne' h,
        hoff (-s) (neg_ne_zero.2 hs'.1.ne') (by rwa [abs_neg]), fun e => ?_⟩⟩
    · rw [hga y hy, hga y hy]
      simp [pair, sub_eq_add_neg]
    · simp [normalCoord, a, Complex.ext_iff, hs'.1.ne', hs.ne']
    · simp [normalCoord, a, Complex.ext_iff, hs'.1.ne', hs.ne']
    · have h3 := congrFun e 3
      simp [a, neg_div] at h3
      linarith [div_pos hs'.1 hs]

theorem space_boundary : (sphere.boundary 2).space = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun y hy => ?_
  obtain ⟨t, ht, -⟩ := SimplicialComplex.mem_space_iff.1 hy
  exact boundary_tetra.le ht

/-- The line field on the sphere. -/
def lineField (W : SimplicialComplex ℝ (Fin 4 → ℝ)) (hW : W.space = box) (ω : W.Orientation 4) :
    RegionLineField ω sphere.space sphere.space where
  ambientDim := 4
  surface := sphere
  map := id
  singular := ∅
  pair := pair
  index _ := 0
  surface_manifold := isCombinatorialManifold_tetra
  map_isPL := isPLMap_of_eqOn_cells sphere (CoordinateSurface.finite_faces _) id fun _ _ =>
    ⟨AffineMap.id ℝ _, fun _ _ => rfl⟩
  map_immersive _ _ := ⟨_, self_mem_nhdsWithin, injOn_id _⟩
  map_interior := by rw [space_boundary, sdiff_empty]; exact bijOn_id _
  map_boundary y hy := absurd hy (by simp [space_boundary])
  singular_interior := by simp
  isPushOffAt y hy _ := by rw [hW, space_boundary]; exact isPushOffAt hy
  hasIndexAt _ hy := absurd hy (Finset.notMem_empty _)

theorem gleam_lineField (W : SimplicialComplex ℝ (Fin 4 → ℝ)) (hW : W.space = box)
    (ω : W.Orientation 4) : (lineField W hW ω).gleam = 0 :=
  Finset.sum_empty

theorem exists_space_eq_box : ∃ W : SimplicialComplex ℝ (Fin 4 → ℝ), W.space = box := by
  obtain ⟨T, -, hT, -⟩ := exists_space_eq_Icc (fun _ : Fin 4 => (-2 : ℝ)) (fun _ => 2)
    (L := ∅) finite_empty
  exact ⟨T, hT⟩

end Geometry.SimplicialComplex.TetrahedralSphere
