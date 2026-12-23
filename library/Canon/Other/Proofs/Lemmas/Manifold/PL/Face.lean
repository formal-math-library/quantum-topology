import Canon.Other.Proofs.Lemmas.Manifold.PL
import Canon.Other.Proofs.Lemmas.Manifold.PL.Polyhedron
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Open faces and barycentric coordinates

Every point of the space of a geometric simplicial complex lies in exactly one open face, its
barycentric coordinates are the weights there, and the maps determined by their values at the
vertices are piecewise affine. The union of the faces which contain a given one is a neighbourhood
of its open face.
-/

open Set Topology

namespace Canon

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

section Weights

variable {s t : Finset E} {x : E}

/-- An open face lies in its closed one. -/
theorem openFace_subset_convexHull (s : Finset E) : openFace s ⊆ convexHull ℝ (s : Set E) := by
  rintro x ⟨w, hw, hw₁, rfl⟩
  exact Finset.mem_convexHull'.2 ⟨w, fun y hy ↦ (hw y hy).le, hw₁, rfl⟩

/-- The open face of a point is the point. -/
theorem openFace_singleton (p : E) : openFace {p} = {p} := by
  ext x
  constructor
  · rintro ⟨w, -, hw₁, rfl⟩
    simp at hw₁
    simp [hw₁]
  · rintro rfl
    exact ⟨fun _ ↦ 1, by simp, by simp, by simp⟩

/-- An open face is convex. -/
theorem convex_openFace (s : Finset E) : Convex ℝ (openFace s) := by
  rintro x ⟨w, hw, hw₁, rfl⟩ y ⟨w', hw', hw₁', rfl⟩ a b ha hb hab
  refine ⟨fun z ↦ a * w z + b * w' z, fun z hz ↦ ?_, ?_, ?_⟩
  · rcases ha.eq_or_lt with rfl | ha
    · simp [show b = 1 by linarith, hw' z hz]
    · exact add_pos_of_pos_of_nonneg (mul_pos ha (hw z hz)) (mul_nonneg hb (hw' z hz).le)
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hw₁, hw₁', hab]
  · simp [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]

/-- A nonempty set of points has a nonempty open face. -/
theorem openFace_nonempty (hs : s.Nonempty) : (openFace s).Nonempty := by
  have hc : (0 : ℝ) < s.card := Nat.cast_pos.2 hs.card_pos
  exact ⟨_, fun _ ↦ (1 : ℝ) / s.card, fun _ _ ↦ by positivity, by simp [hc.ne'], rfl⟩

/-- The weights of a point on affinely independent points are unique. -/
theorem weights_unique (ht : AffineIndependent ℝ ((↑) : t → E)) {w w' : E → ℝ}
    (h : ∑ y ∈ t, w y = ∑ y ∈ t, w' y) (h' : ∑ y ∈ t, w y • y = ∑ y ∈ t, w' y • y) :
    ∀ y ∈ t, w y = w' y := fun y hy ↦
  sub_eq_zero.1 <| ht.eq_zero_of_sum_eq_zero_subtype (w := fun z ↦ w z - w' z)
    (by rw [Finset.sum_sub_distrib, h, sub_self])
    (by simp only [sub_smul, Finset.sum_sub_distrib, h', sub_self]) y hy

/-- An open face sits inside a closed simplex on affinely independent points only along its own
vertices. -/
theorem subset_of_mem_openFace (ht : AffineIndependent ℝ ((↑) : t → E)) (hst : s ⊆ t)
    {u : Finset E} (hut : u ⊆ t) (hx : x ∈ openFace s) (hxu : x ∈ convexHull ℝ (u : Set E)) :
    s ⊆ u := by
  classical
  obtain ⟨w, hw, hw₁, hwx⟩ := hx
  obtain ⟨w', -, hw₁', hwx'⟩ := Finset.mem_convexHull'.1 hxu
  intro y hy
  by_contra hyu
  have := weights_unique ht (w := fun z ↦ if z ∈ s then w z else 0)
    (w' := fun z ↦ if z ∈ u then w' z else 0)
    (by simp [Finset.sum_ite_mem, Finset.inter_eq_right.2 hst, Finset.inter_eq_right.2 hut, hw₁,
      hw₁'])
    (by simp [ite_smul, Finset.sum_ite_mem, Finset.inter_eq_right.2 hst,
      Finset.inter_eq_right.2 hut, hwx, hwx']) y (hst hy)
  simp [hy, hyu] at this
  exact (hw y hy).ne' this

/-- A point of a closed simplex lies in the open face on the points where its weights are
positive. -/
theorem exists_mem_openFace (hx : x ∈ convexHull ℝ (t : Set E)) :
    ∃ s ⊆ t, s.Nonempty ∧ x ∈ openFace s := by
  classical
  obtain ⟨w, hw, hw₁, hwx⟩ := Finset.mem_convexHull'.1 hx
  have hsum : ∀ y ∈ t, y ∉ t.filter (0 < w ·) → w y = 0 := fun y hy hy' ↦
    le_antisymm (not_lt.1 fun h ↦ hy' (Finset.mem_filter.2 ⟨hy, h⟩)) (hw y hy)
  have h₁ : ∑ y ∈ t.filter (0 < w ·), w y = 1 := by
    rw [Finset.sum_subset (Finset.filter_subset _ _) hsum, hw₁]
  refine ⟨_, Finset.filter_subset _ _, ?_, w, fun y hy ↦ (Finset.mem_filter.1 hy).2, h₁, ?_⟩
  · exact Finset.nonempty_of_sum_ne_zero (h₁ ▸ one_ne_zero)
  · rw [Finset.sum_subset (Finset.filter_subset _ _) fun y hy hy' ↦ by rw [hsum y hy hy',
      zero_smul],
      hwx]

/-- The differences of two points of a convex hull lie in the vector span. -/
theorem sub_mem_vectorSpan_of_mem_convexHull {s : Set E} {a b : E} (ha : a ∈ convexHull ℝ s)
    (hb : b ∈ convexHull ℝ s) : a - b ∈ vectorSpan ℝ s := by
  rw [← direction_affineSpan]
  exact AffineSubspace.vsub_mem_direction (convexHull_subset_affineSpan _ ha)
    (convexHull_subset_affineSpan _ hb)

/-- A face of a simplex with affinely independent vertices is extreme in it. -/
theorem isExtreme_convexHull_face (ht : AffineIndependent ℝ ((↑) : t → E)) (hst : s ⊆ t) :
    IsExtreme ℝ (convexHull ℝ (t : Set E)) (convexHull ℝ (s : Set E)) := by
  classical
  refine ⟨convexHull_mono (Finset.coe_subset.2 hst), fun x hx y hy z hz hzo ↦ ?_⟩
  obtain ⟨w, hw, hw₁, hwx⟩ := Finset.mem_convexHull'.1 hx
  obtain ⟨w', hw', hw₁', hwy⟩ := Finset.mem_convexHull'.1 hy
  obtain ⟨a, b, ha, hb, hab, hz'⟩ := hzo
  obtain ⟨u, hu, hu₁, huz⟩ := Finset.mem_convexHull'.1 hz
  have key := weights_unique ht (w := fun v ↦ a * w v + b * w' v)
    (w' := fun v ↦ if v ∈ s then u v else 0)
    (by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hw₁, hw₁', hab, Finset.sum_ite_mem,
      Finset.inter_eq_right.2 hst, hu₁])
    (by simp [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hwx, hwy, hz',
      ite_smul, Finset.sum_ite_mem, Finset.inter_eq_right.2 hst, huz])
  have hzero : ∀ v ∈ t, v ∉ s → w v = 0 := fun v hvt hvs ↦ by
    have h := key v hvt
    simp only [if_neg hvs] at h
    nlinarith [hw v hvt, hw' v hvt, mul_nonneg hb.le (hw' v hvt), mul_nonneg ha.le (hw v hvt)]
  refine Finset.mem_convexHull'.2 ⟨w, fun v hv ↦ hw v (hst hv), ?_, ?_⟩
  · rw [Finset.sum_subset hst hzero, hw₁]
  · rw [Finset.sum_subset hst fun v hvt hvs ↦ by rw [hzero v hvt hvs, zero_smul], hwx]

/-- Values at affinely independent points extend to an affine map. -/
theorem exists_affine_interpolation [FiniteDimensional ℝ E]
    (ht : AffineIndependent ℝ ((↑) : t → E)) (P : E → F) :
    ∃ g : E →ᴬ[ℝ] F, ∀ y ∈ t, g y = P y := by
  have hli : LinearIndependent ℝ fun y : t ↦ ((y : E), (1 : ℝ)) := by
    refine Fintype.linearIndependent_iff.2 fun w hw y ↦ ?_
    have h2 := congrArg Prod.snd hw
    have h1 := congrArg Prod.fst hw
    simp [Prod.smul_mk, Prod.fst_sum, Prod.snd_sum] at h1 h2
    exact ht.eq_zero_of_sum_eq_zero (s := Finset.univ) h2 h1 y (Finset.mem_univ y)
  let b := Module.Basis.span hli
  obtain ⟨L, hL⟩ := (b.constr ℝ fun y : t ↦ P y).exists_extend
  refine ⟨L.toContinuousLinearMap.toContinuousAffineMap.comp
    ((ContinuousAffineMap.id ℝ E).prod (ContinuousAffineMap.const ℝ E (1 : ℝ))), fun y hy ↦ ?_⟩
  have := LinearMap.congr_fun hL (b ⟨y, hy⟩)
  rw [LinearMap.comp_apply, Module.Basis.constr_basis] at this
  simpa [b, Module.Basis.span_apply] using this

/-- An affine map takes the weighted mean of points to that of their values. -/
theorem affine_sum_smul (g : E →ᴬ[ℝ] F) {w : E → ℝ} (hw : ∑ y ∈ t, w y = 1) :
    g (∑ y ∈ t, w y • y) = ∑ y ∈ t, w y • g y :=
  affine_map_finsetSum g t hw fun y ↦ y

end Weights

section Complex

variable (K : Geometry.SimplicialComplex ℝ E) {s t : Finset E} {x y : E}

/-- The open faces of a complex fill its space. -/
theorem exists_face_mem_openFace {x : E} (hx : x ∈ K.space) :
    ∃ s ∈ K.faces, x ∈ openFace s := by
  obtain ⟨t, ht, hxt⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
  obtain ⟨s, hst, hs, hxs⟩ := exists_mem_openFace hxt
  exact ⟨s, K.down_closed ht hst hs, hxs⟩

variable {K}

/-- An open face of a complex lies in its space. -/
theorem openFace_subset_space (hs : s ∈ K.faces) : openFace s ⊆ K.space :=
  (openFace_subset_convexHull s).trans (K.convexHull_subset_space hs)

/-- A face whose closure meets the open face of another contains that face. -/
theorem face_subset_of_mem (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hxs : x ∈ openFace s)
    (hxt : x ∈ convexHull ℝ (t : Set E)) : s ⊆ t := by
  classical
  have hx := K.inter_subset_convexHull hs ht ⟨openFace_subset_convexHull s hxs, hxt⟩
  rw [← Finset.coe_inter] at hx
  exact (subset_of_mem_openFace (K.indep hs) subset_rfl Finset.inter_subset_left hxs hx).trans
    Finset.inter_subset_right

/-- A point lies in one open face only. -/
theorem face_eq_of_mem_openFace (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hxs : x ∈ openFace s)
    (hxt : x ∈ openFace t) : s = t :=
  (face_subset_of_mem hs ht hxs (openFace_subset_convexHull t hxt)).antisymm
    (face_subset_of_mem ht hs hxt (openFace_subset_convexHull s hxs))

/-- The closed faces around an open face form a neighbourhood of it in the space. -/
theorem exists_star_nhds (hK : K.faces.Finite) (hs : s ∈ K.faces) (hx : x ∈ openFace s) :
    ∃ U, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ K.space ∩ U, ∃ t ∈ K.faces, s ⊆ t ∧ y ∈ openFace t := by
  refine ⟨(⋃ t ∈ {t ∈ K.faces | ¬ s ⊆ t}, convexHull ℝ (t : Set E))ᶜ, ?_, ?_, ?_⟩
  · exact ((hK.sep _).isClosed_biUnion fun t _ ↦
      t.finite_toSet.isClosed_convexHull ℝ).isOpen_compl
  · simp only [mem_compl_iff, mem_iUnion₂, not_exists]
    exact fun t ht hxt ↦ ht.2 (face_subset_of_mem hs ht.1 hx hxt)
  · rintro y ⟨hy, hyU⟩
    obtain ⟨t, ht, hyt⟩ := exists_face_mem_openFace K hy
    refine ⟨t, ht, not_not.1 fun hst ↦ hyU ?_, hyt⟩
    exact mem_biUnion (show t ∈ {t ∈ K.faces | ¬ s ⊆ t} from ⟨ht, hst⟩)
      (openFace_subset_convexHull t hyt)

variable (K) in
/-- The barycentric coordinate of a point at `v`: its weight there in the open face that contains
it, and zero off the space. -/
noncomputable def bary (v x : E) : ℝ := by
  classical
  exact if h : ∃ p : Finset E × (E → ℝ), p.1 ∈ K.faces ∧ (∀ y ∈ p.1, 0 < p.2 y) ∧
      ∑ y ∈ p.1, p.2 y = 1 ∧ ∑ y ∈ p.1, p.2 y • y = x then
    if v ∈ h.choose.1 then h.choose.2 v else 0
  else 0

/-- In the open face of a point the coordinates are its weights, and outside it they vanish. -/
theorem bary_eq_of_pos (hs : s ∈ K.faces) {w : E → ℝ} (hw : ∀ y ∈ s, 0 < w y)
    (hw₁ : ∑ y ∈ s, w y = 1) (v : E) :
    bary K v (∑ y ∈ s, w y • y) = by classical exact if v ∈ s then w v else 0 := by
  classical
  have h : ∃ p : Finset E × (E → ℝ), p.1 ∈ K.faces ∧ (∀ y ∈ p.1, 0 < p.2 y) ∧
      ∑ y ∈ p.1, p.2 y = 1 ∧ ∑ y ∈ p.1, p.2 y • y = ∑ y ∈ s, w y • y :=
    ⟨(s, w), hs, hw, hw₁, rfl⟩
  obtain ⟨hp, hp₀, hp₁, hpx⟩ := h.choose_spec
  have he : h.choose.1 = s := face_eq_of_mem_openFace hp hs ⟨_, hp₀, hp₁, hpx⟩ ⟨w, hw, hw₁, rfl⟩
  simp only [bary, dif_pos h, he]
  split_ifs with hv
  · refine weights_unique (K.indep hs) (w := h.choose.2) (w' := w) ?_ ?_ v hv
    · exact ((Finset.sum_congr he.symm fun _ _ ↦ rfl).trans hp₁).trans hw₁.symm
    · exact (Finset.sum_congr he.symm fun _ _ ↦ rfl).trans hpx
  · rfl

/-- In any face that contains a point the coordinates are the weights there. -/
theorem bary_eq (ht : t ∈ K.faces) {w : E → ℝ} (hw : ∀ y ∈ t, 0 ≤ w y)
    (hw₁ : ∑ y ∈ t, w y = 1) (v : E) :
    bary K v (∑ y ∈ t, w y • y) = by classical exact if v ∈ t then w v else 0 := by
  classical
  have hsum : ∀ y ∈ t, y ∉ t.filter (0 < w ·) → w y = 0 := fun y hy hy' ↦
    le_antisymm (not_lt.1 fun h ↦ hy' (Finset.mem_filter.2 ⟨hy, h⟩)) (hw y hy)
  have h₁ : ∑ y ∈ t.filter (0 < w ·), w y = 1 := by
    rw [Finset.sum_subset (Finset.filter_subset _ _) hsum, hw₁]
  have hx : ∑ y ∈ t.filter (0 < w ·), w y • y = ∑ y ∈ t, w y • y :=
    Finset.sum_subset (Finset.filter_subset _ _) fun y hy hy' ↦ by rw [hsum y hy hy', zero_smul]
  rw [← hx, bary_eq_of_pos (K.down_closed ht (Finset.filter_subset _ _)
    (Finset.nonempty_of_sum_ne_zero (h₁ ▸ one_ne_zero))) (fun y hy ↦ (Finset.mem_filter.1 hy).2)
    h₁]
  rcases em (v ∈ t) with hv | hv
  · rcases (hw v hv).eq_or_lt with h | h
    · rw [if_neg fun h' ↦ (Finset.mem_filter.1 h').2.ne h, if_pos hv, ← h]
    · rw [if_pos (Finset.mem_filter.2 ⟨hv, h⟩), if_pos hv]
  · simp [hv]

/-- A point of a face is the mean of its vertices weighted by its coordinates. -/
theorem bary_spec (ht : t ∈ K.faces) (hx : x ∈ convexHull ℝ (t : Set E)) :
    (∀ v, 0 ≤ bary K v x) ∧ (∀ v, v ∉ t → bary K v x = 0) ∧
      ∑ v ∈ t, bary K v x = 1 ∧ ∑ v ∈ t, bary K v x • v = x := by
  classical
  obtain ⟨w, hw, hw₁, rfl⟩ := Finset.mem_convexHull'.1 hx
  have h := bary_eq ht hw hw₁
  refine ⟨fun v ↦ ?_, fun v hv ↦ by simp [h, hv], ?_, ?_⟩
  · rw [h]
    split_ifs with hv <;> simp [*]
  · rw [Finset.sum_congr rfl fun v hv ↦ by rw [h, if_pos hv], hw₁]
  · exact Finset.sum_congr rfl fun v hv ↦ by rw [h, if_pos hv]

/-- The coordinates of a point of an open face are positive exactly at its vertices. -/
theorem bary_pos_iff (hs : s ∈ K.faces) (hx : x ∈ openFace s) (v : E) :
    0 < bary K v x ↔ v ∈ s := by
  classical
  obtain ⟨w, hw, hw₁, rfl⟩ := hx
  rw [bary_eq_of_pos hs hw hw₁]
  split_ifs with hv <;> simp [hv, hw]

variable (K) in
/-- The map on the space which has given values at the vertices and is affine on every face. -/
noncomputable def vertexMap (P : E → F) (x : E) : F :=
  ∑ᶠ v, bary K v x • P v

/-- On a face the map with given vertex values is their weighted mean. -/
theorem vertexMap_eq_sum (ht : t ∈ K.faces) (hx : x ∈ convexHull ℝ (t : Set E)) (P : E → F) :
    vertexMap K P x = ∑ v ∈ t, bary K v x • P v :=
  finsum_eq_sum_of_support_subset _ fun v hv ↦ by
    by_contra hvt
    exact hv (by simp [(bary_spec ht hx).2.1 v hvt])

/-- On a face the map with given vertex values agrees with each affine map that has them. -/
theorem vertexMap_eq_affine (ht : t ∈ K.faces) (hx : x ∈ convexHull ℝ (t : Set E)) {P : E → F}
    {g : E →ᴬ[ℝ] F} (hg : ∀ v ∈ t, g v = P v) : vertexMap K P x = g x := by
  conv_rhs => rw [← (bary_spec ht hx).2.2.2]
  rw [vertexMap_eq_sum ht hx, affine_sum_smul g (bary_spec ht hx).2.2.1]
  exact Finset.sum_congr rfl fun v hv ↦ by rw [hg v hv]

/-- A vertex takes the given value. -/
theorem vertexMap_vertex (ht : t ∈ K.faces) (hy : y ∈ t) (P : E → F) : vertexMap K P y = P y := by
  have h : ({y} : Finset E) ∈ K.faces :=
    K.down_closed ht (Finset.singleton_subset_iff.2 hy) (Finset.singleton_nonempty y)
  have hy' : y ∈ convexHull ℝ (({y} : Finset E) : Set E) := by simp
  rw [vertexMap_eq_sum h hy', Finset.sum_singleton]
  have := (bary_spec h hy').2.2.1
  rw [Finset.sum_singleton] at this
  rw [this, one_smul]

/-- The map with given vertex values is piecewise affine on the space of a finite complex. -/
theorem isPiecewiseAffineOn_vertexMap [FiniteDimensional ℝ E] (hK : K.faces.Finite) (P : E → F) :
    IsPiecewiseAffineOn (vertexMap K P) K.space := by
  choose g hg using fun t : K.faces ↦ exists_affine_interpolation (K.indep t.2) P
  have := hK.to_subtype
  refine isPiecewiseAffineOn_of_selection ?_ (range g) (finite_range g) fun z hz ↦ ?_
  · have hlf : LocallyFinite fun t : K.faces ↦ convexHull ℝ ((t : Finset E) : Set E) :=
      locallyFinite_of_finite _
    refine (hlf.continuousOn_iUnion
      (fun t ↦ t.1.finite_toSet.isClosed_convexHull ℝ) fun t ↦ ?_).mono
      ?_
    · exact (g t).continuous.continuousOn.congr fun z hz ↦ vertexMap_eq_affine t.2 hz (hg t)
    · intro z hz
      obtain ⟨t, ht, hzt⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hz
      exact mem_iUnion.2 ⟨⟨t, ht⟩, hzt⟩
  · obtain ⟨t, ht, hzt⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hz
    exact ⟨g ⟨t, ht⟩, mem_range_self _, vertexMap_eq_affine ht hzt (hg ⟨t, ht⟩)⟩

/-- Barycentric coordinates are maps with given vertex values. -/
theorem bary_eq_vertexMap [DecidableEq E] (v : E) (hx : x ∈ K.space) :
    bary K v x = vertexMap K (fun y ↦ if y = v then (1 : ℝ) else 0) x := by
  obtain ⟨t, ht, hxt⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
  rw [vertexMap_eq_sum ht hxt]
  by_cases hv : v ∈ t
  · simp [hv]
  · simp [hv, (bary_spec ht hxt).2.1 v hv]

end Complex

end Canon
