/-
Barycentric coordinates on the polyhedron of a simplicial complex.
-/
import Canon.Lemmas.SimplicialComplex.LinearImage
import Canon.Lemmas.SimplicialComplex.OnFinsupp
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Barycentric coordinates on the polyhedron of a simplicial complex

A simplicial complex `K` in a real vector space `E` has an underlying abstract complex on the
points of `E`, and this has its standard realisation in `E →₀ ℝ`. The linear map
`Geometry.SimplicialComplex.weightedSum E : (E →₀ ℝ) → E` sends the basis vector of a point to
that point, and a family of weights to the weighted sum of the points.

* `Geometry.SimplicialComplex.injOn_weightedSum`, `image_weightedSum_space`: it restricts to a
  bijection from the polyhedron of the standard realisation to the polyhedron of `K`. The inverse
  gives the barycentric coordinates of a point of `K`.
* `Geometry.SimplicialComplex.exists_affineMap_weights`: on the convex hull of a face the
  barycentric coordinates are the restriction of an affine map.
* `Geometry.SimplicialComplex.mem_space_onFinsupp_iff_support`: the polyhedron of a standard
  realisation consists of the vectors with nonnegative coordinates of sum `1` whose support is a
  face.
* `Geometry.SimplicialComplex.exists_face_of_convex_subset_space_onFinsupp`: a nonempty convex
  subset of the polyhedron of a standard realisation with finitely many faces lies in the convex
  hull of one face.

The file rests on Mathlib and on lemma files of this folder alone.
-/

open Set

namespace Geometry.SimplicialComplex

section Coordinates

variable {ι : Type*}

/-- The sum of the coordinates of a finitely supported vector, as a linear functional. -/
noncomputable def coordSum (ι : Type*) : (ι →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun _ => (1 : ℝ)

/-- The sum of the coordinates is the sum over any finite set outside which they vanish. -/
theorem coordSum_eq_sum {y : ι →₀ ℝ} {s : Finset ι} (hs : ∀ i, i ∉ s → y i = 0) :
    coordSum ι y = ∑ i ∈ s, y i := by
  have hsub : y.support ⊆ s := fun i hi => by
    by_contra h
    exact Finsupp.mem_support_iff.1 hi (hs i h)
  rw [coordSum, Finsupp.linearCombination_apply,
    Finsupp.sum_of_support_subset y hsub (fun _ a => a • (1 : ℝ)) fun _ _ => zero_smul ℝ _]
  simp

/-- The sum of the coordinates of a point with one nonzero coordinate is that coordinate. -/
@[simp]
theorem coordSum_single (i : ι) (c : ℝ) : coordSum ι (Finsupp.single i c) = c := by
  simp [coordSum]

variable [DecidableEq ι]

/-- The polyhedron of the standard realisation of `P`: the vectors with nonnegative coordinates
of sum `1` whose support is a face of `P`. -/
theorem mem_space_onFinsupp_iff_support (P : PreAbstractSimplicialComplex ι) (y : ι →₀ ℝ) :
    y ∈ (onFinsupp (𝕜 := ℝ) P).space ↔
      (∀ i, 0 ≤ y i) ∧ coordSum ι y = 1 ∧ y.support ∈ P.faces := by
  rw [mem_space_onFinsupp]
  constructor
  · rintro ⟨s, hs, h0, h1, hzero⟩
    have hsum : coordSum ι y = 1 := (coordSum_eq_sum hzero).trans h1
    refine ⟨h0, hsum, (P.isRelLowerSet_faces hs).2 (fun i hi => ?_) ?_⟩
    · by_contra h
      exact Finsupp.mem_support_iff.1 hi (hzero i h)
    · rw [Finset.nonempty_iff_ne_empty]
      intro h
      rw [Finsupp.support_eq_empty] at h
      rw [h, map_zero] at hsum
      exact zero_ne_one hsum
  · rintro ⟨h0, h1, hs⟩
    have hzero : ∀ i, i ∉ y.support → y i = 0 := fun i hi => Finsupp.notMem_support_iff.1 hi
    exact ⟨y.support, hs, h0, (coordSum_eq_sum hzero).symm.trans h1, hzero⟩

/-- A nonempty convex subset of the polyhedron of a standard realisation with finitely many faces
lies in the convex hull of one face. -/
theorem exists_face_of_convex_subset_space_onFinsupp (P : PreAbstractSimplicialComplex ι)
    (hP : P.faces.Finite) {Z : Set (ι →₀ ℝ)} (hZ : Convex ℝ Z) (hne : Z.Nonempty)
    (hZP : Z ⊆ (onFinsupp (𝕜 := ℝ) P).space) :
    ∃ u ∈ P.faces, Z ⊆ convexHull ℝ
      ((u.image fun i => Finsupp.single i (1 : ℝ) : Finset (ι →₀ ℝ)) : Set (ι →₀ ℝ)) := by
  have hmem : ∀ w ∈ Z, (∀ i, 0 ≤ w i) ∧ coordSum ι w = 1 ∧ w.support ∈ P.faces := fun w hw =>
    (mem_space_onFinsupp_iff_support P w).1 (hZP hw)
  have hfin : (Finsupp.support '' Z).Finite :=
    hP.subset (image_subset_iff.2 fun w hw => (hmem w hw).2.2)
  obtain ⟨_, ⟨w₀, hw₀, rfl⟩, hmax⟩ :=
    Set.exists_max_image _ Finset.card hfin (hne.image _)
  have hsub : ∀ w ∈ Z, w.support ⊆ w₀.support := by
    intro w hw
    have hm : (1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • w ∈ Z :=
      hZ hw₀ hw (by norm_num) (by norm_num) (by norm_num)
    have hval : ∀ i, ((1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • w) i = (w₀ i + w i) / 2 := fun i => by
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h₀ : w₀.support ⊆ ((1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • w).support := by
      intro i hi
      rw [Finsupp.mem_support_iff, hval]
      have h1 := (hmem w₀ hw₀).1 i
      have h2 := (hmem w hw).1 i
      have h3 : 0 < w₀ i := lt_of_le_of_ne h1 (Ne.symm (Finsupp.mem_support_iff.1 hi))
      exact ne_of_gt (div_pos (add_pos_of_pos_of_nonneg h3 h2) zero_lt_two)
    have h₁ : w.support ⊆ ((1 / 2 : ℝ) • w₀ + (1 / 2 : ℝ) • w).support := by
      intro i hi
      rw [Finsupp.mem_support_iff, hval]
      have h1 := (hmem w₀ hw₀).1 i
      have h2 := (hmem w hw).1 i
      have h3 : 0 < w i := lt_of_le_of_ne h2 (Ne.symm (Finsupp.mem_support_iff.1 hi))
      exact ne_of_gt (div_pos (add_pos_of_nonneg_of_pos h1 h3) zero_lt_two)
    rw [Finset.eq_of_subset_of_card_le h₀ (hmax _ (mem_image_of_mem _ hm))]
    exact h₁
  refine ⟨w₀.support, (hmem w₀ hw₀).2.2, fun w hw => ?_⟩
  have hzero : ∀ i, i ∉ w₀.support → w i = 0 := fun i hi =>
    Finsupp.notMem_support_iff.1 fun h => hi (hsub w hw h)
  exact (mem_convexHull_image_single _ w).2
    ⟨(hmem w hw).1, (coordSum_eq_sum hzero).symm.trans (hmem w hw).2.1, hzero⟩

end Coordinates

section WeightedSum

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The linear map from the finitely supported families of weights on the points of `E` to `E`
that sends the basis vector of a point to that point. -/
noncomputable def weightedSum (E : Type*) [AddCommGroup E] [Module ℝ E] : (E →₀ ℝ) →ₗ[ℝ] E :=
  Finsupp.linearCombination ℝ id

/-- The formal combination with the one weight `c` at `v` goes to the point `c • v`. -/
@[simp]
theorem weightedSum_single (v : E) (c : ℝ) : weightedSum E (Finsupp.single v c) = c • v := by
  simp [weightedSum]

/-- The point of a formal combination is the sum of its weighted points over any finite set
outside which the weights vanish. -/
theorem weightedSum_eq_sum {y : E →₀ ℝ} {s : Finset E} (hs : ∀ i, i ∉ s → y i = 0) :
    weightedSum E y = ∑ i ∈ s, y i • i := by
  have hsub : y.support ⊆ s := fun i hi => by
    by_contra h
    exact Finsupp.mem_support_iff.1 hi (hs i h)
  rw [weightedSum, Finsupp.linearCombination_apply,
    Finsupp.sum_of_support_subset y hsub (fun i a => a • id i) fun _ _ => zero_smul ℝ _]
  rfl

/-- In an affinely independent finite set, two families of weights with the same sum and the same
weighted sum of the points agree. -/
theorem eq_of_sum_smul_eq {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E))
    {w w' : E → ℝ} (h1 : ∑ i ∈ s, w i = ∑ i ∈ s, w' i)
    (h2 : ∑ i ∈ s, w i • i = ∑ i ∈ s, w' i • i) : ∀ i ∈ s, w i = w' i := by
  intro i hi
  have key := affineIndependent_iff.1 hs Finset.univ (fun j : s => w j - w' j) ?_ ?_ ⟨i, hi⟩
    (Finset.mem_univ _)
  · exact sub_eq_zero.1 key
  · rw [Finset.sum_coe_sort s fun j => w j - w' j, Finset.sum_sub_distrib, h1, sub_self]
  · rw [Finset.sum_coe_sort s fun j => (w j - w' j) • j]
    simp only [sub_smul, Finset.sum_sub_distrib, h2, sub_self]

variable [DecidableEq E]

/-- The weighted sum takes the convex hull of the basis vectors of the points of a finite set
onto the convex hull of the set. -/
theorem image_weightedSum_convexHull (s : Finset E) :
    weightedSum E '' convexHull ℝ
      ((s.image fun i => Finsupp.single i (1 : ℝ) : Finset (E →₀ ℝ)) : Set (E →₀ ℝ)) =
      convexHull ℝ (s : Set E) := by
  rw [(weightedSum E).image_convexHull, Finset.coe_image, Set.image_image]
  simp

/-- The weighted sum is injective on the polyhedron of the standard realisation of the abstract
complex under a simplicial complex: a point of the complex has only one family of barycentric
coordinates. -/
theorem injOn_weightedSum (K : SimplicialComplex ℝ E) :
    InjOn (weightedSum E) (onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex).space := by
  intro y hy y' hy' h
  obtain ⟨s, hs, h0, h1, hzero⟩ := (mem_space_onFinsupp _ y).1 hy
  obtain ⟨s', hs', h0', h1', hzero'⟩ := (mem_space_onFinsupp _ y').1 hy'
  rw [weightedSum_eq_sum hzero, weightedSum_eq_sum hzero'] at h
  have hx : ∑ i ∈ s, y i • i ∈ convexHull ℝ (s : Set E) ∩ convexHull ℝ (s' : Set E) := by
    refine ⟨(convex_convexHull ℝ _).sum_mem (fun i _ => h0 i) h1 fun i hi =>
      subset_convexHull ℝ _ hi, ?_⟩
    rw [h]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => h0' i) h1' fun i hi =>
      subset_convexHull ℝ _ hi
  have hx' := K.inter_subset_convexHull hs hs' hx
  rw [← Finset.coe_inter, Finset.mem_convexHull'] at hx'
  obtain ⟨w, -, hw1, hwx⟩ := hx'
  have hsum : ∀ t : Finset E, s ∩ s' ⊆ t →
      ∑ i ∈ t, (if i ∈ s ∩ s' then w i else 0) = 1 ∧
        ∑ i ∈ t, (if i ∈ s ∩ s' then w i else 0) • i = ∑ i ∈ s, y i • i := by
    intro t ht
    constructor
    · rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 ht, hw1]
    · simp only [ite_smul, zero_smul]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 ht, hwx]
  have e1 : ∀ i ∈ s, y i = if i ∈ s ∩ s' then w i else 0 :=
    eq_of_sum_smul_eq (K.indep hs) (h1.trans (hsum s Finset.inter_subset_left).1.symm)
      (hsum s Finset.inter_subset_left).2.symm
  have e2 : ∀ i ∈ s', y' i = if i ∈ s ∩ s' then w i else 0 :=
    eq_of_sum_smul_eq (K.indep hs') (h1'.trans (hsum s' Finset.inter_subset_right).1.symm)
      (h ▸ (hsum s' Finset.inter_subset_right).2.symm)
  ext i
  by_cases hi : i ∈ s <;> by_cases hi' : i ∈ s'
  · rw [e1 i hi, e2 i hi']
  · rw [e1 i hi, hzero' i hi', if_neg fun h => hi' (Finset.mem_inter.1 h).2]
  · rw [hzero i hi, e2 i hi', if_neg fun h => hi (Finset.mem_inter.1 h).1]
  · rw [hzero i hi, hzero' i hi']

/-- The weighted sum takes the polyhedron of the standard realisation of the abstract complex
under a simplicial complex onto the polyhedron of the complex. -/
theorem image_weightedSum_space (K : SimplicialComplex ℝ E) :
    weightedSum E '' (onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex).space = K.space := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨t, ht, hyt⟩ := mem_space_iff.1 hy
    obtain ⟨s, hs, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp ht
    exact mem_space_iff.2 ⟨s, hs, image_weightedSum_convexHull s ▸ mem_image_of_mem _ hyt⟩
  · intro hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
    rw [← image_weightedSum_convexHull s] at hxs
    obtain ⟨y, hy, rfl⟩ := hxs
    exact ⟨y, mem_space_iff.2 ⟨_, (image_single_mem_faces_onFinsupp _ s).2 hs, hy⟩, rfl⟩

/-- For each face `u` of a complex some affine map from the ambient space to the families of
weights returns, on the convex hull of `u`, the barycentric coordinates with respect to `u`. -/
theorem exists_affineMap_weights (K : SimplicialComplex ℝ E) {u : Finset E} (hu : u ∈ K.faces) :
    ∃ c : E →ᵃ[ℝ] (E →₀ ℝ), ∀ y ∈ convexHull ℝ
      ((u.image fun i => Finsupp.single i (1 : ℝ) : Finset (E →₀ ℝ)) : Set (E →₀ ℝ)),
      c (weightedSum E y) = y :=
  (convex_convexHull ℝ _).exists_affineMap_leftInverse_of_injOn (weightedSum E)
    ((injOn_weightedSum K).mono
      (convexHull_subset_space ((image_single_mem_faces_onFinsupp _ u).2 hu)))

end WeightedSum

end Geometry.SimplicialComplex
