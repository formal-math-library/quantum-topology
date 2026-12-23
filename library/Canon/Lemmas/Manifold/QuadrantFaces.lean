/-
The faces of the half-line and of the quadrant of the plane.
-/
import Canon.Geometry.Manifold.Corners.Face

/-!
# The half-line and the quadrant of the plane as manifolds with faces

The depth function, the connected faces and the boundary of the half-line `[0, ∞)` and of the
quadrant `[0, ∞)²`, with the model charts: the half-line has one connected face, its end point,
the quadrant has two, its axes, and both are manifolds with faces.
-/

open Set Topology Manifold ChartedSpace
open scoped ContDiff

noncomputable section

namespace QuadrantFaces

/-- The quadrant `[0, ∞)^m` is Hausdorff: it is a subspace of `ℝ^m`. -/
theorem t2Space_quadrant (m : ℕ) : T2Space (EuclideanQuadrant m) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin m) // ∀ i, 0 ≤ x i})

/-- The quadrant `[0, ∞)^m` is second countable: it is a subspace of `ℝ^m`. -/
theorem secondCountableTopology_quadrant (m : ℕ) :
    SecondCountableTopology (EuclideanQuadrant m) :=
  inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin m) // ∀ i, 0 ≤ x i})

/-- In `ℝ₊`, `x = 0` iff its coordinate vanishes. -/
theorem quadrantOne_eq_zero_iff (x : EuclideanQuadrant 1) : x = 0 ↔ x.1 0 = 0 := by
  constructor
  · rintro rfl
    rfl
  · intro h
    apply EuclideanQuadrant.ext
    ext i
    fin_cases i
    exact h

/-- The index of a point of `ℝ₊` is `1` if its coordinate vanishes and `0` otherwise. -/
theorem cornerIndex_quadrantOne (x : EuclideanQuadrant 1) :
    cornerIndex (m := 1) x = if x.1 0 = 0 then 1 else 0 := by
  simp only [cornerIndex, chartAt_self_eq, OpenPartialHomeomorph.cornerIndex,
    OpenPartialHomeomorph.refl_apply, id]
  split_ifs with h
  · rw [Finset.filter_true_of_mem fun i _ => by rwa [Subsingleton.elim i 0]]
    simp
  · rw [Finset.filter_false_of_mem fun i _ => by rwa [Subsingleton.elim i 0]]
    simp

/-- `c(0) = 1` in `ℝ₊`. -/
theorem cornerIndex_quadrantOne_zero : cornerIndex (m := 1) (0 : EuclideanQuadrant 1) = 1 := by
  rw [cornerIndex_quadrantOne, if_pos ((quadrantOne_eq_zero_iff 0).1 rfl)]

/-- `c(x) = 0` in `ℝ₊` for `x ≠ 0`. -/
theorem cornerIndex_quadrantOne_of_ne {x : EuclideanQuadrant 1} (h : x ≠ 0) :
    cornerIndex (m := 1) x = 0 := by
  rw [cornerIndex_quadrantOne, if_neg ((quadrantOne_eq_zero_iff x).not.1 h)]

/-- The stratum `{c = 1}` of `ℝ₊` is `{0}`. -/
theorem cornerIndex_eq_one_quadrantOne :
    {y : EuclideanQuadrant 1 | cornerIndex (m := 1) y = 1} = {0} := by
  ext y
  show cornerIndex (m := 1) y = 1 ↔ y = 0
  by_cases h : y = 0
  · subst h
    exact ⟨fun _ => rfl, fun _ => cornerIndex_quadrantOne_zero⟩
  · rw [cornerIndex_quadrantOne_of_ne h]
    exact ⟨fun h' => absurd h' (by decide), fun h' => absurd h' h⟩

/-- The connected faces of `ℝ₊` are the single face `{0}`. -/
theorem connectedFaces_quadrantOne :
    connectedFaces (m := 1) (EuclideanQuadrant 1) = {{0}} := by
  have := t2Space_quadrant 1
  have hC : connectedComponentIn ({0} : Set (EuclideanQuadrant 1)) 0 = {0} :=
    Subset.antisymm (connectedComponentIn_subset _ _)
      (singleton_subset_iff.2 (mem_connectedComponentIn rfl))
  ext F
  show (∃ x : EuclideanQuadrant 1, cornerIndex (m := 1) x = 1 ∧
    F = closure (connectedComponentIn {y : EuclideanQuadrant 1 | cornerIndex (m := 1) y = 1} x)) ↔
      F = {0}
  rw [cornerIndex_eq_one_quadrantOne]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx0 : x ∈ ({0} : Set (EuclideanQuadrant 1)) := cornerIndex_eq_one_quadrantOne ▸ hx
    rw [mem_singleton_iff.1 hx0, hC, closure_singleton]
  · rintro rfl
    exact ⟨0, cornerIndex_quadrantOne_zero, by rw [hC, closure_singleton]⟩

/-- The index of a point of `ℝᵐ₊` is the number of its zero coordinates. -/
theorem cornerIndex_quadrant {m : ℕ} (x : EuclideanQuadrant m) :
    cornerIndex (m := m) x = (Finset.univ.filter fun i => x.1 i = 0).card := by
  simp only [cornerIndex, chartAt_self_eq, OpenPartialHomeomorph.cornerIndex,
    OpenPartialHomeomorph.refl_apply, id]

/-- Two distinct indices of `Fin 2` exhaust it. -/
theorem fin_two_eq_or {k l : Fin 2} (h : k ≠ l) (i : Fin 2) : i = k ∨ i = l := by
  revert k l i
  decide

/-- The face `{xₗ = 0}` of `ℝ²₊`. -/
def quadrantTwoFace (l : Fin 2) : Set (EuclideanQuadrant 2) := {x | x.1 l = 0}

/-- The point `max t 0 • eₖ` of `ℝ²₊`. -/
def quadrantTwoRay (k : Fin 2) (t : ℝ) : EuclideanQuadrant 2 :=
  ⟨max t 0 • EuclideanSpace.single k (1 : ℝ), fun i => by
    by_cases h : i = k
    · subst h
      simp
    · simp [h]⟩

/-- The ray `quadrantTwoRay k` is continuous. -/
theorem continuous_quadrantTwoRay (k : Fin 2) : Continuous (quadrantTwoRay k) :=
  Continuous.subtype_mk (by fun_prop) _

/-- The coordinate of index `k` of `quadrantTwoRay k t` is `max t 0`. -/
theorem quadrantTwoRay_apply_self (k : Fin 2) (t : ℝ) : (quadrantTwoRay k t).1 k = max t 0 := by
  simp [quadrantTwoRay]

/-- The coordinate of index `l ≠ k` of `quadrantTwoRay k t` is zero. -/
theorem quadrantTwoRay_apply_of_ne {k l : Fin 2} (h : k ≠ l) (t : ℝ) :
    (quadrantTwoRay k t).1 l = 0 := by
  simp [quadrantTwoRay, h.symm]

/-- A point of the face `{xₗ = 0}` lies on the ray along `eₖ`, `k ≠ l`. -/
theorem quadrantTwoRay_eq {k l : Fin 2} (h : k ≠ l) {y : EuclideanQuadrant 2} (hy : y.1 l = 0) :
    quadrantTwoRay k (y.1 k) = y := by
  apply EuclideanQuadrant.ext
  ext i
  rcases fin_two_eq_or h i with rfl | rfl
  · rw [quadrantTwoRay_apply_self, max_eq_left (y.2 i)]
  · rw [quadrantTwoRay_apply_of_ne h, hy]

/-- Each coordinate is a continuous function on the quadrant `ℝ²₊`. -/
theorem continuous_quadrantTwo_apply (k : Fin 2) :
    Continuous fun y : EuclideanQuadrant 2 => y.1 k := by
  fun_prop

/-- The index of a point of `ℝ²₊`, counted through two distinct indices. -/
theorem cornerIndex_quadrantTwo {k l : Fin 2} (h : k ≠ l) (x : EuclideanQuadrant 2) :
    cornerIndex (m := 2) x = (if x.1 k = 0 then 1 else 0) + (if x.1 l = 0 then 1 else 0) := by
  have hu : (Finset.univ : Finset (Fin 2)) = {k, l} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact fin_two_eq_or h i
  rw [cornerIndex_quadrant, Finset.card_filter, hu, Finset.sum_pair h]

/-- The open ray `{xₗ = 0, xₖ > 0}` of the stratum `{c = 1}` of `ℝ²₊`. -/
theorem cornerIndex_eq_one_and_iff {k l : Fin 2} (h : k ≠ l) (x : EuclideanQuadrant 2) :
    cornerIndex (m := 2) x = 1 ∧ x.1 l = 0 ↔ x.1 l = 0 ∧ 0 < x.1 k := by
  rw [cornerIndex_quadrantTwo h]
  constructor
  · rintro ⟨hc, hl⟩
    refine ⟨hl, lt_of_le_of_ne (x.2 k) fun hk => ?_⟩
    rw [if_pos hk.symm, if_pos hl] at hc
    exact absurd hc (by decide)
  · rintro ⟨hl, hk⟩
    rw [if_neg hk.ne', if_pos hl]
    exact ⟨rfl, hl⟩

/-- The stratum `{c = 1}` of `ℝ²₊` is the union of the two open rays. -/
theorem cornerIndex_eq_one_subset {k l : Fin 2} (h : k ≠ l) :
    {y : EuclideanQuadrant 2 | cornerIndex (m := 2) y = 1} ⊆
      {y | y.1 l = 0 ∧ 0 < y.1 k} ∪ {y | y.1 k = 0 ∧ 0 < y.1 l} := by
  intro y hy
  by_cases hl : y.1 l = 0
  · exact Or.inl ((cornerIndex_eq_one_and_iff h y).1 ⟨hy, hl⟩)
  · have hk : y.1 k = 0 := by
      by_contra hk
      have hy' : cornerIndex (m := 2) y = 1 := hy
      rw [cornerIndex_quadrantTwo h, if_neg hk, if_neg hl] at hy'
      exact absurd hy' (by decide)
    exact Or.inr ((cornerIndex_eq_one_and_iff h.symm y).1 ⟨hy, hk⟩)

/-- The open ray `{xₗ = 0, xₖ > 0}` is the image of `(0, ∞)`. -/
theorem quadrantTwo_openRay_eq {k l : Fin 2} (h : k ≠ l) :
    {y : EuclideanQuadrant 2 | y.1 l = 0 ∧ 0 < y.1 k} = quadrantTwoRay k '' Ioi 0 := by
  ext y
  constructor
  · rintro ⟨hl, hk⟩
    exact ⟨y.1 k, hk, quadrantTwoRay_eq h hl⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨quadrantTwoRay_apply_of_ne h t, ?_⟩
    rw [quadrantTwoRay_apply_self, max_eq_left (le_of_lt ht)]
    exact ht

/-- The connected component of the stratum `{c = 1}` at a point of the open ray
`{xₗ = 0, xₖ > 0}` is that ray. -/
theorem connectedComponentIn_quadrantTwo {k l : Fin 2} (h : k ≠ l) {x : EuclideanQuadrant 2}
    (hx : x.1 l = 0 ∧ 0 < x.1 k) :
    connectedComponentIn {y : EuclideanQuadrant 2 | cornerIndex (m := 2) y = 1} x =
      {y | y.1 l = 0 ∧ 0 < y.1 k} := by
  have hxS : x ∈ {y : EuclideanQuadrant 2 | cornerIndex (m := 2) y = 1} :=
    ((cornerIndex_eq_one_and_iff h x).2 hx).1
  apply Subset.antisymm
  · have hC := isPreconnected_connectedComponentIn (F := {y : EuclideanQuadrant 2 |
      cornerIndex (m := 2) y = 1}) (x := x)
    have hsub := connectedComponentIn_subset {y : EuclideanQuadrant 2 |
      cornerIndex (m := 2) y = 1} x
    have hcov : connectedComponentIn {y : EuclideanQuadrant 2 | cornerIndex (m := 2) y = 1} x ⊆
        {y | 0 < y.1 k} ∪ {y | 0 < y.1 l} := by
      intro y hy
      rcases cornerIndex_eq_one_subset h (hsub hy) with hA | hA
      · exact Or.inl hA.2
      · exact Or.inr hA.2
    have hdisj : connectedComponentIn {y : EuclideanQuadrant 2 | cornerIndex (m := 2) y = 1} x ∩
        ({y | 0 < y.1 k} ∩ {y | 0 < y.1 l}) = ∅ := by
      ext y
      simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨hy, hk, hl⟩
      rcases cornerIndex_eq_one_subset h (hsub hy) with hA | hA
      · exact hl.ne' hA.1
      · exact hk.ne' hA.1
    rcases isPreconnected_iff_subset_of_disjoint.1 hC {y | 0 < y.1 k} {y | 0 < y.1 l}
        (isOpen_lt continuous_const (continuous_quadrantTwo_apply k))
        (isOpen_lt continuous_const (continuous_quadrantTwo_apply l)) hcov hdisj with hu | hv
    · intro y hy
      rcases cornerIndex_eq_one_subset h (hsub hy) with hA | hA
      · exact hA
      · exact absurd hA.1 (hu hy).ne'
    · exact absurd hx.1 (hv (mem_connectedComponentIn hxS)).ne'
  · refine IsPreconnected.subset_connectedComponentIn ?_ hx fun y hy =>
      ((cornerIndex_eq_one_and_iff h y).2 hy).1
    rw [quadrantTwo_openRay_eq h]
    exact isPreconnected_Ioi.image _ (continuous_quadrantTwoRay k).continuousOn

/-- The closure of the open ray `{xₗ = 0, xₖ > 0}` is the face `{xₗ = 0}`. -/
theorem closure_quadrantTwo_openRay {k l : Fin 2} (h : k ≠ l) :
    closure {y : EuclideanQuadrant 2 | y.1 l = 0 ∧ 0 < y.1 k} = quadrantTwoFace l := by
  apply Subset.antisymm
  · exact closure_minimal (fun y hy => hy.1)
      (isClosed_eq (continuous_quadrantTwo_apply l) continuous_const)
  · intro y hy
    rw [quadrantTwo_openRay_eq h]
    refine image_closure_subset_closure_image (continuous_quadrantTwoRay k) ?_
    refine ⟨y.1 k, ?_, quadrantTwoRay_eq h hy⟩
    rw [closure_Ioi]
    exact y.2 k

/-- The connected faces of `ℝ²₊` are the two coordinate faces. -/
theorem connectedFaces_quadrantTwo :
    connectedFaces (m := 2) (EuclideanQuadrant 2) = {quadrantTwoFace 0, quadrantTwoFace 1} := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  ext F
  show (∃ x : EuclideanQuadrant 2, cornerIndex (m := 2) x = 1 ∧ F = closure
    (connectedComponentIn {y : EuclideanQuadrant 2 | cornerIndex (m := 2) y = 1} x)) ↔ _
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases cornerIndex_eq_one_subset h10 hx with hA | hA
    · rw [connectedComponentIn_quadrantTwo h10 hA, closure_quadrantTwo_openRay h10]
      exact Or.inl rfl
    · rw [connectedComponentIn_quadrantTwo h10.symm hA, closure_quadrantTwo_openRay h10.symm]
      exact Or.inr rfl
  · have hray : ∀ {k l : Fin 2}, k ≠ l → quadrantTwoRay k 1 ∈
        {y : EuclideanQuadrant 2 | y.1 l = 0 ∧ 0 < y.1 k} := fun {k l} h =>
      ⟨quadrantTwoRay_apply_of_ne h 1, by rw [quadrantTwoRay_apply_self]; norm_num⟩
    rintro (rfl | rfl)
    · refine ⟨quadrantTwoRay 1 1, ((cornerIndex_eq_one_and_iff h10 _).2 (hray h10)).1, ?_⟩
      rw [connectedComponentIn_quadrantTwo h10 (hray h10), closure_quadrantTwo_openRay h10]
    · refine ⟨quadrantTwoRay 0 1,
        ((cornerIndex_eq_one_and_iff h10.symm _).2 (hray h10.symm)).1, ?_⟩
      rw [connectedComponentIn_quadrantTwo h10.symm (hray h10.symm),
        closure_quadrantTwo_openRay h10.symm]

/-- The point `eₖ` lies on the face `{xₗ = 0}`, `k ≠ l`, and not on `{xₖ = 0}`. -/
theorem quadrantTwoRay_one_mem {k l : Fin 2} (h : k ≠ l) :
    quadrantTwoRay k 1 ∈ quadrantTwoFace l ∧ quadrantTwoRay k 1 ∉ quadrantTwoFace k := by
  refine ⟨quadrantTwoRay_apply_of_ne h 1, fun hk => ?_⟩
  have hk' : (quadrantTwoRay k 1).1 k = 0 := hk
  rw [quadrantTwoRay_apply_self] at hk'
  norm_num at hk'

/-- The two faces of `ℝ²₊` differ. -/
theorem quadrantTwoFace_zero_ne_one : quadrantTwoFace 0 ≠ quadrantTwoFace 1 := fun h =>
  (quadrantTwoRay_one_mem (k := 1) (l := 0) (by decide)).2 (h ▸ (quadrantTwoRay_one_mem
    (k := 1) (l := 0) (by decide)).1)

open Classical in
/-- The number of elements of `{a, b}` (`a ≠ b`) containing a point. -/
theorem encard_sep_pair {α : Type*} {a b : Set α} (hab : a ≠ b) (x : α) :
    {F ∈ ({a, b} : Set (Set α)) | x ∈ F}.encard =
      (if x ∈ a then 1 else 0) + (if x ∈ b then 1 else 0) := by
  by_cases ha : x ∈ a <;> by_cases hb : x ∈ b <;> simp only [ha, hb, if_true, if_false]
  · have : {F ∈ ({a, b} : Set (Set α)) | x ∈ F} = {a, b} := by
      ext F
      exact ⟨fun h => h.1, fun h => ⟨h, by rcases h with rfl | rfl <;> assumption⟩⟩
    rw [this, encard_pair hab]
    norm_num
  · have : {F ∈ ({a, b} : Set (Set α)) | x ∈ F} = {a} := by
      ext F
      simp only [mem_insert_iff, mem_singleton_iff]
      exact ⟨fun ⟨h, hx⟩ => h.resolve_right (by rintro rfl; exact hb hx),
        fun h => ⟨Or.inl h, by rw [h]; exact ha⟩⟩
    rw [this, encard_singleton]
    norm_num
  · have : {F ∈ ({a, b} : Set (Set α)) | x ∈ F} = {b} := by
      ext F
      simp only [mem_insert_iff, mem_singleton_iff]
      exact ⟨fun ⟨h, hx⟩ => h.resolve_left (by rintro rfl; exact ha hx),
        fun h => ⟨Or.inr h, by rw [h]; exact hb⟩⟩
    rw [this, encard_singleton]
    norm_num
  · have : {F ∈ ({a, b} : Set (Set α)) | x ∈ F} = ∅ := by
      ext F
      simp only [mem_insert_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]
      rintro ⟨rfl | rfl, hx⟩
      exacts [ha hx, hb hx]
    rw [this, encard_empty]
    norm_num

/-- The quadrant `[0, ∞)²` is a manifold with faces: its corner lies in both axes. -/
theorem isManifoldWithFaces_quadrantTwo :
    IsManifoldWithFaces (m := 2) (EuclideanQuadrant 2) := by
  refine ⟨t2Space_quadrant 2, secondCountableTopology_quadrant 2, inferInstance, fun x => ?_⟩
  rw [connectedFaces_quadrantTwo, encard_sep_pair quadrantTwoFace_zero_ne_one,
    cornerIndex_quadrantTwo (k := 0) (l := 1) (by decide)]
  by_cases h0 : x.1 0 = 0 <;> by_cases h1 : x.1 1 = 0 <;>
    first
    | (simp [quadrantTwoFace, h0, h1]; done)
    | (simp [quadrantTwoFace, h0, h1]; norm_num)

/-- The half-line `[0, ∞)` is a manifold with faces: its end point is its one connected
face. -/
theorem isManifoldWithFaces_quadrantOne :
    IsManifoldWithFaces (m := 1) (EuclideanQuadrant 1) := by
  refine ⟨t2Space_quadrant 1, secondCountableTopology_quadrant 1, inferInstance, fun x => ?_⟩
  rw [connectedFaces_quadrantOne]
  by_cases h : x = 0
  · subst h
    rw [cornerIndex_quadrantOne_zero]
    have : {F ∈ ({{0}} : Set (Set (EuclideanQuadrant 1))) | (0 : EuclideanQuadrant 1) ∈ F} =
        {{0}} := by
      ext F
      simp only [mem_singleton_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, by rw [h]; exact mem_singleton _⟩⟩
    rw [this, encard_singleton]
    norm_num
  · rw [cornerIndex_quadrantOne_of_ne h]
    have : {F ∈ ({{0}} : Set (Set (EuclideanQuadrant 1))) | x ∈ F} = ∅ := by
      ext F
      simp only [mem_singleton_iff, mem_empty_iff_false, iff_false]
      rintro ⟨rfl, hx⟩
      exact h hx
    rw [this, encard_empty]
    norm_num

/-- The boundary of the half-line `[0, ∞)` is its end point. -/
theorem boundary_quadrantOne :
    (modelWithCornersEuclideanQuadrant 1).boundary (EuclideanQuadrant 1) = {0} := by
  ext x
  have hI : (modelWithCornersEuclideanQuadrant 1).IsInteriorPoint x ↔ 0 < x.1 0 := by
    rw [ModelWithCorners.IsInteriorPoint, extChartAt_self_apply]
    change x.1 ∈ interior (range (Subtype.val : EuclideanQuadrant 1 → _)) ↔ _
    rw [range_euclideanQuadrant, interior_euclideanQuadrant]
    simp [Fin.forall_fin_one]
  change (modelWithCornersEuclideanQuadrant 1).IsBoundaryPoint x ↔ x = 0
  rw [← not_iff_not, ← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, hI,
    quadrantOne_eq_zero_iff]
  exact ⟨fun h h' => h.ne' h', fun h => lt_of_le_of_ne (x.2 0) (Ne.symm h)⟩

end QuadrantFaces

end
