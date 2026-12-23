/-
The join structure around a full subpolyhedron of a simplicial complex.
-/
import Canon.Lemmas.RegularNeighbourhood.Coordinates

/-!
# The join structure around a full subpolyhedron

Let the polyhedron of a finite simplicial complex `K` be a neighbourhood of `X`, and let `X` be the
polyhedron of a full subcomplex.  Each point of `K` is a mean of a point of `X` and a point of the
simplices without vertices in `X`; its weight is the factor of the first.  The weight is one on `X`
and zero on the opposite simplices and off `K`, and it is continuous on the whole space.  Near each
point it is affine in the direction of the join line of the point.

## Main definitions and results

* `ComparisonTheorems.RegularNeighbourhood.IsFullNeighbourhood K X`: the setting.
* `ComparisonTheorems.RegularNeighbourhood.weight K X x`: the total barycentric coordinate of `x` at the
  vertices in `X`.
* `ComparisonTheorems.RegularNeighbourhood.part K X x`: the part of `x` that comes from these vertices.
* `ComparisonTheorems.RegularNeighbourhood.IsFullNeighbourhood.continuous_weight`: continuity.
* `ComparisonTheorems.RegularNeighbourhood.IsFullNeighbourhood.eventually_weight_add`: local linearity.
-/

noncomputable section

open Geometry Geometry.SimplicialComplex Set Filter Topology

namespace ComparisonTheorems.RegularNeighbourhood

section Algebra

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {K : SimplicialComplex ℝ E} {s : Finset E}
  {x y : E} {t : E →₀ ℝ}

/-- Weights of sum one on some of the vertices of the simplex of a point are barycentric
coordinates. -/
theorem coord_weightedSum_of_subset (hx : x ∈ K.space) (ht : t.support ⊆ (coord K x).support)
    (h0 : ∀ v, 0 ≤ t v) (h1 : coordSum E t = 1) :
    weightedSum E t ∈ K.space ∧ coord K (weightedSum E t) = t := by
  have hne : t.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, Finsupp.support_eq_empty]
    rintro rfl
    simp at h1
  have hs := K.down_closed (coord_spec hx).1 ht hne
  have h := coord_weightedSum hs h0 h1
  refine ⟨?_, h⟩
  by_contra hn
  rw [coord_of_notMem hn] at h
  simp [← h] at h1

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : SimplicialComplex ℝ E} {X : Set E} {x v : E}

/-- A single coordinate is continuous on the polyhedron. -/
theorem continuousOn_coord_apply (hK : K.faces.Finite) (v : E) :
    ContinuousOn (fun x => coord K x v) K.space := by
  classical
  refine (continuousOn_coord hK (Pi.single v (1 : ℝ))).congr fun x _ => ?_
  beta_reduce
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_eq_single v]
  · simp
  · intro w _ hw
    simp [hw]
  · intro hv
    simp [Finsupp.notMem_support_iff.1 hv]

/-- A point whose simplex has a vertex in the interior of the polyhedron lies in the interior
itself. -/
theorem mem_interior_space (hK : K.faces.Finite) (hv : v ∈ interior K.space)
    (hx : coord K x v ≠ 0) : x ∈ interior K.space := by
  classical
  have hxK : x ∈ K.space := by
    by_contra h
    simp [coord_of_notMem h] at hx
  have hpos : 0 < coord K x v := (coord_nonneg K x v).lt_of_ne' hx
  have hvs : v ∈ (coord K x).support := Finsupp.mem_support_iff.2 hx
  have hs := (coord_spec hxK).1
  have hvK : v ∈ K.vertices :=
    K.down_closed hs (Finset.singleton_subset_iff.2 hvs) (Finset.singleton_nonempty v)
  -- move the point towards the vertex, into the interior
  obtain ⟨r, ⟨hr0, hr1⟩, hr⟩ : ∃ r ∈ Ioo (0 : ℝ) 1, (1 - r) • v + r • x ∈ interior K.space := by
    have hc : Tendsto (fun r : ℝ => (1 - r) • v + r • x) (𝓝[>] 0) (𝓝 v) := by
      have : Continuous fun r : ℝ => (1 - r) • v + r • x := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ((hc.eventually (isOpen_interior.mem_nhds hv)).and
      (Ioo_mem_nhdsGT one_pos)).exists.imp fun r h => ⟨h.2, h.1⟩
  have hcz : coord K ((1 - r) • v + r • x) v = 1 - r + r * coord K x v := by
    rw [coord_combo hs (subset_convexHull ℝ _ hvs) (mem_convexHull_support_coord hxK)
      (by linarith) hr0.le (by ring), coord_vertex hvK]
    simp
  -- the coordinate at the vertex stays large for all nearby points
  have hcont : ContinuousAt (fun y => coord K ((1 - r) • v + r • y) v) x :=
    ((continuousOn_coord_apply hK v).continuousAt (mem_interior_iff_mem_nhds.1 hr)).comp
      (f := fun y => (1 - r) • v + r • y) (by fun_prop)
  have hnear : ∀ᶠ y in 𝓝 x, 1 - r < coord K ((1 - r) • v + r • y) v :=
    hcont.eventually_const_lt (by beta_reduce; rw [hcz]; linarith [mul_pos hr0 hpos])
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [hnear] with y hy
  set z := (1 - r) • v + r • y with hz
  have hzK : z ∈ K.space := by
    by_contra h
    rw [coord_of_notMem h, Finsupp.zero_apply] at hy
    linarith
  obtain ⟨-, hz1, hz2⟩ := coord_spec hzK
  set t := r⁻¹ • (coord K z - Finsupp.single v (1 - r)) with ht
  have htv : ∀ w, t w = r⁻¹ * (coord K z w - if v = w then 1 - r else 0) := fun w => by
    rw [ht, Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.single_apply, smul_eq_mul]
  have h := coord_weightedSum_of_subset (t := t) hzK ?_ ?_ ?_
  · have he : weightedSum E t = y := by
      rw [ht, map_smul, map_sub, hz2, weightedSum_single, hz, add_sub_cancel_left, smul_smul,
        inv_mul_cancel₀ hr0.ne', one_smul]
    exact he ▸ h.1
  · intro w hw
    rw [Finsupp.mem_support_iff] at hw ⊢
    intro h0
    rw [htv, h0] at hw
    split_ifs at hw with hvw
    · subst hvw
      linarith
    · simp at hw
  · intro w
    rw [htv]
    refine mul_nonneg (inv_nonneg.2 hr0.le) ?_
    split_ifs with hvw
    · subst hvw
      linarith
    · simpa using coord_nonneg K z w
  · rw [ht, map_smul, map_sub, hz1, coordSum_single, sub_sub_cancel, smul_eq_mul,
      inv_mul_cancel₀ hr0.ne']

/-- Let the polyhedron of a finite complex be a neighbourhood of `X`.  A map of the vertices which
is zero outside `X` has an affine extension over the simplices that is continuous on the whole
space, where it is zero off the polyhedron. -/
theorem continuous_linearCombination_coord (hK : K.faces.Finite) (hKX : K.space ∈ 𝓝ˢ X)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ∀ v ∉ X, f v = 0) :
    Continuous fun x => Finsupp.linearCombination ℝ f (coord K x) := by
  have hcl : IsClosed K.space :=
    hK.isClosed_biUnion fun s _ => s.finite_toSet.isClosed_convexHull ℝ
  have hout : ContinuousOn (fun x => Finsupp.linearCombination ℝ f (coord K x))
      (interior K.space)ᶜ := by
    refine continuousOn_const (c := 0).congr fun x hx => ?_
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_eq_zero fun v hv => ?_
    rw [hf v fun hvX => hx (mem_interior_space hK (subset_interior_iff_mem_nhdsSet.2 hKX hvX)
      (Finsupp.mem_support_iff.1 hv)), smul_zero]
  have h := (continuousOn_coord hK f).union_of_isClosed hout hcl isOpen_interior.isClosed_compl
  rwa [show K.space ∪ (interior K.space)ᶜ = univ from eq_univ_of_forall fun x =>
    or_iff_not_imp_left.2 fun hx hx' => hx (interior_subset hx'), continuousOn_univ] at h

/-! ### The join coordinate -/

omit [FiniteDimensional ℝ E]

/-- The polyhedron of the finite complex `K` is a neighbourhood of `X`, and `X` is the polyhedron of
a full subcomplex: a point of `K` lies in `X` when all vertices of its simplex do. -/
structure IsFullNeighbourhood (K : SimplicialComplex ℝ E) (X : Set E) : Prop where
  /-- The complex is finite. -/
  finite : K.faces.Finite
  /-- Its polyhedron is a neighbourhood of `X`. -/
  mem_nhdsSet : K.space ∈ 𝓝ˢ X
  /-- The set `X` is a full subcomplex. -/
  mem_iff : ∀ x ∈ K.space, x ∈ X ↔ ∀ v ∈ (coord K x).support, v ∈ X

/-- The total weight of a point at the vertices in `X`. -/
def weight (K : SimplicialComplex ℝ E) (X : Set E) (x : E) : ℝ :=
  Finsupp.linearCombination ℝ (X.indicator 1 : E → ℝ) (coord K x)

/-- The part of a point that comes from the vertices in `X`. -/
def part (K : SimplicialComplex ℝ E) (X : Set E) (x : E) : E :=
  Finsupp.linearCombination ℝ (X.indicator id) (coord K x)

open Classical in
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Sums over the vertices in `X`. -/
theorem linearCombination_filter {F : Type*} [AddCommGroup F] [Module ℝ F] (f : E → F)
    (t : E →₀ ℝ) : Finsupp.linearCombination ℝ f (t.filter (· ∈ X)) =
      Finsupp.linearCombination ℝ (X.indicator f) t := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum_filter_index,
    Finsupp.support_filter, Finset.sum_filter, Finsupp.sum]
  exact Finset.sum_congr rfl fun v _ => by by_cases hv : v ∈ X <;> simp [hv]

open Classical in
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Sums over the vertices in `X`, when the weights in `X` are multiplied by one factor and the
others by a second one. -/
theorem linearCombination_rescale {F : Type*} [AddCommGroup F] [Module ℝ F] (f : E → F)
    (t : E →₀ ℝ) (α β : ℝ) : Finsupp.linearCombination ℝ (X.indicator f)
      (α • t.filter (· ∈ X) + β • (t - t.filter (· ∈ X))) =
      α • Finsupp.linearCombination ℝ (X.indicator f) t := by
  rw [map_add, map_smul, map_smul, map_sub, linearCombination_filter, indicator_indicator,
    inter_self, sub_self, smul_zero, add_zero]

open Classical in
/-- Points on the join line of a point: the weights at the vertices in `X` are multiplied by one
factor and those at the others by a second one. -/
theorem coord_rescale {α β : ℝ} (hx : x ∈ K.space) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h : α * weight K X x + β * (1 - weight K X x) = 1) :
    α • part K X x + β • (x - part K X x) ∈ K.space ∧
      coord K (α • part K X x + β • (x - part K X x)) =
        α • (coord K x).filter (· ∈ X) + β • (coord K x - (coord K x).filter (· ∈ X)) := by
  obtain ⟨-, h1, h2⟩ := coord_spec hx
  have huv : ∀ v, (coord K x).filter (· ∈ X) v = if v ∈ X then coord K x v else 0 :=
    fun v => Finsupp.filter_apply _ _ _
  have hw : coordSum E ((coord K x).filter (· ∈ X)) = weight K X x :=
    linearCombination_filter (fun _ => (1 : ℝ)) _
  have hp : weightedSum E ((coord K x).filter (· ∈ X)) = part K X x :=
    linearCombination_filter id _
  have hx' := coord_weightedSum_of_subset
    (t := α • (coord K x).filter (· ∈ X) + β • (coord K x - (coord K x).filter (· ∈ X))) hx
    (fun v hv => ?_) (fun v => ?_)
    (by rw [map_add, map_smul, map_smul, map_sub, hw, h1, smul_eq_mul, smul_eq_mul, h])
  · rwa [map_add, map_smul, map_smul, map_sub, hp, h2] at hx'
  · rw [Finsupp.mem_support_iff] at hv ⊢
    intro h0
    simp [huv, h0] at hv
  · have := coord_nonneg K x v
    by_cases hv : v ∈ X <;> simp [huv, hv] <;> positivity

/-- The weight and the part in `X` of the points on a join line. -/
theorem weight_part_rescale {α β : ℝ} (hx : x ∈ K.space) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h : α * weight K X x + β * (1 - weight K X x) = 1) :
    weight K X (α • part K X x + β • (x - part K X x)) = α * weight K X x ∧
      part K X (α • part K X x + β • (x - part K X x)) = α • part K X x := by
  classical
  constructor
  · rw [weight, (coord_rescale hx hα hβ h).2, linearCombination_rescale]
    rfl
  · rw [part, (coord_rescale hx hα hβ h).2, linearCombination_rescale]
    rfl

/-- The points on a join line have the same vertices. -/
theorem support_coord_rescale {α β : ℝ} (hx : x ∈ K.space) (hα : 0 < α) (hβ : 0 < β)
    (h : α * weight K X x + β * (1 - weight K X x) = 1) :
    (coord K (α • part K X x + β • (x - part K X x))).support = (coord K x).support := by
  classical
  ext v
  rw [(coord_rescale hx hα.le hβ.le h).2, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
  by_cases hv : v ∈ X <;> simp [hv, hα.ne', hβ.ne']

/-- The weight is zero off the polyhedron. -/
theorem weight_of_notMem (hx : x ∉ K.space) : weight K X x = 0 := by
  rw [weight, coord_of_notMem hx, map_zero]

/-- The weight is a sum of coordinates. -/
theorem weight_eq_sum (K : SimplicialComplex ℝ E) (X : Set E) (x : E) :
    weight K X x = ∑ v ∈ (coord K x).support, X.indicator (coord K x) v := by
  rw [weight, Finsupp.linearCombination_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun v _ => by by_cases hv : v ∈ X <;> simp [hv]

/-- The weight is nonnegative. -/
theorem weight_nonneg (K : SimplicialComplex ℝ E) (X : Set E) (x : E) : 0 ≤ weight K X x := by
  rw [weight_eq_sum]
  exact Finset.sum_nonneg fun v _ => indicator_nonneg (fun v _ => coord_nonneg K x v) v

/-- A point of positive weight has a vertex in `X`. -/
theorem weight_eq_zero_iff : weight K X x = 0 ↔ ∀ v ∈ (coord K x).support, v ∉ X := by
  rw [weight_eq_sum, Finset.sum_eq_zero_iff_of_nonneg fun v _ =>
    indicator_nonneg (fun v _ => coord_nonneg K x v) v]
  refine forall₂_congr fun v hv => ?_
  rw [indicator_apply_eq_zero]
  exact imp_congr_right fun _ => iff_false_intro (Finsupp.mem_support_iff.1 hv)

/-- The weight is at most one. -/
theorem weight_le_one (K : SimplicialComplex ℝ E) (X : Set E) (x : E) : weight K X x ≤ 1 := by
  by_cases hx : x ∈ K.space
  · rw [weight_eq_sum, ← (coord_spec hx).2.1,
      coordSum_eq_sum fun v hv => Finsupp.notMem_support_iff.1 hv]
    exact Finset.sum_le_sum fun v _ => indicator_le_self' (fun v _ => coord_nonneg K x v) v
  · rw [weight_of_notMem hx]
    exact zero_le_one

/-- A point of weight one has all vertices in `X`. -/
theorem weight_eq_one_iff : weight K X x = 1 ↔ x ∈ K.space ∧ ∀ v ∈ (coord K x).support, v ∈ X := by
  by_cases hx : x ∈ K.space
  · rw [weight_eq_sum, ← (coord_spec hx).2.1,
      coordSum_eq_sum fun v hv => Finsupp.notMem_support_iff.1 hv,
      Finset.sum_eq_sum_iff_of_le fun v _ =>
        indicator_le_self' (fun v _ => coord_nonneg K x v) v]
    simp only [hx, true_and]
    refine forall₂_congr fun v hv => ?_
    by_cases hvX : v ∈ X
    · simp [hvX]
    · simp [hvX, (Finsupp.mem_support_iff.1 hv).symm]
  · simp [weight_of_notMem hx, hx]

/-- A point of weight zero has no part in `X`. -/
theorem part_eq_zero (hx : weight K X x = 0) : part K X x = 0 := by
  rw [part, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun v hv => ?_
  rw [indicator_of_notMem (weight_eq_zero_iff.1 hx v hv), smul_zero]

/-- A point of weight one is its part in `X`. -/
theorem part_eq_self (hx : weight K X x = 1) : part K X x = x := by
  obtain ⟨hxK, hx⟩ := weight_eq_one_iff.1 hx
  conv_rhs => rw [← (coord_spec hxK).2.2,
    weightedSum_eq_sum fun v hv => Finsupp.notMem_support_iff.1 hv]
  rw [part, Finsupp.linearCombination_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun v hv => by rw [indicator_of_mem (hx v hv), id]

/-- The points of weight one are those of `X`. -/
theorem IsFullNeighbourhood.weight_eq_one_iff (h : IsFullNeighbourhood K X) :
    weight K X x = 1 ↔ x ∈ X := by
  rw [RegularNeighbourhood.weight_eq_one_iff]
  exact ⟨fun hx => (h.mem_iff x hx.1).2 hx.2, fun hx =>
    have hxK := subset_of_mem_nhdsSet h.mem_nhdsSet hx
    ⟨hxK, (h.mem_iff x hxK).1 hx⟩⟩

variable [FiniteDimensional ℝ E]

/-- The weight is continuous on the whole space. -/
theorem IsFullNeighbourhood.continuous_weight (h : IsFullNeighbourhood K X) :
    Continuous (weight K X) :=
  continuous_linearCombination_coord h.finite h.mem_nhdsSet fun _ hv => indicator_of_notMem hv _

/-- The part in `X` is continuous on the whole space. -/
theorem IsFullNeighbourhood.continuous_part (h : IsFullNeighbourhood K X) :
    Continuous (part K X) :=
  continuous_linearCombination_coord h.finite h.mem_nhdsSet fun _ hv => indicator_of_notMem hv _

/-- A point of positive weight lies in the interior of the polyhedron. -/
theorem IsFullNeighbourhood.mem_interior (h : IsFullNeighbourhood K X) (hx : weight K X x ≠ 0) :
    x ∈ interior K.space := by
  rw [Ne, weight_eq_zero_iff] at hx
  push Not at hx
  obtain ⟨v, hv, hvX⟩ := hx
  exact mem_interior_space h.finite (subset_interior_iff_mem_nhdsSet.2 h.mem_nhdsSet hvX)
    (Finsupp.mem_support_iff.1 hv)

/-- **Local linearity.**  Near a point the weight is affine in the direction of the join line of the
point. -/
theorem IsFullNeighbourhood.eventually_weight_add (h : IsFullNeighbourhood K X) (x : E) :
    ∀ᶠ z in 𝓝 x, ∀ r : ℝ, |r| ≤ 1 / 2 →
      weight K X (z + r • (part K X x - weight K X x • x)) =
        weight K X z + r * (weight K X x * (1 - weight K X x)) := by
  classical
  rcases (weight_nonneg K X x).eq_or_lt' with h0 | h0
  · simp [h0, part_eq_zero h0]
  rcases (weight_le_one K X x).eq_or_lt with h1 | h1
  · simp [h1, part_eq_self h1]
  have hxK := mem_interior_iff_mem_nhds.1 (h.mem_interior h0.ne')
  have hx := mem_of_mem_nhds hxK
  have hnear : ∀ᶠ z in 𝓝 x, ∀ v ∈ (coord K x).support, coord K x v / 2 < coord K z v := by
    rw [Filter.eventually_all_finset]
    intro v hv
    have hpos := (coord_nonneg K x v).lt_of_ne' (Finsupp.mem_support_iff.1 hv)
    exact ((continuousOn_coord_apply h.finite v).continuousAt hxK).eventually_const_lt
      (half_lt_self hpos)
  filter_upwards [hnear, hxK] with z hz hzK r hr
  set w := weight K X x
  have hw : coordSum E ((coord K x).filter (· ∈ X)) = w :=
    linearCombination_filter (fun _ => (1 : ℝ)) _
  have hp : weightedSum E ((coord K x).filter (· ∈ X)) = part K X x :=
    linearCombination_filter id _
  have hval : ∀ v, (coord K z + r • ((coord K x).filter (· ∈ X) - w • coord K x)) v =
      coord K z v + r * ((if v ∈ X then coord K x v else 0) - w * coord K x v) := fun v => by
    simp [Finsupp.filter_apply]
  have hzero : ∀ v, coord K z v = 0 → coord K x v = 0 := fun v hv => by
    by_contra hne
    have h1 := hz v (Finsupp.mem_support_iff.2 hne)
    have h2 := coord_nonneg K x v
    linarith
  have ht := coord_weightedSum_of_subset
    (t := coord K z + r • ((coord K x).filter (· ∈ X) - w • coord K x)) hzK
    (fun v hv => ?_) (fun v => ?_) (by
      rw [map_add, map_smul, map_sub, map_smul, hw, (coord_spec hzK).2.1, (coord_spec hx).2.1]
      simp)
  · rw [map_add, map_smul, map_sub, map_smul, hp, (coord_spec hzK).2.2, (coord_spec hx).2.2] at ht
    rw [weight, ht.2, map_add, map_smul, map_sub, map_smul, linearCombination_filter,
      indicator_indicator, inter_self]
    change weight K X z + r * (w - w * w) = _
    ring
  · rw [Finsupp.mem_support_iff] at hv ⊢
    intro h0
    rw [hval, h0, hzero v h0] at hv
    simp at hv
  · rw [hval]
    by_cases hv : coord K x v = 0
    · simpa [hv] using coord_nonneg K z v
    · have h2 := hz v (Finsupp.mem_support_iff.2 hv)
      have h3 := coord_nonneg K x v
      have h4 : |(if v ∈ X then coord K x v else 0) - w * coord K x v| ≤ coord K x v := by
        rw [abs_le]
        split_ifs <;> constructor <;> nlinarith
      have h5 : |r * ((if v ∈ X then coord K x v else 0) - w * coord K x v)| ≤
          1 / 2 * coord K x v := by
        rw [abs_mul]
        exact mul_le_mul hr h4 (abs_nonneg _) (by norm_num)
      linarith [neg_abs_le (r * ((if v ∈ X then coord K x v else 0) - w * coord K x v))]

end ComparisonTheorems.RegularNeighbourhood
