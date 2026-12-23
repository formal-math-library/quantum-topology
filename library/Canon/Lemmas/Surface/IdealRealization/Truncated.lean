/-
The truncated surface of a space glued from ideal triangles.
-/
import Canon.Lemmas.Surface.IdealRealization.Quotient

/-!
# The truncated surface of a glued space of ideal triangles

Let `side : F → Fin 3 → E` label the sides of a family of ideal triangles in which no label is
used three times.  The *truncated surface* is the set of the points of the glued space
`Surface.IdealRealization side` all of whose barycentric coordinates are at most `3 / 4`: a
neighbourhood of every missing vertex has been cut off every triangle.  The points all of whose
coordinates are less than `3 / 4` form an open set, which is pushed onto the whole glued space in
`Canon/Lemmas/Surface/IdealRealization/CornerPush.lean`.

## Main definitions and statements

* `Surface.IdealRealization.cycPoint k a b c`: the point with the coordinates `a`, `b`, `c` at
  the vertices `k`, `k + 1`, `k + 2`.
* `Surface.IdealRealization.forall_coord_iff_of_mk_eq`: two points of the triangles that give the
  same point of the glued space have the same coordinates up to their order.
* `Surface.IdealRealization.truncated`, `Surface.IdealRealization.truncatedInterior`: the
  truncated surface and its open part.
* `Surface.IdealRealization.mk_eq_mk_of_pos`: a point of the inside of a triangle is glued to no
  other point.
-/

open Set Topology

namespace Surface

variable {F E : Type*} {side : F → Fin 3 → E}

namespace IdealRealization

/-! ### Cyclic coordinates -/

/-- Index arithmetic in `Fin 3`: two steps forward. -/
theorem fin3_add_one_add_one (k : Fin 3) : k + 1 + 1 = k + 2 := by revert k; decide

/-- Index arithmetic in `Fin 3`: three steps forward lead back. -/
theorem fin3_add_one_add_two (k : Fin 3) : k + 1 + 2 = k := by revert k; decide

/-- Index arithmetic in `Fin 3`: three steps forward lead back. -/
theorem fin3_add_two_add_one (k : Fin 3) : k + 2 + 1 = k := by revert k; decide

/-- Index arithmetic in `Fin 3`: four steps forward are one step. -/
theorem fin3_add_two_add_two (k : Fin 3) : k + 2 + 2 = k + 1 := by revert k; decide

/-- An index of `Fin 3` is one of `k`, `k + 1`, `k + 2`. -/
theorem fin3_eq_or (k i : Fin 3) : i = k ∨ i = k + 1 ∨ i = k + 2 := by revert k i; decide

/-- A property of the three indices, in cyclic form. -/
theorem forall_fin3_iff (k : Fin 3) {P : Fin 3 → Prop} :
    (∀ i, P i) ↔ P k ∧ P (k + 1) ∧ P (k + 2) := by
  constructor
  · exact fun h => ⟨h _, h _, h _⟩
  · rintro ⟨h0, h1, h2⟩ i
    rcases fin3_eq_or k i with rfl | rfl | rfl <;> assumption

/-- The point of the plane of the triangle with the barycentric coordinates `a`, `b`, `c` at the
vertices `k`, `k + 1`, `k + 2`. -/
def cycPoint (k : Fin 3) (a b c : ℝ) : Fin 3 → ℝ :=
  fun i => if i = k then a else if i = k + 1 then b else c

/-- The coordinate of `cycPoint k a b c` at the vertex `k`. -/
@[simp]
theorem cycPoint_self (k : Fin 3) (a b c : ℝ) : cycPoint k a b c k = a := by
  simp [cycPoint]

/-- The coordinate of `cycPoint k a b c` at the vertex `k + 1`. -/
@[simp]
theorem cycPoint_add_one (k : Fin 3) (a b c : ℝ) : cycPoint k a b c (k + 1) = b := by
  have h : k + 1 ≠ k := by revert k; decide
  simp [cycPoint, h]

/-- The coordinate of `cycPoint k a b c` at the vertex `k + 2`. -/
@[simp]
theorem cycPoint_add_two (k : Fin 3) (a b c : ℝ) : cycPoint k a b c (k + 2) = c := by
  have h : k + 2 ≠ k := by revert k; decide
  have h' : k + 2 ≠ k + 1 := by revert k; decide
  simp [cycPoint, h, h']

/-- A point of the plane of the triangle is given by its three coordinates. -/
theorem eq_cycPoint (k : Fin 3) (x : Fin 3 → ℝ) : x = cycPoint k (x k) (x (k + 1)) (x (k + 2)) :=
  fin3_ext_cyclic k (by simp) (by simp) (by simp)

/-- Two points given by their coordinates are equal exactly when their coordinates are. -/
theorem cycPoint_eq_iff (k : Fin 3) {a b c a' b' c' : ℝ} :
    cycPoint k a b c = cycPoint k a' b' c' ↔ a = a' ∧ b = b' ∧ c = c' := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa using congrFun h k
    · simpa using congrFun h (k + 1)
    · simpa using congrFun h (k + 2)
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- A point with non-negative coordinates less than `1` and of sum `1` lies in the ideal
triangle. -/
theorem cycPoint_mem_idealTriangle (k : Fin 3) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (ha1 : a < 1) (hb1 : b < 1) (hc1 : c < 1) (h : a + b + c = 1) :
    cycPoint k a b c ∈ idealTriangle := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [forall_fin3_iff k]
    simp [ha, hb, hc]
  · have e : ∑ i, cycPoint k a b c i = cycPoint k a b c k + cycPoint k a b c (k + 1) +
        cycPoint k a b c (k + 2) := by
      rw [Fin.sum_univ_three]
      fin_cases k <;> simp <;> ring
    rw [e]
    simpa using h
  · rw [forall_fin3_iff k]
    simp [ha1.ne, hb1.ne, hc1.ne]

/-- A point of the ideal triangle with a coordinate at least `1 / 2` has its two other
coordinates at most `1 / 2`. -/
theorem le_half_of_half_le {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle) {i : Fin 3}
    (hi : 1 / 2 ≤ x i) : x (i + 1) ≤ 1 / 2 ∧ x (i + 2) ≤ 1 / 2 := by
  have h := idealTriangle_sum hx i
  have h1 := idealTriangle_nonneg hx (i + 1)
  have h2 := idealTriangle_nonneg hx (i + 2)
  constructor <;> linarith

/-! ### Coordinates of glued points -/

end IdealRealization

/-- Two points glued in one step have the same coordinates up to their order. -/
theorem SideGlued.forall_coord_iff {p q : (_ : F) × idealTriangle} (h : SideGlued side p q)
    (P : ℝ → Prop) :
    (∀ i, P ((p.2 : Fin 3 → ℝ) i)) ↔ ∀ i, P ((q.2 : Fin 3 → ℝ) i) := by
  obtain ⟨k, l, -, -, hp, hq, h1, h2⟩ := h
  rw [IdealRealization.forall_fin3_iff k, IdealRealization.forall_fin3_iff l, hp, hq, h1, h2]
  tauto

namespace IdealRealization

/-- Two points of the triangles that give the same point of the glued space have the same
coordinates up to their order. -/
theorem forall_coord_iff_of_mk_eq (hs : SideLeTwo side) {f g : F} {x y : idealTriangle}
    (h : mk side f x = mk side g y) (P : ℝ → Prop) :
    (∀ i, P ((x : Fin 3 → ℝ) i)) ↔ ∀ i, P ((y : Fin 3 → ℝ) i) := by
  rcases (mk_eq_mk_iff hs).1 h with ⟨-, rfl⟩ | h
  · rfl
  · exact h.forall_coord_iff P

/-- A point of the inside of a triangle is glued to no other point. -/
theorem mk_eq_mk_of_pos (hs : SideLeTwo side) {f g : F} {x y : idealTriangle}
    (h : mk side f x = mk side g y) (hx : ∀ i, 0 < (x : Fin 3 → ℝ) i) : f = g ∧ x = y := by
  rcases (mk_eq_mk_iff hs).1 h with h | ⟨k, -, -, -, hk, -⟩
  · exact h
  · exact absurd hk (hx _).ne'

/-! ### The truncated surface -/

/-- The **truncated surface**: the points of the glued space all of whose barycentric
coordinates are at most `3 / 4`. -/
def truncated (side : F → Fin 3 → E) : Set (IdealRealization side) :=
  {z | ∀ f x, mk side f x = z → ∀ i, (x : Fin 3 → ℝ) i ≤ 3 / 4}

/-- The open part of the truncated surface: the points all of whose barycentric coordinates are
less than `3 / 4`. -/
def truncatedInterior (side : F → Fin 3 → E) : Set (IdealRealization side) :=
  {z | ∀ f x, mk side f x = z → ∀ i, (x : Fin 3 → ℝ) i < 3 / 4}

/-- A point of a triangle lies in the truncated surface exactly when its coordinates are at most
`3 / 4`. -/
theorem mk_mem_truncated_iff (hs : SideLeTwo side) {f : F} {x : idealTriangle} :
    mk side f x ∈ truncated side ↔ ∀ i, (x : Fin 3 → ℝ) i ≤ 3 / 4 :=
  ⟨fun h => h f x rfl, fun h _ _ he =>
    (forall_coord_iff_of_mk_eq hs he fun t => t ≤ 3 / 4).2 h⟩

/-- A point of a triangle lies in the open part of the truncated surface exactly when its
coordinates are less than `3 / 4`. -/
theorem mk_mem_truncatedInterior_iff (hs : SideLeTwo side) {f : F} {x : idealTriangle} :
    mk side f x ∈ truncatedInterior side ↔ ∀ i, (x : Fin 3 → ℝ) i < 3 / 4 :=
  ⟨fun h => h f x rfl, fun h _ _ he =>
    (forall_coord_iff_of_mk_eq hs he fun t => t < 3 / 4).2 h⟩

/-- The open part of the truncated surface lies in the truncated surface. -/
theorem truncatedInterior_subset_truncated (hs : SideLeTwo side) :
    truncatedInterior side ⊆ truncated side := by
  intro z hz
  obtain ⟨f, x, rfl⟩ := exists_rep z
  rw [mk_mem_truncatedInterior_iff hs] at hz
  rw [mk_mem_truncated_iff hs]
  exact fun i => (hz i).le

/-- The open part of the truncated surface is open. -/
theorem isOpen_truncatedInterior (hs : SideLeTwo side) : IsOpen (truncatedInterior side) := by
  rw [isOpen_iff]
  intro f
  simp only [mk_mem_truncatedInterior_iff hs, ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt ((continuous_apply i).comp continuous_subtype_val) continuous_const

/-- The open part of the truncated surface lies in its interior. -/
theorem truncatedInterior_subset_interior (hs : SideLeTwo side) :
    truncatedInterior side ⊆ interior (truncated side) :=
  interior_maximal (truncatedInterior_subset_truncated hs) (isOpen_truncatedInterior hs)

/-- The point of the segment from a point `x` of the ideal triangle towards the vertex `i`, at
the parameter `t` cut down to `[0, 1 / 2]`. -/
noncomputable def towardsVertex (x : idealTriangle) (i : Fin 3) (t : ℝ) : idealTriangle :=
  ⟨cycPoint i ((x : Fin 3 → ℝ) i + max 0 (min t (1 / 2)) * (1 - (x : Fin 3 → ℝ) i))
    ((1 - max 0 (min t (1 / 2))) * (x : Fin 3 → ℝ) (i + 1))
    ((1 - max 0 (min t (1 / 2))) * (x : Fin 3 → ℝ) (i + 2)), by
    have h := idealTriangle_sum x.2 i
    have h0 := idealTriangle_nonneg x.2 i
    have h1 := idealTriangle_nonneg x.2 (i + 1)
    have h2 := idealTriangle_nonneg x.2 (i + 2)
    have hl := idealTriangle_lt_one x.2 i
    have hl1 := idealTriangle_lt_one x.2 (i + 1)
    have hl2 := idealTriangle_lt_one x.2 (i + 2)
    set u := max 0 (min t (1 / 2)) with hu
    have hu0 : 0 ≤ u := le_max_left _ _
    have hu1 : u ≤ 1 / 2 := max_le (by norm_num) (min_le_right _ _)
    refine cycPoint_mem_idealTriangle i ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith⟩

/-- The segment towards a vertex starts at the given point. -/
theorem towardsVertex_zero (x : idealTriangle) (i : Fin 3) : towardsVertex x i 0 = x := by
  apply Subtype.ext
  simp only [towardsVertex]
  rw [eq_cycPoint i (x : Fin 3 → ℝ)]
  simp

/-- The segment towards a vertex depends continuously on its parameter. -/
theorem continuous_towardsVertex (x : idealTriangle) (i : Fin 3) :
    Continuous (towardsVertex x i) := by
  refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
  unfold cycPoint
  split_ifs <;> fun_prop

/-- A point of the glued space with a coordinate equal to `3 / 4` lies in the closure of the
complement of the truncated surface. -/
theorem mk_mem_closure_compl_truncated (hs : SideLeTwo side) (f : F) {x : idealTriangle}
    {i : Fin 3} (hi : (x : Fin 3 → ℝ) i = 3 / 4) :
    mk side f x ∈ closure (truncated side)ᶜ := by
  have hc : Continuous fun t : ℝ => mk side f (towardsVertex x i t) :=
    (continuous_mk side f).comp (continuous_towardsVertex x i)
  have h0 : (0 : ℝ) ∈ closure (Ioc (0 : ℝ) (1 / 2)) := by
    rw [closure_Ioc (by norm_num)]
    exact ⟨le_rfl, by norm_num⟩
  have h1 := image_closure_subset_closure_image hc (mem_image_of_mem _ h0)
  simp only [towardsVertex_zero] at h1
  refine closure_mono ?_ h1
  rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
  rw [mem_compl_iff, mk_mem_truncated_iff hs]
  intro h
  have h' := h i
  simp only [towardsVertex, cycPoint_self, hi] at h'
  rw [max_eq_right (le_min ht0.le (by norm_num)), min_eq_left ht1] at h'
  nlinarith

end IdealRealization

end Surface
