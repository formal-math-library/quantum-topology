/-
The hexagons of the truncated surface of a glued space of ideal triangles.
-/
import Canon.Lemmas.Surface.IdealRealization.Truncated
import Canon.Lemmas.Surface.MarkedConvex

/-!
# The hexagons of the truncated surface

In every triangle of a glued space of ideal triangles the points all of whose barycentric
coordinates lie between `1 / 16` and `3 / 4` form a hexagon
(`Surface.IdealRealization.hexagon`).  Three of its sides are parallel to the sides of the
triangle, at the height `1 / 16` (`Surface.IdealRealization.attachArc`); the three others cut
off the vertices (`Surface.IdealRealization.freeArc`).  The six sides, run through
counterclockwise, form a closed chain, and the hexagon is a marked disc with this chain
(`Surface.IdealRealization.isMarked_hexagon`).
-/

open Set Function Topology

namespace Surface

namespace IdealRealization

variable {F E : Type*} {side : F → Fin 3 → E}

/-! ### Points of the triangle -/

/-- A point of the plane of the triangle depends continuously on its three coordinates. -/
theorem continuous_cycPoint {Y : Type*} [TopologicalSpace Y] (k : Fin 3) {a b c : Y → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous fun y => cycPoint k (a y) (b y) (c y) := by
  refine continuous_pi fun j => ?_
  unfold cycPoint
  split_ifs <;> assumption

/-- The point of the trapezoid along the side `k` at the position `s` along the side and at the
depth `d` above it: its coordinate at the vertex `k + 2` is `d`, and its coordinate at the
vertex `k` decreases from `3 / 4` to `1 / 4 - d` as `s` increases from `0` to `1`. -/
noncomputable def trapPoint (k : Fin 3) (s d : ℝ) : Fin 3 → ℝ :=
  cycPoint k (3 / 4 - s * (1 / 2 + d)) (1 / 4 - d + s * (1 / 2 + d)) d

/-- The point at the position `s` and the depth `d ≤ 1 / 16` lies in the ideal triangle. -/
theorem trapPoint_mem (k : Fin 3) {s d : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hd0 : 0 ≤ d)
    (hd1 : d ≤ 1 / 16) : trapPoint k s d ∈ idealTriangle := by
  have h1 : 0 ≤ s * (1 / 2 + d) := mul_nonneg hs0 (by linarith)
  have h2 : s * (1 / 2 + d) ≤ 1 / 2 + d := mul_le_of_le_one_left (by linarith) hs1
  exact cycPoint_mem_idealTriangle k (by linarith) (by linarith) hd0 (by linarith) (by linarith)
    (by linarith) (by ring)

/-- The point of the side of the hexagon that cuts off the vertex `k + 1`, at the position
`s`. -/
noncomputable def freePoint (k : Fin 3) (s : ℝ) : Fin 3 → ℝ :=
  cycPoint k (3 / 16 - s / 8) (3 / 4) (1 / 16 + s / 8)

/-- The points of the sides of the hexagon that cut off the vertices lie in the ideal triangle. -/
theorem freePoint_mem (k : Fin 3) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    freePoint k s ∈ idealTriangle :=
  cycPoint_mem_idealTriangle k (by linarith) (by norm_num) (by linarith) (by linarith)
    (by norm_num) (by linarith) (by ring)

/-! ### The arcs and the hexagon in the glued space -/

/-- The side of the hexagon of the face `f` along the side `k` of the triangle, run through from
the vertex `k` towards the vertex `k + 1`. -/
noncomputable def attachArc (side : F → Fin 3 → E) (f : F) (k : Fin 3) :
    C(unitInterval, IdealRealization side) where
  toFun s := mk side f ⟨trapPoint k s (1 / 16),
    trapPoint_mem k s.2.1 s.2.2 (by norm_num) le_rfl⟩
  continuous_toFun := (continuous_mk side f).comp <| Continuous.subtype_mk
    (continuous_cycPoint k (by fun_prop) (by fun_prop) continuous_const) _

/-- The side of the hexagon of the face `f` that cuts off the vertex `k + 1`, run through from
the side `k` of the triangle towards its side `k + 1`. -/
noncomputable def freeArc (side : F → Fin 3 → E) (f : F) (k : Fin 3) :
    C(unitInterval, IdealRealization side) where
  toFun s := mk side f ⟨freePoint k s, freePoint_mem k s.2.1 s.2.2⟩
  continuous_toFun := (continuous_mk side f).comp <| Continuous.subtype_mk
    (continuous_cycPoint k (by fun_prop) continuous_const (by fun_prop)) _

/-- The point of a side of the hexagon along a side of the triangle, in barycentric
coordinates. -/
theorem attachArc_apply (f : F) (k : Fin 3) (s : unitInterval) :
    attachArc side f k s = mk side f ⟨trapPoint k s (1 / 16),
      trapPoint_mem k s.2.1 s.2.2 (by norm_num) le_rfl⟩ :=
  rfl

/-- The point of a side of the hexagon that cuts off a vertex, in barycentric coordinates. -/
theorem freeArc_apply (f : F) (k : Fin 3) (s : unitInterval) :
    freeArc side f k s = mk side f ⟨freePoint k s, freePoint_mem k s.2.1 s.2.2⟩ :=
  rfl

/-- The hexagon of the face `f`: the points of the triangle `f` all of whose coordinates lie
between `1 / 16` and `3 / 4`. -/
def hexagon (side : F → Fin 3 → E) (f : F) : Set (IdealRealization side) :=
  mk side f '' {x | ∀ i, 1 / 16 ≤ (x : Fin 3 → ℝ) i ∧ (x : Fin 3 → ℝ) i ≤ 3 / 4}

/-- The six sides of the hexagon of the face `f`, counterclockwise. -/
noncomputable def hexChain (side : F → Fin 3 → E) (f : F) :
    List C(unitInterval, IdealRealization side) :=
  [attachArc side f 0, freeArc side f 0, attachArc side f 1, freeArc side f 1,
    attachArc side f 2, freeArc side f 2]

/-- The sides of the hexagon are its three sides along the sides of the triangle and its three
sides that cut off the vertices. -/
theorem mem_hexChain_iff {f : F} {c : C(unitInterval, IdealRealization side)} :
    c ∈ hexChain side f ↔ (∃ k, c = attachArc side f k) ∨ ∃ k, c = freeArc side f k := by
  simp only [hexChain, List.mem_cons, List.not_mem_nil, or_false, Fin.exists_fin_succ,
    Fin.exists_fin_zero, or_false]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  tauto

/-- The points of the sides of the hexagon along the sides of the triangle. -/
theorem trapPoint_bounds (k : Fin 3) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (i : Fin 3) :
    1 / 16 ≤ trapPoint k s (1 / 16) i ∧ trapPoint k s (1 / 16) i ≤ 3 / 4 := by
  unfold trapPoint
  rcases fin3_eq_or k i with rfl | rfl | rfl
  · rw [cycPoint_self]
    constructor <;> linarith
  · rw [cycPoint_add_one]
    constructor <;> linarith
  · rw [cycPoint_add_two]
    constructor <;> norm_num

/-- The points of the sides of the hexagon that cut off the vertices. -/
theorem freePoint_bounds (k : Fin 3) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (i : Fin 3) :
    1 / 16 ≤ freePoint k s i ∧ freePoint k s i ≤ 3 / 4 := by
  unfold freePoint
  rcases fin3_eq_or k i with rfl | rfl | rfl
  · rw [cycPoint_self]
    constructor <;> linarith
  · rw [cycPoint_add_one]
    constructor <;> norm_num
  · rw [cycPoint_add_two]
    constructor <;> linarith

/-- The sides of the hexagon along the sides of the triangle lie in the hexagon. -/
theorem attachArc_mem_hexagon (f : F) (k : Fin 3) (s : unitInterval) :
    attachArc side f k s ∈ hexagon side f :=
  ⟨_, fun i => trapPoint_bounds k s.2.1 s.2.2 i, rfl⟩

/-- Two points of the inside of a triangle with the same image in the glued space are equal. -/
theorem coe_eq_of_mk_eq_mk (hs : SideLeTwo side) {f : F} {x y : idealTriangle}
    (h : mk side f x = mk side f y) (hx : ∀ i, 1 / 16 ≤ (x : Fin 3 → ℝ) i) :
    (x : Fin 3 → ℝ) = y :=
  congrArg Subtype.val (mk_eq_mk_of_pos hs h fun i => by linarith [hx i]).2

/-! ### The closed chain -/

/-- The six sides of the hexagon form a closed chain. -/
theorem isClosedChain_hexChain (hs : SideLeTwo side) (f : F) :
    IsClosedChain (hexChain side f) := by
  rw [isClosedChain_iff]
  have hlen : (hexChain side f).length = 6 := rfl
  refine ⟨by rw [hlen]; norm_num, ?_, ?_, ?_, ?_⟩
  · -- the arcs are injective
    intro i hi s t hst
    have hs0 := s.2.1
    have ht0 := t.2.1
    rw [hlen] at hi
    interval_cases i
    all_goals
      first
      | (have h := coe_eq_of_mk_eq_mk hs hst fun i => (trapPoint_bounds _ s.2.1 s.2.2 i).1
         have h0 := congrFun h 0
         have h1 := congrFun h 1
         have h2 := congrFun h 2
         simp only [trapPoint, cycPoint, Fin.isValue, Fin.reduceEq, Fin.reduceAdd, ↓reduceIte]
           at h0 h1 h2
         exact Subtype.ext (by linarith))
      | (have h := coe_eq_of_mk_eq_mk hs hst fun i => (freePoint_bounds _ s.2.1 s.2.2 i).1
         have h0 := congrFun h 0
         have h1 := congrFun h 1
         have h2 := congrFun h 2
         simp only [freePoint, cycPoint, Fin.isValue, Fin.reduceEq, Fin.reduceAdd, ↓reduceIte]
           at h0 h1 h2
         exact Subtype.ext (by linarith))
  · -- consecutive arcs
    intro i hi
    have hi' : i < 5 := by rw [hlen] at hi; omega
    interval_cases i
    all_goals
      refine congrArg (mk side f) (Subtype.ext ?_)
      funext j
      fin_cases j <;> simp [trapPoint, freePoint, cycPoint] <;> norm_num
  · -- the last arc and the first
    refine congrArg (mk side f) (Subtype.ext ?_)
    funext j
    fin_cases j <;> simp [trapPoint, freePoint, cycPoint] <;> norm_num
  · -- two different arcs
    intro i j hij hj s t hst
    have hs0 := s.2.1
    have hs1 := s.2.2
    have ht0 := t.2.1
    have ht1 := t.2.2
    rw [hlen] at hj ⊢
    have key : ∀ x y : idealTriangle, mk side f x = mk side f y →
        (∀ i, 1 / 16 ≤ (x : Fin 3 → ℝ) i) →
        (x : Fin 3 → ℝ) 0 = (y : Fin 3 → ℝ) 0 ∧ (x : Fin 3 → ℝ) 1 = (y : Fin 3 → ℝ) 1 ∧
          (x : Fin 3 → ℝ) 2 = (y : Fin 3 → ℝ) 2 := by
      intro x y h hx
      have h' := coe_eq_of_mk_eq_mk hs h hx
      exact ⟨congrFun h' 0, congrFun h' 1, congrFun h' 2⟩
    have hb : ∀ (k : Fin 3) (i : Fin 3), 1 / 16 ≤ trapPoint k (s : ℝ) (1 / 16) i :=
      fun k i => (trapPoint_bounds k hs0 hs1 i).1
    have hb' : ∀ (k : Fin 3) (i : Fin 3), 1 / 16 ≤ freePoint k (s : ℝ) i :=
      fun k i => (freePoint_bounds k hs0 hs1 i).1
    interval_cases j <;> interval_cases i
    all_goals
      obtain ⟨h0, h1, h2⟩ := key _ _ hst (by first | exact hb _ | exact hb' _)
    all_goals
      simp only [trapPoint, freePoint, cycPoint, Fin.isValue, Fin.reduceEq, Fin.reduceAdd,
        ↓reduceIte] at h0 h1 h2
    all_goals
      first
      | (exfalso; linarith)
      | (left; exact ⟨Subtype.ext (by simp only [Set.Icc.coe_one]; linarith),
          Subtype.ext (by simp only [Set.Icc.coe_zero]; linarith), rfl⟩)
      | (right; exact ⟨Subtype.ext (by simp only [Set.Icc.coe_zero]; linarith),
          Subtype.ext (by simp only [Set.Icc.coe_one]; linarith), rfl, rfl⟩)

/-! ### The hexagon in the plane -/

/-- The hexagon in the plane of the first two barycentric coordinates. -/
def hexRegion : Set ℂ :=
  {w | 1 / 16 ≤ w.re ∧ w.re ≤ 3 / 4 ∧ 1 / 16 ≤ w.im ∧ w.im ≤ 3 / 4 ∧ 1 / 4 ≤ w.re + w.im ∧
    w.re + w.im ≤ 15 / 16}

/-- The hexagon of the plane is convex. -/
theorem convex_hexRegion : Convex ℝ hexRegion := by
  intro x hx y hy a b ha hb hab
  obtain ⟨x1, x2, x3, x4, x5, x6⟩ := hx
  obtain ⟨y1, y2, y3, y4, y5, y6⟩ := hy
  obtain rfl : b = 1 - a := by linarith
  simp only [hexRegion, mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    add_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- The hexagon of the plane is compact. -/
theorem isCompact_hexRegion : IsCompact hexRegion := by
  have h1 := Complex.continuous_re
  have h2 := Complex.continuous_im
  have hcl : IsClosed hexRegion :=
    (isClosed_le continuous_const h1).inter <| (isClosed_le h1 continuous_const).inter <|
      (isClosed_le continuous_const h2).inter <| (isClosed_le h2 continuous_const).inter <|
      (isClosed_le continuous_const (h1.add h2)).inter (isClosed_le (h1.add h2) continuous_const)
  refine Metric.isCompact_of_isClosed_isBounded hcl
    ((Metric.isBounded_iff_subset_closedBall 0).2 ⟨2, fun w hw => ?_⟩)
  obtain ⟨w1, w2, w3, w4, -, -⟩ := hw
  rw [mem_closedBall_zero_iff]
  have := Complex.norm_le_abs_re_add_abs_im w
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at this
  linarith

/-- The hexagon of the plane has an interior point. -/
theorem interior_hexRegion_nonempty : (interior hexRegion).Nonempty := by
  have h1 := Complex.continuous_re
  have h2 := Complex.continuous_im
  let O : Set ℂ := {w | 1 / 16 < w.re ∧ w.re < 3 / 4 ∧ 1 / 16 < w.im ∧ w.im < 3 / 4 ∧
    1 / 4 < w.re + w.im ∧ w.re + w.im < 15 / 16}
  have hO : IsOpen O :=
    (isOpen_lt continuous_const h1).inter <| (isOpen_lt h1 continuous_const).inter <|
      (isOpen_lt continuous_const h2).inter <| (isOpen_lt h2 continuous_const).inter <|
      (isOpen_lt continuous_const (h1.add h2)).inter (isOpen_lt (h1.add h2) continuous_const)
  have hsub : O ⊆ hexRegion := fun w ⟨a, b, c, d, e, g⟩ => ⟨a.le, b.le, c.le, d.le, e.le, g.le⟩
  refine ⟨⟨1 / 3, 1 / 3⟩, interior_maximal hsub hO ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- A point from which a ray leaves a set at once is not an interior point of the set. -/
theorem notMem_interior_of_forall_pos {D : Set ℂ} {w u : ℂ} (hu : ‖u‖ ≤ 1)
    (h : ∀ t : ℝ, 0 < t → w + t • u ∉ D) : w ∉ interior D := by
  intro hw
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hw)
  refine h (ε / 2) (by positivity) (hball ?_)
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  nlinarith [norm_nonneg u]

/-- A point of the hexagon on one of its six sides is a point of its frontier. -/
theorem mem_frontier_hexRegion {w : ℂ} (hw : w ∈ hexRegion)
    (h : w.re = 1 / 16 ∨ w.re = 3 / 4 ∨ w.im = 1 / 16 ∨ w.im = 3 / 4 ∨ w.re + w.im = 1 / 4 ∨
      w.re + w.im = 15 / 16) : w ∈ frontier hexRegion := by
  refine ⟨subset_closure hw, ?_⟩
  rcases h with h | h | h | h | h | h
  · refine notMem_interior_of_forall_pos (u := -1) (by simp) fun t ht hm => ?_
    have := hm.1
    simp at this
    linarith
  · refine notMem_interior_of_forall_pos (u := 1) (by simp) fun t ht hm => ?_
    have := hm.2.1
    simp at this
    linarith
  · refine notMem_interior_of_forall_pos (u := -Complex.I) (by simp) fun t ht hm => ?_
    have := hm.2.2.1
    simp at this
    linarith
  · refine notMem_interior_of_forall_pos (u := Complex.I) (by simp) fun t ht hm => ?_
    have := hm.2.2.2.1
    simp at this
    linarith
  · refine notMem_interior_of_forall_pos (u := -1) (by simp) fun t ht hm => ?_
    have := hm.2.2.2.2.1
    simp at this
    linarith
  · refine notMem_interior_of_forall_pos (u := 1) (by simp) fun t ht hm => ?_
    have := hm.2.2.2.2.2
    simp at this
    linarith

/-- The point of the plane of the triangle whose first two barycentric coordinates are the real
and the imaginary part of `w`. -/
noncomputable def planePoint (w : ℂ) : Fin 3 → ℝ :=
  cycPoint 0 w.re w.im (1 - w.re - w.im)

/-- The first barycentric coordinate of the point of the triangle at `w`. -/
@[simp]
theorem planePoint_zero (w : ℂ) : planePoint w 0 = w.re := by
  simp [planePoint, cycPoint]

/-- The second barycentric coordinate of the point of the triangle at `w`. -/
@[simp]
theorem planePoint_one (w : ℂ) : planePoint w 1 = w.im := by
  simp [planePoint, cycPoint]

/-- The third barycentric coordinate of the point of the triangle at `w`. -/
@[simp]
theorem planePoint_two (w : ℂ) : planePoint w 2 = 1 - w.re - w.im := by
  simp [planePoint, cycPoint]

/-- The coordinates of the points of the triangle at the points of the hexagon of the plane lie
between `1 / 16` and `3 / 4`. -/
theorem planePoint_bounds {w : ℂ} (hw : w ∈ hexRegion) (i : Fin 3) :
    1 / 16 ≤ planePoint w i ∧ planePoint w i ≤ 3 / 4 := by
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hw
  fin_cases i
  · simp only [Fin.zero_eta, planePoint_zero]
    exact ⟨w1, w2⟩
  · simp only [Fin.mk_one, planePoint_one]
    exact ⟨w3, w4⟩
  · simp only [Fin.reduceFinMk, planePoint_two]
    constructor <;> linarith

/-- The points of the hexagon of the plane give points of the ideal triangle. -/
theorem planePoint_mem {w : ℂ} (hw : w ∈ hexRegion) : planePoint w ∈ idealTriangle := by
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hw
  exact cycPoint_mem_idealTriangle 0 (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by ring)

/-- The hexagon of the plane, drawn in the triangle `f` of the glued space. -/
noncomputable def hexMap (side : F → Fin 3 → E) (f : F) (w : hexRegion) : IdealRealization side :=
  mk side f ⟨planePoint w, planePoint_mem w.2⟩

/-- The hexagon of the plane is drawn continuously in the glued space. -/
theorem continuous_hexMap (f : F) : Continuous (hexMap side f) :=
  (continuous_mk side f).comp <| Continuous.subtype_mk
    (continuous_cycPoint 0 (Complex.continuous_re.comp continuous_subtype_val)
      (Complex.continuous_im.comp continuous_subtype_val)
      ((continuous_const.sub (Complex.continuous_re.comp continuous_subtype_val)).sub
        (Complex.continuous_im.comp continuous_subtype_val))) _

/-- The hexagon of the plane is embedded in the glued space. -/
theorem injective_hexMap (hs : SideLeTwo side) (f : F) : Injective (hexMap side f) := by
  intro w w' h
  have h' := coe_eq_of_mk_eq_mk hs h fun i => (planePoint_bounds w.2 i).1
  have h0 := congrFun h' 0
  have h1 := congrFun h' 1
  simp only [planePoint_zero, planePoint_one] at h0 h1
  exact Subtype.ext (Complex.ext h0 h1)

/-- Every point of the hexagon of a triangle comes from the hexagon of the plane, and a point of
one of its sides from the frontier. -/
theorem exists_hexMap_eq (f : F) (x : idealTriangle)
    (hx : ∀ i, 1 / 16 ≤ (x : Fin 3 → ℝ) i ∧ (x : Fin 3 → ℝ) i ≤ 3 / 4) :
    ∃ w : hexRegion, hexMap side f w = mk side f x ∧
      ((∃ i, (x : Fin 3 → ℝ) i = 1 / 16 ∨ (x : Fin 3 → ℝ) i = 3 / 4) →
        (w : ℂ) ∈ frontier hexRegion) := by
  have hsum := idealTriangle_sum_three x.2
  have hw : (⟨(x : Fin 3 → ℝ) 0, (x : Fin 3 → ℝ) 1⟩ : ℂ) ∈ hexRegion :=
    ⟨(hx 0).1, (hx 0).2, (hx 1).1, (hx 1).2, by linarith [(hx 2).2], by linarith [(hx 2).1]⟩
  refine ⟨⟨_, hw⟩, congrArg (mk side f) (Subtype.ext ?_), ?_⟩
  · refine fin3_ext_cyclic 0 ?_ ?_ ?_
    · simp
    · simp
    · simp only [zero_add, planePoint_two]
      linarith
  · rintro ⟨i, hi⟩
    refine mem_frontier_hexRegion hw ?_
    fin_cases i
    · simp only [Fin.zero_eta] at hi
      rcases hi with hi | hi
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
    · simp only [Fin.mk_one] at hi
      rcases hi with hi | hi
      · exact Or.inr (Or.inr (Or.inl hi))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hi)))
    · simp only [Fin.reduceFinMk] at hi
      rcases hi with hi | hi
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp only; linarith)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp only; linarith)))))

/-- The image of the hexagon of the plane is the hexagon of the triangle. -/
theorem range_hexMap (f : F) : range (hexMap side f) = hexagon side f := by
  apply Subset.antisymm
  · rintro _ ⟨w, rfl⟩
    exact ⟨_, fun i => planePoint_bounds w.2 i, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨w, hw, -⟩ := exists_hexMap_eq (side := side) f x hx
    exact ⟨w, hw⟩

/-- **The hexagon of a triangle is a marked disc**, with its six sides as chain. -/
theorem isMarked_hexagon (hs : SideLeTwo side) [T2Space (IdealRealization side)] (f : F) :
    IsMarked (hexagon side f) (hexChain side f) 0 0 := by
  rw [← range_hexMap]
  refine isMarked_range_of_convex convex_hexRegion isCompact_hexRegion
    interior_hexRegion_nonempty _ (continuous_hexMap f) (injective_hexMap hs f)
    (isClosedChain_hexChain hs f) fun c hc => ?_
  rintro _ ⟨s, rfl⟩
  rcases mem_hexChain_iff.1 hc with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · obtain ⟨w, hw, hfr⟩ := exists_hexMap_eq (side := side) f
      ⟨trapPoint k s (1 / 16), trapPoint_mem k s.2.1 s.2.2 (by norm_num) le_rfl⟩
      fun i => trapPoint_bounds k s.2.1 s.2.2 i
    exact ⟨w, hfr ⟨k + 2, Or.inl (by simp [trapPoint])⟩, hw⟩
  · obtain ⟨w, hw, hfr⟩ := exists_hexMap_eq (side := side) f
      ⟨freePoint k s, freePoint_mem k s.2.1 s.2.2⟩ fun i => freePoint_bounds k s.2.1 s.2.2 i
    exact ⟨w, hfr ⟨k + 1, Or.inr (by simp [freePoint])⟩, hw⟩

end IdealRealization

end Surface
