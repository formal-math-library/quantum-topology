/-
The cusps of a space glued from ideal triangles whose vertices are labelled.
-/
import Canon.Lemmas.Surface.IdealRealization.Quotient
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.Convex.StdSimplex

/-!
# The cusps of a space glued from ideal triangles

Let `side : F → Fin 3 → E` be a labelling of the sides of a family of ideal triangles, and let
`vert : F → Fin 3 → C` name the missing vertices of the triangles by the elements of a set `C` of
cusps, so that the three vertices of a triangle have different names and two glued sides have
the same ends (`Surface.IdealRealization.IsVertexLabelling`).  The missing vertices of the glued
space `Surface.IdealRealization side` are then the cusps.

For a cusp `v` the *height* at `v` is the function on the glued space which, on a triangle with
a vertex named `v`, is the barycentric coordinate at that vertex, and vanishes on the other
triangles.  It is continuous, and the points where it is close to `1` are the neighbourhoods of
the cusp `v` in the glued space: they form the filter `IsVertexLabelling.cusp`.  This file proves
what is needed to read the cusps of the glued space off these filters: they are proper, pairwise
disjoint, a map that sends triangles to triangles of a space glued from finitely many triangles
leaves every compact set along them, every end with connected neighbourhoods that leaves the
compact sets in this way is one of them, and a triangle tends to the cusps at its three vertices.

## Main definitions and statements

* `Surface.IdealRealization.IsVertexLabelling side vert`: the names of the vertices are
  compatible with the gluing of the sides.
* `Surface.IdealRealization.IsVertexLabelling.cuspHeight`,
  `Surface.IdealRealization.IsVertexLabelling.cusp`: the height at a cusp and the filter of the
  neighbourhoods of a cusp.
* `Surface.IdealRealization.IsVertexLabelling.cusp_neBot`, `disjoint_cusp`, `tendsto_cusp`,
  `tendsto_mk_cusp`, `exists_le_cusp`: the properties of these filters.
-/

open Filter Topology

namespace Surface

namespace IdealRealization

variable {F E C : Type*} {side : F → Fin 3 → E} {vert : F → Fin 3 → C}

/-- The names `vert f k` of the vertices of a family of ideal triangles are *compatible with the
gluing* of their sides by the labelling `side`: the three vertices of a triangle have different
names, and two glued sides have the same ends, in opposite orders: if the side `k` of the
triangle `f` and the side `l` of the triangle `g` have the same label, then the vertex `k` of `f`
has the name of the vertex `l + 1` of `g`, and the vertex `k + 1` of `f` the name of the vertex
`l` of `g`. -/
structure IsVertexLabelling (side : F → Fin 3 → E) (vert : F → Fin 3 → C) : Prop where
  /-- The three vertices of a triangle have different names. -/
  injective : ∀ f, Function.Injective (vert f)
  /-- Two glued sides have the same ends, in opposite orders. -/
  eq_of_side_eq : ∀ (f g : F) (k l : Fin 3), (f, k) ≠ (g, l) → side f k = side g l →
    vert f k = vert g (l + 1) ∧ vert f (k + 1) = vert g l

/-- The sum of three real numbers indexed by `Fin 3`, written cyclically from any index. -/
theorem sum_cyclic (x : Fin 3 → ℝ) (k : Fin 3) : ∑ i, x i = x k + x (k + 1) + x (k + 2) := by
  rw [Fin.sum_univ_three]
  fin_cases k <;> simp <;> ring

/-- The point of the ideal triangle with the barycentric coordinate `t` at the vertex `k` and
equal coordinates at the two other vertices. -/
noncomputable def nearVertex (k : Fin 3) (t : ℝ) (h0 : 0 < t) (h1 : t < 1) : idealTriangle :=
  ⟨fun j => if j = k then t else (1 - t) / 2, by
    rw [mem_idealTriangle_iff]
    refine ⟨fun i => ?_, ?_, fun i => ?_⟩
    · split_ifs <;> linarith
    · fin_cases k <;> simp <;> ring
    · split_ifs <;> linarith⟩

@[simp]
theorem nearVertex_apply_self (k : Fin 3) (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    (nearVertex k t h0 h1 : Fin 3 → ℝ) k = t :=
  if_pos rfl

/-- A map into a glued space of ideal triangles along which the sum of the squares of the
barycentric coordinates tends to `1` leaves every compact set. -/
theorem tendsto_cocompact_of_tendsto_sumSq {X : Type*} {l : Filter X}
    {q : X → IdealRealization side} (hq : Tendsto (fun z => sumSq side (q z)) l (𝓝 1)) :
    Tendsto q l (cocompact (IdealRealization side)) := by
  refine (hasBasis_cocompact.tendsto_right_iff).2 fun K hK => ?_
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact Eventually.of_forall fun z => by simp
  · obtain ⟨y₀, -, hmax⟩ := hK.exists_isMaxOn hne (continuous_sumSq (side := side)).continuousOn
    filter_upwards [hq.eventually (lt_mem_nhds (sumSq_lt_one y₀))] with z hz hzK
    exact absurd (hmax hzK) (not_le.2 hz)

/-- The points of the ideal triangle whose barycentric coordinates are all at most `1 - ε` form
a compact set, for `ε > 0`: the triangle with neighbourhoods of its three vertices cut off. -/
theorem isCompact_truncated {ε : ℝ} (hε : 0 < ε) :
    IsCompact {x : idealTriangle | ∀ i, (x : Fin 3 → ℝ) i ≤ 1 - ε} := by
  rw [Subtype.isCompact_iff]
  have e : (Subtype.val '' {x : idealTriangle | ∀ i, (x : Fin 3 → ℝ) i ≤ 1 - ε}) =
      stdSimplex ℝ (Fin 3) ∩ ⋂ i : Fin 3, {x : Fin 3 → ℝ | x i ≤ 1 - ε} := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2.1, hy⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨x, h1, fun i => by have := h2 i; linarith⟩, h2, rfl⟩
  rw [e]
  exact (isCompact_stdSimplex ℝ (Fin 3)).inter_right
    (isClosed_iInter fun i => isClosed_le (continuous_apply i) continuous_const)

namespace IsVertexLabelling

/-- Two consecutive vertices of a triangle have different names. -/
theorem ne_add_one (h : IsVertexLabelling side vert) (f : F) (k : Fin 3) :
    vert f k ≠ vert f (k + 1) := fun e =>
  absurd (h.injective f e) (by fin_cases k <;> decide)

/-- The vertices `k` and `k + 2` of a triangle have different names. -/
theorem ne_add_two (h : IsVertexLabelling side vert) (f : F) (k : Fin 3) :
    vert f k ≠ vert f (k + 2) := fun e =>
  absurd (h.injective f e) (by fin_cases k <;> decide)

/-- When the names of the vertices are compatible with the gluing, no label is the label of
three sides. -/
theorem sideLeTwo (h : IsVertexLabelling side vert) : SideLeTwo side := by
  rintro ⟨p, k⟩ ⟨q, l⟩ ⟨r, m⟩ h1 h2
  by_contra hcon
  push Not at hcon
  obtain ⟨n1, n2, n3⟩ := hcon
  have a := h.eq_of_side_eq p q k l n1 h1
  have b := h.eq_of_side_eq q r l m n2 h2
  have c := h.eq_of_side_eq p r k m n3 (h1.trans h2)
  exact h.ne_add_one r m (by rw [← b.2, ← a.1, c.1])

open Classical in
/-- The *height* at the cusp `v`, a function on the glued space: on a triangle with a vertex
named `v` it is the barycentric coordinate at that vertex, and on a triangle without such a
vertex it is `0`.  (The three vertices of a triangle have different names, so at most one term
of the sum is not `0`.) -/
noncomputable def cuspHeight (h : IsVertexLabelling side vert) (v : C) :
    IdealRealization side → ℝ :=
  lift (fun f x => ∑ k : Fin 3, if vert f k = v then (x : Fin 3 → ℝ) k else 0) (by
    rintro ⟨p, x⟩ ⟨q, y⟩ ⟨k, l, hne, hs, hx, hy, h1, h2⟩
    obtain ⟨e1, e2⟩ := h.eq_of_side_eq p q k l hne hs
    simp only at hx hy h1 h2 ⊢
    rw [sum_cyclic _ k, sum_cyclic _ l, hx, hy, h1, h2, e1, e2]
    simp only [ite_self, add_zero]
    exact add_comm _ _)

open Classical in
/-- The height at the cusp `v` of the point of the triangle `f` with the barycentric coordinates
`x`. -/
theorem cuspHeight_mk (h : IsVertexLabelling side vert) (v : C) (f : F) (x : idealTriangle) :
    h.cuspHeight v (IdealRealization.mk side f x) =
      ∑ k : Fin 3, if vert f k = v then (x : Fin 3 → ℝ) k else 0 :=
  rfl

/-- On a triangle whose vertex `k` is named `v`, the height at `v` is the barycentric coordinate
at the vertex `k`. -/
theorem cuspHeight_mk_of_eq (h : IsVertexLabelling side vert) {v : C} {f : F} {k : Fin 3}
    (hv : vert f k = v) (x : idealTriangle) :
    h.cuspHeight v (IdealRealization.mk side f x) = (x : Fin 3 → ℝ) k := by
  rw [cuspHeight_mk, sum_cyclic _ k, if_pos hv,
    if_neg (fun e => h.ne_add_one f k (hv.trans e.symm)),
    if_neg (fun e => h.ne_add_two f k (hv.trans e.symm)), add_zero, add_zero]

/-- On a triangle without vertex named `v`, the height at `v` vanishes. -/
theorem cuspHeight_mk_of_ne (h : IsVertexLabelling side vert) {v : C} {f : F}
    (hv : ∀ k, vert f k ≠ v) (x : idealTriangle) :
    h.cuspHeight v (IdealRealization.mk side f x) = 0 := by
  rw [cuspHeight_mk]
  exact Finset.sum_eq_zero fun k _ => if_neg (hv k)

/-- The height at a cusp is a continuous function on the glued space. -/
theorem continuous_cuspHeight (h : IsVertexLabelling side vert) (v : C) :
    Continuous (h.cuspHeight v) := by
  classical
  refine continuous_lift _ fun f => continuous_finsetSum _ fun k _ => ?_
  split_ifs
  · exact (continuous_apply k).comp continuous_subtype_val
  · exact continuous_const

/-- The height at a cusp is at most `1`. -/
theorem cuspHeight_le_one (h : IsVertexLabelling side vert) (v : C)
    (z : IdealRealization side) : h.cuspHeight v z ≤ 1 := by
  classical
  obtain ⟨f, x, rfl⟩ := exists_rep z
  rw [cuspHeight_mk]
  have hsum : ∑ k : Fin 3, (x : Fin 3 → ℝ) k = 1 := x.2.1.2
  rw [← hsum]
  refine Finset.sum_le_sum fun k _ => ?_
  split_ifs
  · exact le_rfl
  · exact idealTriangle_nonneg x.2 k

/-- The heights at two different cusps add up to at most `1`. -/
theorem cuspHeight_add_le (h : IsVertexLabelling side vert) {v v' : C} (hne : v ≠ v')
    (z : IdealRealization side) : h.cuspHeight v z + h.cuspHeight v' z ≤ 1 := by
  classical
  obtain ⟨f, x, rfl⟩ := exists_rep z
  rw [cuspHeight_mk, cuspHeight_mk, ← Finset.sum_add_distrib]
  have hsum : ∑ k : Fin 3, (x : Fin 3 → ℝ) k = 1 := x.2.1.2
  rw [← hsum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hk := idealTriangle_nonneg x.2 k
  by_cases e : vert f k = v
  · rw [if_pos e, if_neg (fun e' => hne (e.symm.trans e')), add_zero]
  · rw [if_neg e, zero_add]
    split_ifs
    · exact le_rfl
    · exact hk

/-- The square of the height at a cusp is at most the sum of the squares of the barycentric
coordinates. -/
theorem cuspHeight_sq_le (h : IsVertexLabelling side vert) (v : C) (z : IdealRealization side) :
    h.cuspHeight v z ^ 2 ≤ sumSq side z := by
  obtain ⟨f, x, rfl⟩ := exists_rep z
  rw [sumSq_mk]
  by_cases hv : ∃ k, vert f k = v
  · obtain ⟨k, hk⟩ := hv
    rw [h.cuspHeight_mk_of_eq hk, ← sum_sq_cyclic (x : Fin 3 → ℝ) k]
    nlinarith [sq_nonneg ((x : Fin 3 → ℝ) (k + 1)), sq_nonneg ((x : Fin 3 → ℝ) (k + 2))]
  · push Not at hv
    rw [h.cuspHeight_mk_of_ne hv]
    nlinarith [sq_nonneg ((x : Fin 3 → ℝ) 0), sq_nonneg ((x : Fin 3 → ℝ) 1),
      sq_nonneg ((x : Fin 3 → ℝ) 2)]

/-- The filter of the neighbourhoods of the cusp `v` in the glued space: a set belongs to it when
it contains all points whose height at `v` is close enough to `1`. -/
noncomputable def cusp (h : IsVertexLabelling side vert) (v : C) :
    Filter (IdealRealization side) :=
  comap (h.cuspHeight v) (𝓝 1)

/-- The neighbourhoods of a cusp which is a vertex of a triangle form a proper filter: the height
at the cusp takes values arbitrarily close to `1`. -/
theorem cusp_neBot (h : IsVertexLabelling side vert) {v : C} (hv : ∃ f k, vert f k = v) :
    (h.cusp v).NeBot := by
  obtain ⟨f, k, hk⟩ := hv
  refine comap_neBot_iff.2 fun t ht => ?_
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 ht
  have hδ0 : 0 < min ε 1 / 2 := by positivity
  have hδ1 : min ε 1 / 2 < 1 := by
    have := min_le_right ε 1
    linarith
  refine ⟨IdealRealization.mk side f (nearVertex k (1 - min ε 1 / 2) (by linarith) (by linarith)),
    hball ?_⟩
  rw [h.cuspHeight_mk_of_eq hk, nearVertex_apply_self, Metric.mem_ball, Real.dist_eq,
    show 1 - min ε 1 / 2 - 1 = -(min ε 1 / 2) by ring, abs_neg, abs_of_pos hδ0]
  have := min_le_left ε 1
  linarith

/-- The neighbourhoods of two different cusps are disjoint. -/
theorem disjoint_cusp (h : IsVertexLabelling side vert) {v v' : C} (hne : v ≠ v') :
    Disjoint (h.cusp v) (h.cusp v') := by
  have hmem : ∀ w : C, {z | 1 / 2 < h.cuspHeight w z} ∈ h.cusp w := fun w =>
    preimage_mem_comap (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  refine Filter.disjoint_iff.2 ⟨_, hmem v, _, hmem v', Set.disjoint_left.2 fun z hz hz' => ?_⟩
  have := h.cuspHeight_add_le hne z
  simp only [Set.mem_ofPred_eq] at hz hz'
  linarith

/-- A triangle tends to the cusp at each of its vertices: along the points of the ideal triangle
whose barycentric coordinate at the vertex `k` tends to `1`, the points of the triangle `f` tend
to the cusp that names its vertex `k`. -/
theorem tendsto_mk_cusp (h : IsVertexLabelling side vert) {v : C} {f : F} {k : Fin 3}
    (hv : vert f k = v) :
    Tendsto (IdealRealization.mk side f)
      (comap (fun x : idealTriangle => (x : Fin 3 → ℝ) k) (𝓝 1)) (h.cusp v) := by
  refine tendsto_comap_iff.2 ?_
  have : h.cuspHeight v ∘ IdealRealization.mk side f = fun x : idealTriangle => (x : Fin 3 → ℝ) k :=
    funext fun x => h.cuspHeight_mk_of_eq hv x
  rw [this]
  exact tendsto_comap

variable {F' E' : Type*} {side' : F' → Fin 3 → E'}
  {q : IdealRealization side → IdealRealization side'}

/-- A map to a glued space that sends every triangle to a triangle, with the same barycentric
coordinates, leaves every compact set along the neighbourhoods of a cusp: the cusps lie over the
missing vertices. -/
theorem tendsto_cusp (h : IsVertexLabelling side vert)
    (hq : ∀ (f : F) (x : idealTriangle), ∃ f' : F',
      q (IdealRealization.mk side f x) = IdealRealization.mk side' f' x) (v : C) :
    Tendsto q (h.cusp v) (cocompact (IdealRealization side')) := by
  refine tendsto_cocompact_of_tendsto_sumSq ?_
  have hlow : Tendsto (fun z => h.cuspHeight v z ^ 2) (h.cusp v) (𝓝 1) := by
    have := (tendsto_comap (f := h.cuspHeight v) (x := 𝓝 1)).pow 2
    simpa [cusp] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun z => ?_)
    fun z => (sumSq_lt_one _).le
  obtain ⟨f, x, rfl⟩ := exists_rep z
  obtain ⟨f', e⟩ := hq f x
  have := h.cuspHeight_sq_le v (IdealRealization.mk side f x)
  rw [sumSq_mk] at this
  simpa only [e, sumSq_mk] using this

/-- **Every end over a missing vertex is a cusp.**  Let a map to a space glued from finitely many
triangles send every triangle to a triangle, with the same barycentric coordinates.  A proper
filter on the glued space which has a basis of connected sets, and along which the map leaves
every compact set, is finer than the filter of the neighbourhoods of some cusp: the names of the
vertices are all the cusps of the glued space. -/
theorem exists_le_cusp [Finite F'] (h : IsVertexLabelling side vert)
    (hq : ∀ (f : F) (x : idealTriangle), ∃ f' : F',
      q (IdealRealization.mk side f x) = IdealRealization.mk side' f' x)
    {l : Filter (IdealRealization side)} [l.NeBot]
    (hconn : ∀ s ∈ l, ∃ t ∈ l, t ⊆ s ∧ IsPreconnected t)
    (hl : Tendsto q l (cocompact (IdealRealization side'))) : ∃ v : C, l ≤ h.cusp v := by
  -- the points of height more than `1 - ε` at the cusp `w`
  set U : ℝ → C → Set (IdealRealization side) := fun ε w => {z | 1 - ε < h.cuspHeight w z}
    with hU
  have hUopen : ∀ ε w, IsOpen (U ε w) := fun ε w =>
    isOpen_lt continuous_const (h.continuous_cuspHeight w)
  have hUdisj : ∀ ε, ε ≤ 1 / 2 → ∀ w w' z, z ∈ U ε w → z ∈ U ε w' → w = w' := by
    intro ε hε w w' z hz hz'
    by_contra hne
    have := h.cuspHeight_add_le hne z
    simp only [hU, Set.mem_ofPred_eq] at hz hz'
    linarith
  -- far from the compact part of the target, a point is high at some cusp
  have hfar : ∀ ε, 0 < ε → ⋃ w, U ε w ∈ l := by
    intro ε hε
    have hK : IsCompact (⋃ f' : F', IdealRealization.mk side' f' ''
        {x : idealTriangle | ∀ i, (x : Fin 3 → ℝ) i ≤ 1 - ε}) :=
      isCompact_iUnion fun f' => (isCompact_truncated hε).image (continuous_mk side' f')
    refine mem_of_superset (hl hK.compl_mem_cocompact) fun z hz => ?_
    obtain ⟨f, x, rfl⟩ := exists_rep z
    obtain ⟨f', e⟩ := hq f x
    have hx : ¬ ∀ i, (x : Fin 3 → ℝ) i ≤ 1 - ε := fun hx =>
      hz (by rw [e]; exact Set.mem_iUnion.2 ⟨f', x, hx, rfl⟩)
    push Not at hx
    obtain ⟨i, hi⟩ := hx
    refine Set.mem_iUnion.2 ⟨vert f i, ?_⟩
    simp only [hU, Set.mem_ofPred_eq]
    rw [h.cuspHeight_mk_of_eq rfl]
    exact hi
  -- a connected member of the filter far from the compact part is high at one cusp
  have hone : ∀ ε, 0 < ε → ε ≤ 1 / 2 → ∃ w, U ε w ∈ l := by
    intro ε hε hε2
    obtain ⟨t, ht, hsub, hpre⟩ := hconn _ (hfar ε hε)
    obtain ⟨z₀, hz₀⟩ := l.nonempty_of_mem ht
    obtain ⟨w, hw⟩ := Set.mem_iUnion.1 (hsub hz₀)
    refine ⟨w, mem_of_superset ht ?_⟩
    refine hpre.subset_left_of_subset_union (hUopen ε w)
      (isOpen_iUnion fun w' => isOpen_iUnion fun _ : w' ≠ w => hUopen ε w') ?_ ?_ ⟨z₀, hz₀, hw⟩
    · refine Set.disjoint_left.2 fun z hz hz' => ?_
      obtain ⟨w', hz'⟩ := Set.mem_iUnion.1 hz'
      obtain ⟨hne, hz'⟩ := Set.mem_iUnion.1 hz'
      exact hne (hUdisj ε hε2 w' w z hz' hz)
    · intro z hz
      obtain ⟨w', hw'⟩ := Set.mem_iUnion.1 (hsub hz)
      by_cases e : w' = w
      · exact Or.inl (e ▸ hw')
      · exact Or.inr (Set.mem_iUnion.2 ⟨w', Set.mem_iUnion.2 ⟨e, hw'⟩⟩)
  obtain ⟨v, hv⟩ := hone (1 / 2) (by norm_num) le_rfl
  have hall : ∀ ε, 0 < ε → U ε v ∈ l := by
    intro ε hε
    by_cases hε2 : ε ≤ 1 / 2
    · obtain ⟨w, hw⟩ := hone ε hε hε2
      obtain ⟨z, hz1, hz2⟩ := l.nonempty_of_mem (inter_mem hv hw)
      have e : v = w := by
        refine hUdisj (1 / 2) le_rfl v w z hz1 ?_
        simp only [hU, Set.mem_ofPred_eq] at hz2 ⊢
        linarith
      exact e ▸ hw
    · refine mem_of_superset hv fun z hz => ?_
      simp only [hU, Set.mem_ofPred_eq] at hz ⊢
      linarith
  refine ⟨v, fun s hs => ?_⟩
  obtain ⟨t, ht, hts⟩ := hs
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 ht
  refine mem_of_superset (hall ε hε) fun z hz => hts (hball ?_)
  have h1 := h.cuspHeight_le_one v z
  simp only [hU, Set.mem_ofPred_eq] at hz
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith

end IsVertexLabelling

end IdealRealization

end Surface
