/-
Faces and sides in a space glued from any family of ideal triangles: incidence, closedness, local
finiteness, separation.
-/
import Canon.Lemmas.Surface.IdealRealization.BoundaryComponents
import Canon.Lemmas.Surface.IdealRealization.ClosedFaces
import Canon.Lemmas.Surface.IdealRealization.Hausdorff
import Canon.Lemmas.Surface.IdealRealization.SimplyConnected
import Canon.Lemmas.Surface.IdealRealization.TreeCover

/-!
# Faces and sides of a glued space of ideal triangles

Let `side : F → Fin 3 → E` be a labelling of the sides of a family of ideal triangles in which no
label is carried by three sides.  The family may be infinite, as in the universal cover of a
triangulated surface.  This file records which points of the glued space lie in a given face or
on a given side, and the point-set facts that follow: faces and sides are closed, the faces form
a locally finite family, and the glued space is a Hausdorff space.

## Main statements

* `Surface.IdealRealization.mk_mem_range_mk_iff`, `mk_mem_sideSet_iff`: the points of a triangle
  that lie in a face, on a side.
* `Surface.IdealRealization.isClosed_range_mk`, `isClosed_sideSet`, `isPreconnected_sideSet`.
* `Surface.IdealRealization.locallyFinite_range_mk`: the faces are locally finite.
* `Surface.IdealRealization.t2Space_of_sideLeTwo`: the glued space is a Hausdorff space.
* `Surface.IdealRealization.isCompact_range_mk_inter_sumSq_le`,
  `Surface.IdealRealization.not_isCompact_of_sideSet_subset`: the truncated faces are compact,
  and a set containing the far part of a side is not.
-/

open Set Topology

namespace Surface

namespace IdealRealization

open IdealTriangulation DiagonalExchange

variable {F E : Type*} {side : F → Fin 3 → E}

/-- A subset of the glued space is closed exactly when its trace on every triangle is closed. -/
theorem isClosed_iff {A : Set (IdealRealization side)} :
    IsClosed A ↔ ∀ f : F, IsClosed {x : idealTriangle | mk side f x ∈ A} := by
  rw [← isOpen_compl_iff, isOpen_iff]
  refine forall_congr' fun f => ?_
  rw [← isOpen_compl_iff]
  rfl

/-- The points of the triangle `c` that lie in the face `a`: all of them if `c = a`, and
otherwise the points of the sides of `c` glued to sides of `a`. -/
theorem mk_mem_range_mk_iff (hs : SideLeTwo side) {c a : F} {u : idealTriangle} :
    mk side c u ∈ range (mk side a) ↔
      c = a ∨ ∃ m n : Fin 3, (c, m) ≠ (a, n) ∧ side c m = side a n ∧
        (u : Fin 3 → ℝ) (m + 2) = 0 := by
  constructor
  · rintro ⟨y, hy⟩
    rcases (mk_eq_mk_iff hs).1 hy with ⟨rfl, rfl⟩ | ⟨n, m, hne, hside, -, hu0, -, -⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨m, n, fun h => hne h.symm, hside.symm, hu0⟩
  · rintro (rfl | ⟨m, n, hne, hside, hu⟩)
    · exact ⟨u, rfl⟩
    · exact ⟨_, (mk_eq_mk_of_glued (sideGlued_sideSwap hne hside hu)).symm⟩

/-- The points of the triangle `c` that lie on the side `k` of the face `a`: the points of the
sides of `c` with the label of that side. -/
theorem mk_mem_sideSet_iff (hs : SideLeTwo side) {c a : F} {k : Fin 3} {u : idealTriangle} :
    mk side c u ∈ sideSet side a k ↔
      ∃ m : Fin 3, side c m = side a k ∧ (u : Fin 3 → ℝ) (m + 2) = 0 := by
  constructor
  · rintro ⟨y, hy0, hy⟩
    rcases (mk_eq_mk_iff hs).1 hy with ⟨rfl, rfl⟩ | ⟨n, m, hne, hside, hy0', hu0, -, -⟩
    · exact ⟨k, rfl, hy0⟩
    · obtain rfl : n = k := side_unique y.2 hy0' hy0
      exact ⟨m, hside.symm, hu0⟩
  · rintro ⟨m, hside, hu⟩
    by_cases h : (c, m) = (a, k)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨u, hu, rfl⟩
    · refine ⟨sideSwap k m u, ?_, (mk_eq_mk_of_glued (sideGlued_sideSwap h hside hu)).symm⟩
      show tri k _ _ _ (k + 2) = 0
      rw [tri_add_two]
      exact hu

/-- Two sides with the same label are the same subset of the glued space. -/
theorem sideSet_eq_of_side_eq (hs : SideLeTwo side) {a b : F} {k l : Fin 3}
    (h : side a k = side b l) : sideSet side a k = sideSet side b l := by
  ext z
  obtain ⟨c, u, rfl⟩ := exists_rep z
  rw [mk_mem_sideSet_iff hs, mk_mem_sideSet_iff hs, h]

/-- A point of two sides: the two sides have the same label. -/
theorem side_eq_of_mem_sideSet (hs : SideLeTwo side) {a b : F} {k l : Fin 3}
    {z : IdealRealization side} (hz : z ∈ sideSet side a k) (hz' : z ∈ sideSet side b l) :
    side a k = side b l := by
  obtain ⟨c, u, rfl⟩ := exists_rep z
  obtain ⟨m, hm, hu⟩ := (mk_mem_sideSet_iff hs).1 hz
  obtain ⟨m', hm', hu'⟩ := (mk_mem_sideSet_iff hs).1 hz'
  obtain rfl : m = m' := side_unique u.2 hu hu'
  rw [← hm, ← hm']

/-- A face that contains a point of a side has a side with the same label. -/
theorem exists_side_eq_of_mem_sideSet (hs : SideLeTwo side) {a d : F} {k : Fin 3}
    {z : IdealRealization side} (hz : z ∈ sideSet side a k) (hzd : z ∈ range (mk side d)) :
    ∃ n : Fin 3, side d n = side a k := by
  obtain ⟨c, u, rfl⟩ := exists_rep z
  obtain ⟨m, hm, hu⟩ := (mk_mem_sideSet_iff hs).1 hz
  rcases (mk_mem_range_mk_iff hs).1 hzd with rfl | ⟨m', n, -, hside, hu'⟩
  · exact ⟨m, hm⟩
  · obtain rfl : m = m' := side_unique u.2 hu hu'
    exact ⟨n, hside.symm.trans hm⟩

/-- A side lies in its face. -/
theorem sideSet_subset_range_mk (side : F → Fin 3 → E) (a : F) (k : Fin 3) :
    sideSet side a k ⊆ range (mk side a) := by
  rintro _ ⟨x, -, rfl⟩
  exact ⟨x, rfl⟩

/-- The faces of the glued space are closed. -/
theorem isClosed_range_mk (hs : SideLeTwo side) (a : F) : IsClosed (range (mk side a)) := by
  rw [isClosed_iff]
  intro c
  have h : {u : idealTriangle | mk side c u ∈ range (mk side a)} =
      {_u : idealTriangle | c = a} ∪ ⋃ m : Fin 3, ⋃ n : Fin 3,
        {u : idealTriangle | ((c, m) ≠ (a, n) ∧ side c m = side a n) ∧
          u ∈ {u : idealTriangle | (u : Fin 3 → ℝ) (m + 2) = 0}} := by
    ext u
    rw [mem_ofPred_eq, mk_mem_range_mk_iff hs]
    simp only [mem_union, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro (h | ⟨m, n, h1, h2, h3⟩)
      · exact Or.inl h
      · exact Or.inr ⟨m, n, ⟨h1, h2⟩, h3⟩
    · rintro (h | ⟨m, n, ⟨h1, h2⟩, h3⟩)
      · exact Or.inl h
      · exact Or.inr ⟨m, n, h1, h2, h3⟩
  rw [h]
  exact isClosed_const.union (isClosed_iUnion_of_finite fun m => isClosed_iUnion_of_finite fun n =>
    isClosed_setOf_and _ (isClosed_eq (continuous_coord (m + 2)) continuous_const))

/-- The sides of the glued space are closed. -/
theorem isClosed_sideSet (hs : SideLeTwo side) (a : F) (k : Fin 3) :
    IsClosed (sideSet side a k) := by
  rw [isClosed_iff]
  intro c
  have h : {u : idealTriangle | mk side c u ∈ sideSet side a k} =
      ⋃ m : Fin 3, {u : idealTriangle | side c m = side a k ∧
        u ∈ {u : idealTriangle | (u : Fin 3 → ℝ) (m + 2) = 0}} := by
    ext u
    rw [mem_ofPred_eq, mk_mem_sideSet_iff hs]
    simp only [mem_iUnion, mem_ofPred_eq]
  rw [h]
  exact isClosed_iUnion_of_finite fun m =>
    isClosed_setOf_and _ (isClosed_eq (continuous_coord (m + 2)) continuous_const)

/-- The sides of the glued space are connected. -/
theorem isPreconnected_sideSet (side : F → Fin 3 → E) (a : F) (k : Fin 3) :
    IsPreconnected (sideSet side a k) :=
  (isConnected_side k).isPreconnected.image _ (continuous_mk side a).continuousOn

/-- At most two sides carry a given label. -/
theorem finite_setOf_side_eq (hs : SideLeTwo side) (e : E) :
    {p : F × Fin 3 | side p.1 p.2 = e}.Finite := by
  by_cases h0 : ∃ p₀ : F × Fin 3, side p₀.1 p₀.2 = e
  · obtain ⟨p₀, hp₀⟩ := h0
    by_cases h1 : ∃ p₁ : F × Fin 3, side p₁.1 p₁.2 = e ∧ p₁ ≠ p₀
    · obtain ⟨p₁, hp₁, hne⟩ := h1
      refine (toFinite {p₀, p₁}).subset fun p hp => ?_
      rcases hs p p₀ p₁ (hp.trans hp₀.symm) (hp₀.trans hp₁.symm) with h | h | h
      · exact Or.inl h
      · exact absurd h.symm hne
      · exact Or.inr h
    · push Not at h1
      exact (finite_singleton p₀).subset fun p hp => h1 p hp
  · push Not at h0
    exact finite_empty.subset fun p hp => h0 p hp

/-- The faces of the glued space form a locally finite family. -/
theorem locallyFinite_range_mk (hs : SideLeTwo side) :
    LocallyFinite fun a : F => range (mk side a) := by
  intro z
  obtain ⟨c, u, rfl⟩ := exists_rep z
  by_cases hpos : ∀ i, 0 < (u : Fin 3 → ℝ) i
  · refine ⟨faceNhd side c, (isOpen_faceNhd hs c).mem_nhds ⟨u, rfl, hpos⟩,
      (finite_singleton c).subset ?_⟩
    rintro a ⟨_, ⟨y, rfl⟩, hy⟩
    exact eq_of_mk_mem_faceNhd hs hy
  · push Not at hpos
    obtain ⟨i, hi⟩ := hpos
    have hi0 : (u : Fin 3 → ℝ) i = 0 := le_antisymm hi (idealTriangle_nonneg u.2 i)
    obtain ⟨k, hk⟩ := exists_side_of_eq_zero hi0
    refine ⟨edgeNhd side (side c k),
      (isOpen_edgeNhd hs _).mem_nhds ⟨c, u, k, rfl, nearSide_of_side u.2 hk, rfl⟩,
      ((finite_setOf_side_eq hs (side c k)).image Prod.fst).subset ?_⟩
    rintro a ⟨_, ⟨y, rfl⟩, hy⟩
    obtain ⟨j, -, hj⟩ := (mk_mem_edgeNhd_iff hs).1 hy
    exact ⟨(a, j), hj, rfl⟩

/-- The points of the triangles glued to a given point: the point itself and its reflections in
the sides on which it lies. -/
theorem mk_eq_mk_iff_sideSwap (hs : SideLeTwo side) {f g : F} {x y : idealTriangle} :
    mk side f x = mk side g y ↔ (f = g ∧ x = y) ∨ ∃ k l : Fin 3, (f, k) ≠ (g, l) ∧
      side f k = side g l ∧ (y : Fin 3 → ℝ) (l + 2) = 0 ∧ x = sideSwap k l y := by
  rw [mk_eq_mk_iff hs]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · intro h
    obtain ⟨l, k, hne, hside, hy, hx⟩ := h.symm.exists_eq_sideSwap
    exact ⟨k, l, fun h => hne h.symm, hside.symm, hy, hx⟩
  · rintro ⟨k, l, hne, hside, hy, rfl⟩
    exact (sideGlued_sideSwap (fun h => hne h.symm) hside.symm hy).symm

/-- The quotient map from the disjoint union of the triangles onto the glued space is a closed
map. -/
theorem isClosedMap_sigma_mk (hs : SideLeTwo side) :
    IsClosedMap fun p : (_ : F) × idealTriangle => mk side p.1 p.2 := by
  intro C hC
  rw [isClosed_iff]
  intro g
  have h : {y : idealTriangle | mk side g y ∈
        (fun p : (_ : F) × idealTriangle => mk side p.1 p.2) '' C} =
      {y : idealTriangle | (⟨g, y⟩ : (_ : F) × idealTriangle) ∈ C} ∪ ⋃ l : Fin 3,
        {y : idealTriangle | (y : Fin 3 → ℝ) (l + 2) = 0 ∧ ∃ (f : F) (k : Fin 3),
          (f, k) ≠ (g, l) ∧ side f k = side g l ∧
          (⟨f, sideSwap k l y⟩ : (_ : F) × idealTriangle) ∈ C} := by
    ext y
    simp only [mem_ofPred_eq, mem_image, mem_union, mem_iUnion]
    constructor
    · rintro ⟨⟨f, x⟩, hp, hxy⟩
      rcases (mk_eq_mk_iff_sideSwap hs).1 hxy with ⟨rfl, rfl⟩ | ⟨k, l, hne, hside, hy, rfl⟩
      · exact Or.inl hp
      · exact Or.inr ⟨l, hy, f, k, hne, hside, hp⟩
    · rintro (hp | ⟨l, hy, f, k, hne, hside, hp⟩)
      · exact ⟨⟨g, y⟩, hp, rfl⟩
      · exact ⟨⟨f, sideSwap k l y⟩, hp,
          (mk_eq_mk_iff_sideSwap hs).2 (Or.inr ⟨k, l, hne, hside, hy, rfl⟩)⟩
  rw [h]
  refine (hC.preimage (continuous_sigmaMk (i := g))).union (isClosed_iUnion_of_finite fun l => ?_)
  by_cases hpart : ∃ (f₀ : F) (k₀ : Fin 3), (f₀, k₀) ≠ (g, l) ∧ side f₀ k₀ = side g l
  · obtain ⟨f₀, k₀, hne₀, hside₀⟩ := hpart
    have h' : {y : idealTriangle | (y : Fin 3 → ℝ) (l + 2) = 0 ∧ ∃ (f : F) (k : Fin 3),
          (f, k) ≠ (g, l) ∧ side f k = side g l ∧
          (⟨f, sideSwap k l y⟩ : (_ : F) × idealTriangle) ∈ C} =
        {y : idealTriangle | (y : Fin 3 → ℝ) (l + 2) = 0} ∩
          (fun y : idealTriangle => (⟨f₀, sideSwap k₀ l y⟩ : (_ : F) × idealTriangle)) ⁻¹' C := by
      ext y
      constructor
      · rintro ⟨hy, f, k, hne, hside, hp⟩
        rcases hs (f, k) (g, l) (f₀, k₀) hside hside₀.symm with h1 | h1 | h1
        · exact absurd h1 hne
        · exact absurd h1.symm hne₀
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
          exact ⟨hy, hp⟩
      · rintro ⟨hy, hp⟩
        exact ⟨hy, f₀, k₀, hne₀, hside₀, hp⟩
    rw [h']
    exact (isClosed_eq (continuous_coord (l + 2)) continuous_const).inter
      (hC.preimage ((continuous_sigmaMk (i := f₀)).comp (continuous_sideSwap k₀ l)))
  · have h' : {y : idealTriangle | (y : Fin 3 → ℝ) (l + 2) = 0 ∧ ∃ (f : F) (k : Fin 3),
          (f, k) ≠ (g, l) ∧ side f k = side g l ∧
          (⟨f, sideSwap k l y⟩ : (_ : F) × idealTriangle) ∈ C} = ∅ := by
      ext y
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨-, f, k, hne, hside, -⟩
      exact hpart ⟨f, k, hne, hside⟩
    rw [h']
    exact isClosed_empty

/-- Every point of the glued space comes from finitely many points of the triangles. -/
theorem finite_preimage_sigma_mk (hs : SideLeTwo side) (z : IdealRealization side) :
    ((fun p : (_ : F) × idealTriangle => mk side p.1 p.2) ⁻¹' {z}).Finite := by
  obtain ⟨g, y, rfl⟩ := exists_rep z
  have hfin : (⋃ l : Fin 3, (fun p : F × Fin 3 =>
      (⟨p.1, sideSwap p.2 l y⟩ : (_ : F) × idealTriangle)) ''
        {p : F × Fin 3 | side p.1 p.2 = side g l}).Finite :=
    finite_iUnion fun l => (finite_setOf_side_eq hs (side g l)).image _
  refine ((finite_singleton (⟨g, y⟩ : (_ : F) × idealTriangle)).union hfin).subset ?_
  rintro ⟨f, x⟩ hp
  rcases (mk_eq_mk_iff_sideSwap hs).1 hp with ⟨rfl, rfl⟩ | ⟨k, l, -, hside, -, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (mem_iUnion.2 ⟨l, (f, k), hside, rfl⟩)

/-- **The glued space is a Hausdorff space**, for any family of ideal triangles in which no label
is carried by three sides. -/
theorem t2Space_of_sideLeTwo (hs : SideLeTwo side) : T2Space (IdealRealization side) :=
  t2Space_of_isClosedMap_of_finite_fibre
    (fun z => by
      obtain ⟨f, x, rfl⟩ := exists_rep z
      exact ⟨⟨f, x⟩, rfl⟩)
    (isClosedMap_sigma_mk hs) (finite_preimage_sigma_mk hs)

/-! ### Truncations: the part of a face away from the missing vertices -/

/-- The points of the ideal triangle at which the sum of the squares of the barycentric
coordinates is at most `r` form a compact set, for `r < 1`. -/
theorem isCompact_setOf_sum_sq_le {r : ℝ} (hr : r < 1) :
    IsCompact {x : idealTriangle |
      (x : Fin 3 → ℝ) 0 ^ 2 + (x : Fin 3 → ℝ) 1 ^ 2 + (x : Fin 3 → ℝ) 2 ^ 2 ≤ r} := by
  rw [Subtype.isCompact_iff]
  have e : (Subtype.val '' {x : idealTriangle |
        (x : Fin 3 → ℝ) 0 ^ 2 + (x : Fin 3 → ℝ) 1 ^ 2 + (x : Fin 3 → ℝ) 2 ^ 2 ≤ r}) =
      stdSimplex ℝ (Fin 3) ∩ {x : Fin 3 → ℝ | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ r} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2.1, hy⟩
    · rintro ⟨h1, h2⟩
      have h2' : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ r := h2
      refine ⟨⟨x, h1, fun i hi => ?_⟩, h2, rfl⟩
      have h3 : (1 : ℝ) ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
        fin_cases i
        · have hi' : x 0 = 1 := hi
          nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
        · have hi' : x 1 = 1 := hi
          nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]
        · have hi' : x 2 = 1 := hi
          nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      linarith
  rw [e]
  exact (isCompact_stdSimplex ℝ (Fin 3)).inter_right
    (isClosed_le (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2) |>.add
      ((continuous_apply 2).pow 2)) continuous_const)

/-- The part of a face on which the sum of squares is at most `r` is compact, for `r < 1`. -/
theorem isCompact_range_mk_inter_sumSq_le (side : F → Fin 3 → E) (a : F) {r : ℝ} (hr : r < 1) :
    IsCompact (range (mk side a) ∩ {z | sumSq side z ≤ r}) := by
  have e : range (mk side a) ∩ {z | sumSq side z ≤ r} = mk side a '' {x : idealTriangle |
      (x : Fin 3 → ℝ) 0 ^ 2 + (x : Fin 3 → ℝ) 1 ^ 2 + (x : Fin 3 → ℝ) 2 ^ 2 ≤ r} := by
    ext z
    constructor
    · rintro ⟨⟨x, rfl⟩, hx⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, rfl⟩, hx⟩
  rw [e]
  exact (isCompact_setOf_sum_sq_le hr).image (continuous_mk side a)

/-- Every side has points at which the sum of squares is as close to `1` as one wishes: the
points near its two missing ends. -/
theorem exists_mem_sideSet_sumSq_gt (side : F → Fin 3 → E) (a : F) (k : Fin 3) {r : ℝ}
    (hr : r < 1) : ∃ z ∈ sideSet side a k, r < sumSq side z := by
  obtain ⟨t, ht0, ht1, htr⟩ : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ r < (1 - t) ^ 2 + t ^ 2 := by
    refine ⟨(1 - max r 0) / 4, ?_, ?_, ?_⟩
    · have := max_lt hr zero_lt_one
      linarith
    · have := le_max_right r 0
      linarith
    · have h1 := le_max_left r 0
      have h2 := le_max_right r 0
      have h3 := max_lt hr zero_lt_one
      nlinarith
  have hmem : tri k (1 - t) t 0 ∈ idealTriangle :=
    tri_mem k (by linarith) ht0.le le_rfl (by ring) (by linarith) ht1 zero_lt_one
  refine ⟨mk side a ⟨_, hmem⟩, ⟨⟨_, hmem⟩, tri_add_two k _ _ _, rfl⟩, ?_⟩
  rw [sumSq_mk, ← sum_sq_cyclic _ k]
  show r < tri k (1 - t) t 0 k ^ 2 + tri k (1 - t) t 0 (k + 1) ^ 2 + tri k (1 - t) t 0 (k + 2) ^ 2
  rw [tri_self, tri_add_one, tri_add_two]
  linarith

/-- A set that contains the points of a side at which the sum of squares exceeds `r`, with
`r < 1`, is not compact. -/
theorem not_isCompact_of_sideSet_subset {A : Set (IdealRealization side)} {a : F} {k : Fin 3}
    {r : ℝ} (hr : r < 1) (hA : ∀ z ∈ sideSet side a k, r < sumSq side z → z ∈ A) :
    ¬ IsCompact A := by
  intro hc
  obtain ⟨z₀, hz₀, hz₀r⟩ := exists_mem_sideSet_sumSq_gt side a k hr
  obtain ⟨y₀, -, hmax⟩ := hc.exists_isMaxOn ⟨z₀, hA z₀ hz₀ hz₀r⟩
    (continuous_sumSq (side := side)).continuousOn
  obtain ⟨z₁, hz₁, hz₁r⟩ := exists_mem_sideSet_sumSq_gt side a k
    (max_lt hr (sumSq_lt_one y₀))
  exact absurd (hmax (hA z₁ hz₁ ((le_max_left _ _).trans_lt hz₁r)))
    (not_le.2 ((le_max_right _ _).trans_lt hz₁r))

/-- A point of a face that is not in the interior of the face lies on one of its sides. -/
theorem exists_mem_sideSet_of_notMem_faceNhd {a : F} {z : IdealRealization side}
    (hz : z ∈ range (mk side a)) (hz' : z ∉ faceNhd side a) :
    ∃ m : Fin 3, z ∈ sideSet side a m := by
  obtain ⟨u, rfl⟩ := hz
  by_contra hcon
  push Not at hcon
  refine hz' ⟨u, rfl, fun i => lt_of_le_of_ne (idealTriangle_nonneg u.2 i) fun h0 => ?_⟩
  obtain ⟨m, hm⟩ := exists_side_of_eq_zero h0.symm
  exact hcon m ⟨u, hm, rfl⟩

/-- The interior of a face lies in the face. -/
theorem faceNhd_subset_range_mk (side : F → Fin 3 → E) (a : F) :
    faceNhd side a ⊆ range (mk side a) := by
  rintro _ ⟨x, rfl, -⟩
  exact ⟨x, rfl⟩

/-- The faces met by a subset of the union of a compact set and a side are finite in number. -/
theorem finite_setOf_inter_range_mk_nonempty (hs : SideLeTwo side)
    {A K : Set (IdealRealization side)} {a : F} {k : Fin 3} (hK : IsCompact K)
    (hA : A ⊆ K ∪ sideSet side a k) :
    {c : F | (A ∩ range (mk side c)).Nonempty}.Finite := by
  refine (((locallyFinite_range_mk hs).finite_nonempty_inter_compact hK).union
    ((finite_setOf_side_eq hs (side a k)).image Prod.fst)).subset ?_
  rintro c ⟨z, hzA, hzc⟩
  rcases hA hzA with hzK | hzs
  · exact Or.inl ⟨z, hzc, hzK⟩
  · obtain ⟨n, hn⟩ := exists_side_eq_of_mem_sideSet hs hzs hzc
    exact Or.inr ⟨(c, n), hn, rfl⟩

end IdealRealization

end Surface
