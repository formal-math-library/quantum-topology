/-
A strip of the plane, cut into infinitely many triangles.
-/
import Canon.Lemmas.SimplicialComplex.HalvedSegment
import Canon.Lemmas.SimplicialComplex.LinearBijOn
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Boundary

/-!
# An infinite strip of triangles

The strip between two parallel lines in space, cut into triangles by a zigzag line with one corner
for each integer.  It is connected, and the link of each of its vertices is an arc, as in a surface
with boundary.  It is no combinatorial surface only because it has infinitely many triangles.

* `Published3.Polyhedral.strip`
* `Published3.Polyhedral.isCombinatorialBall_link_strip`
* `Published3.Polyhedral.infinite_faces_strip`
-/

noncomputable section

namespace Published3.Polyhedral

open Geometry Geometry.SimplicialComplex

/-- A point of a simplex with the largest value of a linear form lies in the face of the vertices
with this value. -/
theorem mem_convexHull_filter_eq {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Finset E}
    {f : E →ₗ[ℝ] ℝ} {c : ℝ} (hs : ∀ v ∈ s, f v ≤ c) {x : E} (hx : x ∈ convexHull ℝ (s : Set E))
    (hc : f x = c) : x ∈ convexHull ℝ (s.filter (f · = c) : Set E) := by
  obtain ⟨w, hw, hw1, rfl⟩ := Finset.mem_convexHull'.1 hx
  have hzero : ∀ v ∈ s, w v * (c - f v) = 0 := by
    refine (Finset.sum_eq_zero_iff_of_nonneg fun v hv =>
      mul_nonneg (hw v hv) (sub_nonneg.2 (hs v hv))).1 ?_
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
    rw [← hc, map_sum]
    simp
  have hout : ∀ v ∈ s, v ∉ s.filter (f · = c) → w v = 0 := fun v hv hv' =>
    (mul_eq_zero.1 (hzero v hv)).resolve_right fun h =>
      hv' (Finset.mem_filter.2 ⟨hv, (sub_eq_zero.1 h).symm⟩)
  refine Finset.mem_convexHull'.2 ⟨w, fun v hv => hw v (Finset.mem_filter.1 hv).1, ?_, ?_⟩
  · rw [← hw1]
    exact Finset.sum_subset (Finset.filter_subset _ _) hout
  · exact Finset.sum_subset (Finset.filter_subset _ _) fun v hv hv' => by
      rw [hout v hv hv', zero_smul]

/-! ### The zigzag line -/

/-- The corner with number `k` of the zigzag line, a staircase in the plane `z = 1` whose steps have
length one. -/
def corner (k : ℤ) : Fin 3 → ℝ := ![((k + 1) / 2 : ℤ), (k / 2 : ℤ), 1]

/-- One of the coordinates takes the same value at the corners `k` and `k + 1` and at no other
corner, and it does not decrease along the zigzag line. -/
theorem exists_coordinate_corner (k : ℤ) : ∃ i : Fin 3, ∃ c : ℝ,
    (∀ j ≤ k + 1, corner j i ≤ c) ∧ (∀ j ≥ k, c ≤ corner j i) ∧
      ∀ j, corner j i = c ↔ j = k ∨ j = k + 1 := by
  obtain ⟨m, rfl | rfl⟩ := k.even_or_odd'
  · refine ⟨1, m, fun j hj => ?_, fun j hj => ?_, fun j => ?_⟩ <;>
      simp only [corner, Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_le, Int.cast_inj] <;>
      omega
  · refine ⟨0, (m + 1 : ℤ), fun j hj => ?_, fun j hj => ?_, fun j => ?_⟩ <;>
      simp only [corner, Matrix.cons_val_zero, Int.cast_le, Int.cast_inj] <;>
      omega

/-- The first two coordinates of a corner add up to its number. -/
theorem corner_add (k : ℤ) : corner k 0 + corner k 1 = k := by
  simp only [corner, Matrix.cons_val_one, Matrix.cons_val_zero]
  norm_cast
  omega

/-- Different numbers have different corners. -/
theorem corner_injective : Function.Injective corner := fun j k h => by
  have := corner_add j
  rw [h, corner_add] at this
  exact_mod_cast this.symm

/-- No coordinate decreases along the zigzag line. -/
theorem corner_monotone : Monotone corner := fun j k h i => by
  fin_cases i
  · simpa [corner] using Int.ediv_le_ediv two_pos (add_le_add_left h 1)
  · simpa [corner] using Int.ediv_le_ediv two_pos h
  · simp [corner]

/-- Three successive corners span a triangle. -/
theorem affineIndependent_corner (k : ℤ) :
    AffineIndependent ℝ ![corner k, corner (k + 1), corner (k + 2)] := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw h
  rw [Finset.weightedVSub_eq_linear_combination _ hw] at h
  have hsum (i : Fin 3) :
      w 0 * corner k i + w 1 * corner (k + 1) i + w 2 * corner (k + 2) i = 0 := by
    simpa [Fin.sum_univ_three] using congrFun h i
  rw [Fin.sum_univ_three] at hw
  have h0 : w 0 = 0 := by
    obtain ⟨i, c, -, -, hi⟩ := exists_coordinate_corner (k + 1)
    have hs := hsum i
    rw [(hi (k + 1)).2 (by omega), (hi (k + 2)).2 (by omega)] at hs
    refine (mul_eq_zero.1 (show w 0 * (corner k i - c) = 0 by
      linear_combination hs - c * hw)).resolve_right (sub_ne_zero.2 fun h => ?_)
    have := (hi k).1 h
    omega
  have h2 : w 2 = 0 := by
    obtain ⟨i, c, -, -, hi⟩ := exists_coordinate_corner k
    have hs := hsum i
    rw [(hi k).2 (by omega), (hi (k + 1)).2 (by omega)] at hs
    refine (mul_eq_zero.1 (show w 2 * (corner (k + 2) i - c) = 0 by
      linear_combination hs - c * hw)).resolve_right (sub_ne_zero.2 fun h => ?_)
    have := (hi (k + 2)).1 h
    omega
  intro i
  fin_cases i
  exacts [h0, by simpa [h0, h2] using hw, h2]

/-! ### The triangles -/

/-- The triangle with the number `k` of the strip. -/
def stripTriangle (k : ℤ) : Finset (Fin 3 → ℝ) := {corner k, corner (k + 1), corner (k + 2)}

/-- The vertices of the triangle with the number `k` are the corners `k`, `k + 1` and `k + 2`. -/
theorem mem_stripTriangle {k : ℤ} {v : Fin 3 → ℝ} :
    v ∈ stripTriangle k ↔ ∃ j, k ≤ j ∧ j ≤ k + 2 ∧ corner j = v := by
  simp only [stripTriangle, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl)
    exacts [⟨k, by omega, by omega, rfl⟩, ⟨k + 1, by omega, by omega, rfl⟩,
      ⟨k + 2, by omega, by omega, rfl⟩]
  · rintro ⟨j, h1, h2, rfl⟩
    simp only [corner_injective.eq_iff]
    omega

/-- The vertices of a face of a triangle of the strip are independent. -/
theorem affineIndependent_stripTriangle {k : ℤ} {s : Finset (Fin 3 → ℝ)}
    (hs : s ⊆ stripTriangle k) : AffineIndependent ℝ ((↑) : s → Fin 3 → ℝ) := by
  refine (affineIndependent_corner k).range.mono fun v hv => ?_
  have := hs (Finset.mem_coe.1 hv)
  simp only [stripTriangle, Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with rfl | rfl | rfl
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

/-- Two triangles of the strip meet in a common face. -/
theorem mem_convexHull_inter_of_lt {k l : ℤ} (hkl : k < l) {s t : Finset (Fin 3 → ℝ)}
    (hs : s ⊆ stripTriangle k) (ht : t ⊆ stripTriangle l) {x : Fin 3 → ℝ}
    (hxs : x ∈ convexHull ℝ (s : Set (Fin 3 → ℝ))) (hxt : x ∈ convexHull ℝ (t : Set (Fin 3 → ℝ))) :
    x ∈ convexHull ℝ ((s : Set (Fin 3 → ℝ)) ∩ t) := by
  obtain ⟨i, c, hle, hge, hi⟩ := exists_coordinate_corner (k + 1)
  set f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
  have hs' : ∀ v ∈ s, f v ≤ c := fun v hv => by
    obtain ⟨j, -, hj, rfl⟩ := mem_stripTriangle.1 (hs hv)
    exact hle j (by omega)
  have ht' : ∀ v ∈ t, (-f) v ≤ -c := fun v hv => by
    obtain ⟨j, hj, -, rfl⟩ := mem_stripTriangle.1 (ht hv)
    exact neg_le_neg (hge j (by omega))
  have hx : f x = c := le_antisymm
    (convexHull_min (t := {y | f y ≤ c}) hs' (convex_halfSpace_le f.isLinear c) hxs)
    (neg_le_neg_iff.1
      (convexHull_min (t := {y | (-f) y ≤ -c}) ht' (convex_halfSpace_le (-f).isLinear _) hxt))
  have hmem {v : Fin 3 → ℝ} {m : ℤ} (hv : v ∈ stripTriangle m) (hc : f v = c) :
      v ∈ stripTriangle (k + 1) := by
    obtain ⟨j, -, -, rfl⟩ := mem_stripTriangle.1 hv
    have := (hi j).1 hc
    exact mem_stripTriangle.2 ⟨j, by omega, by omega, rfl⟩
  have h := (AffineIndependent.convexHull_inter (R := ℝ)
    (affineIndependent_stripTriangle subset_rfl)
    (fun v hv => hmem (hs (Finset.mem_filter.1 hv).1) (Finset.mem_filter.1 hv).2)
    fun v hv => hmem (ht (Finset.mem_filter.1 hv).1)
      (neg_injective (Finset.mem_filter.1 hv).2)).ge
    ⟨mem_convexHull_filter_eq hs' hxs hx, mem_convexHull_filter_eq ht' hxt (congrArg Neg.neg hx)⟩
  exact convexHull_mono (Set.inter_subset_inter (Finset.coe_subset.2 (Finset.filter_subset _ _))
    (Finset.coe_subset.2 (Finset.filter_subset _ _))) h

/-- The strip between the lines `x = y` and `x = y + 1` of the plane `z = 1`, cut into triangles by
a zigzag line between the two. -/
def strip : SimplicialComplex ℝ (Fin 3 → ℝ) where
  faces := {s | s.Nonempty ∧ ∃ k, s ⊆ stripTriangle k}
  isRelLowerSet_faces := fun _ hs =>
    ⟨hs.1, fun _ hts ht => ⟨ht, hs.2.imp fun _ h => hts.trans h⟩⟩
  indep := fun ⟨_, _, hk⟩ => affineIndependent_stripTriangle hk
  inter_subset_convexHull := by
    rintro s t ⟨-, k, hs⟩ ⟨-, l, ht⟩ x ⟨hxs, hxt⟩
    rcases lt_trichotomy k l with h | rfl | h
    · exact mem_convexHull_inter_of_lt h hs ht hxs hxt
    · exact (AffineIndependent.convexHull_inter (R := ℝ)
        (affineIndependent_stripTriangle subset_rfl) hs ht).ge ⟨hxs, hxt⟩
    · exact Set.inter_comm _ _ ▸ mem_convexHull_inter_of_lt h ht hs hxt hxs

/-- The triangles are faces of the strip. -/
theorem stripTriangle_mem_faces (k : ℤ) : stripTriangle k ∈ strip.faces :=
  ⟨Finset.insert_nonempty _ _, k, subset_rfl⟩

/-- The strip has infinitely many faces. -/
theorem infinite_faces_strip : strip.faces.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℤ => ({corner k} : Finset _))
    (fun j k h => corner_injective (Finset.singleton_injective h)) fun k =>
      strip.down_closed (stripTriangle_mem_faces k)
        (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)) (Finset.singleton_nonempty _)

/-! ### The links of the vertices -/

/-- Two points of a segment with comparable ends are comparable. -/
theorem le_or_le_of_mem_segment {p q x y : Fin 3 → ℝ} (h : p ≤ q) (hx : x ∈ segment ℝ p q)
    (hy : y ∈ segment ℝ p q) : x ≤ y ∨ y ≤ x := by
  rw [segment_eq_image'] at hx hy
  obtain ⟨a, -, rfl⟩ := hx
  obtain ⟨b, -, rfl⟩ := hy
  exact (le_total a b).imp
    (fun hab => add_le_add_right (smul_le_smul_of_nonneg_right hab (sub_nonneg.2 h)) p)
    fun hab => add_le_add_right (smul_le_smul_of_nonneg_right hab (sub_nonneg.2 h)) p

/-- The link of the corner with number `j` is a path with three edges. -/
theorem space_link_strip (j : ℤ) : (strip.link {corner j}).space =
    segment ℝ (corner (j - 2)) (corner (j - 1)) ∪ segment ℝ (corner (j - 1)) (corner (j + 1)) ∪
      segment ℝ (corner (j + 1)) (corner (j + 2)) := by
  have hpair (a b : ℤ) : segment ℝ (corner a) (corner b) =
      convexHull ℝ (({corner a, corner b} : Finset (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)) := by
    rw [Finset.coe_pair, convexHull_pair]
  refine subset_antisymm (fun x hx => ?_) ?_
  · obtain ⟨t, ⟨-, hd, -, k, hk⟩, hxt⟩ := mem_space_iff.1 hx
    obtain ⟨i, hki, hik, hi⟩ := mem_stripTriangle.1 (hk (Finset.mem_union_left _
      (Finset.mem_singleton_self _)))
    obtain rfl := corner_injective hi
    have hsub {a b : ℤ} (h : ∀ l, k ≤ l → l ≤ k + 2 → l ≠ i → l = a ∨ l = b) :
        x ∈ segment ℝ (corner a) (corner b) := by
      refine hpair a b ▸ convexHull_mono (Finset.coe_subset.2 fun v hv => ?_) hxt
      obtain ⟨l, hkl, hlk, rfl⟩ := mem_stripTriangle.1 (hk (Finset.mem_union_right _ hv))
      have hl : l ≠ i := by
        rintro rfl
        exact Finset.disjoint_singleton_left.1 hd hv
      rcases h l hkl hlk hl with rfl | rfl <;> simp
    obtain rfl | rfl | rfl : k = i - 2 ∨ k = i - 1 ∨ k = i := by omega
    · exact Or.inl (Or.inl (hsub fun l _ _ _ => by omega))
    · exact Or.inl (Or.inr (hsub fun l _ _ _ => by omega))
    · exact Or.inr (hsub fun l _ _ _ => by omega)
  · have hface {a b : ℤ} (k : ℤ) (ha : k ≤ a ∧ a ≤ k + 2 ∧ a ≠ j) (hb : k ≤ b ∧ b ≤ k + 2 ∧ b ≠ j)
        (hj : k ≤ j ∧ j ≤ k + 2) :
        segment ℝ (corner a) (corner b) ⊆ (strip.link {corner j}).space := by
      have hmem (l : ℤ) (hl : k ≤ l ∧ l ≤ k + 2) : corner l ∈ stripTriangle k :=
        mem_stripTriangle.2 ⟨l, hl.1, hl.2, rfl⟩
      have hsub : {corner a, corner b} ⊆ stripTriangle k :=
        Finset.insert_subset (hmem a ⟨ha.1, ha.2.1⟩)
          (Finset.singleton_subset_iff.2 (hmem b ⟨hb.1, hb.2.1⟩))
      rw [hpair]
      refine convexHull_subset_space ⟨⟨Finset.insert_nonempty _ _, k, hsub⟩, ?_, ?_⟩
      · simp [corner_injective.eq_iff, ha.2.2.symm, hb.2.2.symm]
      · exact ⟨⟨_, Finset.mem_union_left _ (Finset.mem_singleton_self _)⟩, k,
          Finset.union_subset (Finset.singleton_subset_iff.2 (hmem j hj)) hsub⟩
    exact Set.union_subset (Set.union_subset (hface (j - 2) (by omega) (by omega) (by omega))
      (hface (j - 1) (by omega) (by omega) (by omega)))
      (hface j (by omega) (by omega) (by omega))

/-- The points of a segment between two corners. -/
theorem mem_segment_corner {a b : ℤ} (hab : a ≤ b) {x : Fin 3 → ℝ}
    (hx : x ∈ segment ℝ (corner a) (corner b)) :
    x ∈ Set.Icc (corner a) (corner b) ∧ (a : ℝ) ≤ x 0 + x 1 ∧ x 0 + x 1 ≤ b ∧ x 2 = 1 := by
  have h := segment_subset_Icc (corner_monotone hab) hx
  have ha := corner_add a
  have hb := corner_add b
  refine ⟨h, ?_, ?_, le_antisymm (h.2 2) (h.1 2)⟩
  · linarith [h.1 0, h.1 1]
  · linarith [h.2 0, h.2 1]

/-- Between two corners there is a point of the segment for each value between their numbers. -/
theorem exists_mem_segment_corner {a b : ℤ} (hab : a ≤ b) {t : ℝ} (ha : (a : ℝ) ≤ t)
    (hb : t ≤ b) : ∃ x ∈ segment ℝ (corner a) (corner b), x 0 + x 1 = t := by
  let p (i : Fin 3) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
  have h := image_segment ℝ (p 0 + p 1).toAffineMap (corner a) (corner b)
  rw [show (p 0 + p 1).toAffineMap (corner a) = a from corner_add a,
    show (p 0 + p 1).toAffineMap (corner b) = b from corner_add b,
    segment_eq_Icc (Int.cast_le.2 hab)] at h
  exact h.ge ⟨ha, hb⟩

/-- The linear map that unfolds the link of the corner with number `j` to the standard segment. -/
def straighten (j : ℤ) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 →₀ ℝ) where
  toFun x := Finsupp.single 0 (((j + 2) * x 2 - (x 0 + x 1)) / 4) +
    Finsupp.single 1 (((x 0 + x 1) - (j - 2) * x 2) / 4)
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring

/-- The coordinates of the unfolded points. -/
theorem straighten_apply (j : ℤ) (x : Fin 3 → ℝ) :
    straighten j x 0 = ((j + 2) * x 2 - (x 0 + x 1)) / 4 ∧
      straighten j x 1 = ((x 0 + x 1) - (j - 2) * x 2) / 4 := by
  simp [straighten]

/-- The link of the corner is unfolded to the whole standard segment. -/
theorem bijOn_straighten (j : ℤ) :
    Set.BijOn (straighten j) (strip.link {corner j}).space (stdSimplex 1).space := by
  have hmem : ∀ x ∈ (strip.link {corner j}).space,
      (j - 2 : ℝ) ≤ x 0 + x 1 ∧ x 0 + x 1 ≤ j + 2 ∧ x 2 = 1 := fun x hx => by
    rw [space_link_strip] at hx
    rcases hx with (hx | hx) | hx <;>
    · obtain ⟨-, h1, h2, h3⟩ := mem_segment_corner (by omega) hx
      push_cast at h1 h2
      exact ⟨by linarith, by linarith, h3⟩
  refine ⟨fun x hx => (mem_space_onFinsupp_top_two _).2 ?_, fun x hx y hy hxy => ?_, fun y hy => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hmem x hx
    rw [(straighten_apply j x).1, (straighten_apply j x).2, h3]
    exact ⟨by linarith, by linarith, by ring⟩
  · have h : x ≤ y ∨ y ≤ x := by
      rw [space_link_strip] at hx hy
      have hIcc {a b : ℤ} (hab : a ≤ b) {z : Fin 3 → ℝ}
          (hz : z ∈ segment ℝ (corner a) (corner b)) := (mem_segment_corner hab hz).1
      rcases hx with (hx | hx) | hx <;> rcases hy with (hy | hy) | hy
      · exact le_or_le_of_mem_segment (corner_monotone (by omega)) hx hy
      · exact Or.inl ((hIcc (by omega) hx).2.trans (hIcc (by omega) hy).1)
      · exact Or.inl ((hIcc (by omega) hx).2.trans ((corner_monotone (by omega)).trans
          (hIcc (by omega) hy).1))
      · exact Or.inr ((hIcc (by omega) hy).2.trans (hIcc (by omega) hx).1)
      · exact le_or_le_of_mem_segment (corner_monotone (by omega)) hx hy
      · exact Or.inl ((hIcc (by omega) hx).2.trans (hIcc (by omega) hy).1)
      · exact Or.inr ((hIcc (by omega) hy).2.trans ((corner_monotone (by omega)).trans
          (hIcc (by omega) hx).1))
      · exact Or.inr ((hIcc (by omega) hy).2.trans (hIcc (by omega) hx).1)
      · exact le_or_le_of_mem_segment (corner_monotone (by omega)) hx hy
    have h1 := congrArg (fun z : Fin 2 →₀ ℝ => z 1) hxy
    simp only [(straighten_apply j _).2, (hmem x hx).2.2, (hmem y hy).2.2] at h1
    have h2 : x 2 = y 2 := (hmem x hx).2.2.trans (hmem y hy).2.2.symm
    ext i
    fin_cases i
    · rcases h with h | h <;> · show x 0 = y 0; linarith [h 0, h 1]
    · rcases h with h | h <;> · show x 1 = y 1; linarith [h 0, h 1]
    · exact h2
  · obtain ⟨h1, h2, h3⟩ := (mem_space_onFinsupp_top_two _).1 hy
    obtain ⟨x, hx, hxt⟩ : ∃ x ∈ (strip.link {corner j}).space, x 0 + x 1 = j - 2 + 4 * y 1 := by
      rw [space_link_strip]
      rcases le_total (j - 2 + 4 * y 1) (j - 1) with h | h
      · obtain ⟨x, hx, h⟩ := exists_mem_segment_corner (a := j - 2) (b := j - 1) (by omega)
          (t := j - 2 + 4 * y 1) (by push_cast; linarith) (by push_cast; linarith)
        exact ⟨x, Or.inl (Or.inl hx), h⟩
      rcases le_total (j - 2 + 4 * y 1) (j + 1) with h' | h'
      · obtain ⟨x, hx, h⟩ := exists_mem_segment_corner (a := j - 1) (b := j + 1) (by omega)
          (t := j - 2 + 4 * y 1) (by push_cast; linarith) (by push_cast; linarith)
        exact ⟨x, Or.inl (Or.inr hx), h⟩
      · obtain ⟨x, hx, h⟩ := exists_mem_segment_corner (a := j + 1) (b := j + 2) (by omega)
          (t := j - 2 + 4 * y 1) (by push_cast; linarith) (by push_cast; linarith)
        exact ⟨x, Or.inr hx, h⟩
    refine ⟨x, hx, ?_⟩
    have hx2 := (hmem x hx).2.2
    ext i
    fin_cases i
    · refine (straighten_apply j x).1.trans ?_
      rw [hxt, hx2]
      simp
      linarith
    · refine (straighten_apply j x).2.trans ?_
      rw [hxt, hx2]
      simp

/-- The link of each vertex is a combinatorial arc. -/
theorem isCombinatorialBall_link_strip {v : Fin 3 → ℝ} (hv : v ∈ strip.vertices) :
    (strip.link {v}).IsCombinatorialBall 1 := by
  obtain ⟨-, k, hk⟩ := hv
  obtain ⟨j, -, -, rfl⟩ := mem_stripTriangle.1 (hk (Finset.mem_singleton_self v))
  have hfin : (strip.link {corner j}).faces.Finite := by
    refine (Finset.finite_toSet ((Finset.Icc (j - 2) (j + 2)).image corner).powerset).subset
      fun t ⟨_, _, _, k, hk⟩ => Finset.mem_coe.2 (Finset.mem_powerset.2 fun v hv => ?_)
    obtain ⟨i, hki, hik, hi⟩ := mem_stripTriangle.1 (hk (Finset.mem_union_left _
      (Finset.mem_singleton_self _)))
    obtain rfl := corner_injective hi
    obtain ⟨l, hkl, hlk, rfl⟩ := mem_stripTriangle.1 (hk (Finset.mem_union_right _ hv))
    exact Finset.mem_image_of_mem _ (Finset.mem_Icc.2 (by omega))
  exact ⟨PLEquiv.ofLinearBijOn hfin (finite_faces_onFinsupp _) (straighten j) (bijOn_straighten j)⟩

/-! ### The strip and its boundary -/

/-- The strip is connected. -/
theorem isConnected_space_strip : IsConnected strip.space := by
  have h : strip.space = ⋃ k, convexHull ℝ (stripTriangle k : Set (Fin 3 → ℝ)) := by
    refine subset_antisymm (fun x hx => ?_)
      (Set.iUnion_subset fun k => convexHull_subset_space (stripTriangle_mem_faces k))
    obtain ⟨s, ⟨-, k, hs⟩, hxs⟩ := mem_space_iff.1 hx
    exact Set.mem_iUnion.2 ⟨k, convexHull_mono (Finset.coe_subset.2 hs) hxs⟩
  have hmem {j k : ℤ} (h₁ : k ≤ j) (h₂ : j ≤ k + 2) :
      corner j ∈ convexHull ℝ (stripTriangle k : Set (Fin 3 → ℝ)) :=
    subset_convexHull ℝ _ (Finset.mem_coe.2 (mem_stripTriangle.2 ⟨j, h₁, h₂, rfl⟩))
  rw [h]
  exact IsConnected.iUnion_of_chain
    (fun k => (convex_convexHull ℝ _).isConnected ⟨_, hmem le_rfl (by omega)⟩)
    fun k => ⟨corner (k + 1), hmem (by omega) (by omega), by
      rw [Order.succ_eq_add_one]
      exact hmem le_rfl (by omega)⟩

/-- A triangle of the strip has three vertices. -/
theorem card_stripTriangle (k : ℤ) : (stripTriangle k).card = 3 := by
  refine Finset.card_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;>
    exact corner_injective.ne (by omega)

/-- The faces of the strip with three vertices are its triangles. -/
theorem mem_faces_strip_iff {w : Finset (Fin 3 → ℝ)} :
    w ∈ strip.faces ∧ w.card = 3 ↔ ∃ k, w = stripTriangle k := by
  constructor
  · rintro ⟨⟨-, k, hk⟩, hw⟩
    exact ⟨k, Finset.eq_of_subset_of_card_le hk (by rw [hw, card_stripTriangle])⟩
  · rintro ⟨k, rfl⟩
    exact ⟨stripTriangle_mem_faces k, card_stripTriangle k⟩

/-- Different triangles have different numbers. -/
theorem stripTriangle_injective : Function.Injective stripTriangle := fun k l h => by
  have key {k l : ℤ} (h : stripTriangle k = stripTriangle l) : l ≤ k := by
    obtain ⟨j, hj, -, hk⟩ := mem_stripTriangle.1 (h ▸ Finset.mem_insert_self _ _ :
      corner k ∈ stripTriangle l)
    exact corner_injective hk ▸ hj
  exact le_antisymm (key h.symm) (key h)

/-- The boundary of the strip consists of the edges between the corners whose numbers differ by
two. -/
theorem mem_boundary_strip_iff {t : Finset (Fin 3 → ℝ)} :
    t ∈ (strip.boundary 2).faces ↔ t.Nonempty ∧ ∃ k, t ⊆ {corner k, corner (k + 2)} := by
  have hsub {a b k : ℤ} : {corner a, corner b} ⊆ stripTriangle k ↔
      (k ≤ a ∧ a ≤ k + 2) ∧ k ≤ b ∧ b ≤ k + 2 := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_stripTriangle,
      corner_injective.eq_iff]
    constructor
    · rintro ⟨⟨_, _, _, rfl⟩, _, _, _, rfl⟩
      omega
    · rintro ⟨h, h'⟩
      exact ⟨⟨a, h.1, h.2, rfl⟩, b, h'.1, h'.2, rfl⟩
  constructor
  · rintro ⟨ht, u, ⟨-, k, huk⟩, htu, hu, w, -, huniq⟩
    refine ⟨strip.nonempty_of_mem_faces ht, ?_⟩
    have key {l : ℤ} (hl : u ⊆ stripTriangle l) : stripTriangle l = w :=
      huniq _ ⟨stripTriangle_mem_faces l, hl, card_stripTriangle l⟩
    obtain ⟨v, v', hvv, rfl⟩ := Finset.card_eq_two.1 hu
    obtain ⟨a, hka, hak, rfl⟩ := mem_stripTriangle.1 (huk (Finset.mem_insert_self _ _))
    obtain ⟨b, hkb, hbk, rfl⟩ := mem_stripTriangle.1
      (huk (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have hab : a ≠ b := fun h => hvv (congrArg corner h)
    have hone (l : ℤ) (ha : l + 1 ≤ a ∧ a ≤ l + 2) (hb : l + 1 ≤ b ∧ b ≤ l + 2) : False := by
      have := stripTriangle_injective ((key (hsub.2 (by omega : (l ≤ a ∧ a ≤ l + 2) ∧ _))).trans
        (key (hsub.2 (by omega : (l + 1 ≤ a ∧ a ≤ l + 1 + 2) ∧ _))).symm)
      omega
    refine ⟨k, htu.trans ?_⟩
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : a = k ∧ b = k + 2 ∨ b = k ∧ a = k + 2 := by
      by_contra h
      by_cases h0 : a = k ∨ b = k
      · exact hone (k - 1) (by omega) (by omega)
      · exact hone k (by omega) (by omega)
    · exact subset_rfl
    · rw [Finset.pair_comm]
  · rintro ⟨ht, k, htk⟩
    have hk : {corner k, corner (k + 2)} ⊆ stripTriangle k := hsub.2 (by omega)
    refine ⟨⟨ht, k, htk.trans hk⟩, _, ⟨Finset.insert_nonempty _ _, k, hk⟩, htk,
      Finset.card_pair (corner_injective.ne (by omega)), stripTriangle k,
      ⟨stripTriangle_mem_faces k, hk, card_stripTriangle k⟩, ?_⟩
    rintro w ⟨hw, hkw, hw3⟩
    obtain ⟨l, rfl⟩ := mem_faces_strip_iff.1 ⟨hw, hw3⟩
    have := hsub.1 hkw
    exact congrArg _ (by omega)

/-- The points of an edge between corners whose numbers differ by two. -/
theorem mem_segment_corner_add_two {k : ℤ} {x : Fin 3 → ℝ} :
    x ∈ segment ℝ (corner k) (corner (k + 2)) ↔ (k : ℝ) ≤ x 0 + x 1 ∧ x 0 + x 1 ≤ k + 2 ∧
      x 0 - x 1 = corner k 0 - corner k 1 ∧ x 2 = 1 := by
  have hdiff : ∀ y ∈ segment ℝ (corner k) (corner (k + 2)),
      y 0 - y 1 = corner k 0 - corner k 1 := by
    rw [segment_eq_image']
    rintro _ ⟨θ, -, rfl⟩
    have h0 : corner (k + 2) 0 = corner k 0 + 1 := by
      simp only [corner, Matrix.cons_val_zero]
      norm_cast
      omega
    have h1 : corner (k + 2) 1 = corner k 1 + 1 := by
      simp only [corner, Matrix.cons_val_one, Matrix.cons_val_zero]
      norm_cast
      omega
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, h0, h1]
    ring
  constructor
  · intro hx
    obtain ⟨-, h1, h2, h3⟩ := mem_segment_corner (by omega) hx
    exact ⟨h1, by exact_mod_cast h2, hdiff x hx, h3⟩
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨y, hy, hxy⟩ := exists_mem_segment_corner (a := k) (b := k + 2) (by omega) h1
      (by exact_mod_cast h2)
    have := hdiff y hy
    convert hy using 1
    ext i
    fin_cases i
    · show x 0 = y 0
      linarith
    · show x 1 = y 1
      linarith
    · exact h4.trans (mem_segment_corner (by omega) hy).2.2.2.symm

/-- The boundary of the strip consists of two lines. -/
theorem space_boundary_strip :
    (strip.boundary 2).space = {x | x 2 = 1 ∧ (x 0 = x 1 ∨ x 0 = x 1 + 1)} := by
  have hcorner (m : ℤ) : corner (2 * m) 0 - corner (2 * m) 1 = 0 ∧
      corner (2 * m + 1) 0 - corner (2 * m + 1) 1 = 1 := by
    simp only [corner, Matrix.cons_val_one, Matrix.cons_val_zero]
    norm_cast
    omega
  ext x
  constructor
  · intro hx
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.1 hx
    obtain ⟨-, k, hk⟩ := mem_boundary_strip_iff.1 ht
    have hxk := convexHull_mono (Finset.coe_subset.2 hk) hxt
    rw [Finset.coe_pair, convexHull_pair, mem_segment_corner_add_two] at hxk
    refine ⟨hxk.2.2.2, ?_⟩
    obtain ⟨m, rfl | rfl⟩ := k.even_or_odd'
    · exact Or.inl (sub_eq_zero.1 (hxk.2.2.1.trans (hcorner m).1))
    · exact Or.inr (by linarith [hxk.2.2.1.trans (hcorner m).2])
  · rintro ⟨hx2, hx⟩
    have key (k : ℤ) (hk : x ∈ segment ℝ (corner k) (corner (k + 2))) :
        x ∈ (strip.boundary 2).space := by
      rw [← convexHull_pair, ← Finset.coe_pair] at hk
      exact mem_space_iff.2 ⟨_, mem_boundary_strip_iff.2
        ⟨Finset.insert_nonempty _ _, k, subset_rfl⟩, hk⟩
    have h1 := Int.floor_le (x 1)
    have h2 := (Int.lt_floor_add_one (x 1)).le
    rcases hx with hx | hx
    · refine key (2 * ⌊x 1⌋) (mem_segment_corner_add_two.2 ⟨?_, ?_, ?_, hx2⟩)
      · push_cast; linarith
      · push_cast; linarith
      · rw [(hcorner _).1, hx, sub_self]
    · refine key (2 * ⌊x 1⌋ + 1) (mem_segment_corner_add_two.2 ⟨?_, ?_, ?_, hx2⟩)
      · push_cast; linarith
      · push_cast; linarith
      · rw [(hcorner _).2, hx, add_sub_cancel_left]

end Published3.Polyhedral

end
