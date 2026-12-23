import Canon.Other.Proofs.Lemmas.Manifold.GridExterior.GridFace
import Canon.Other.Proofs.Lemmas.Manifold.RunTube.PlaneTriangles

/-!
# The prisms on the triangles of the blocks

The triangles of the plane times the levels are cut into tetrahedra by the order of their
vertices. A point has one set of weights on these tetrahedra; those listed off the tube cover the
cube less the tube, and the listed bases of the cones cover the boundary of the cube.

## Main definitions

* `Canon.RunTube.vertexPoint`, `Canon.RunTube.weightPoint`.

## Main results

* `Canon.RunTube.weightPoint_inj`, `Canon.RunTube.exists_prism_weight`,
  `Canon.RunTube.exists_cone_weight`, `Canon.RunTube.length_tetrahedra_le`.
-/

noncomputable section

open Finset

namespace Canon.RunTube

open PLDisc (IsWeight)

/-- The point of a numbered vertex of the cube, in the numbers of the planes. -/
def vertexPoint (R : List Run) (v : ℕ) : Fin 3 → ℝ :=
  ![(planePoint R (v / 8)).1, (planePoint R (v / 8)).2, ((levels R).getD (v % 8) 0 : ℝ)]

/-- The point with given weights on listed vertices. -/
def weightPoint (R : List Run) (t : List ℕ) (w : ℕ → ℝ) : Fin 3 → ℝ :=
  ∑ v ∈ t.toFinset, w v • vertexPoint R v

variable {R : List Run}

/-- A weighted mean of numbers of an interval lies in it. -/
theorem mean_mem_Icc {s : Finset ℕ} {w g : ℕ → ℝ} {a b : ℝ} (hw : IsWeight s w)
    (hg : ∀ v ∈ s, g v ∈ Set.Icc a b) : ∑ v ∈ s, w v * g v ∈ Set.Icc a b := by
  have h : ∀ c : ℝ, ∑ v ∈ s, w v * c = c := fun c => by rw [← sum_mul, hw.sum_eq, one_mul]
  exact ⟨(h a).symm.trans_le (sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hg v hv).1
    (hw.nonneg v)), (sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hg v hv).2
      (hw.nonneg v)).trans_eq (h b)⟩

/-- The coordinates of a weighted point. -/
theorem weightPoint_apply (t : List ℕ) (w : ℕ → ℝ) (i : Fin 3) :
    weightPoint R t w i = ∑ v ∈ t.toFinset, w v * vertexPoint R v i := by
  simp [weightPoint, Finset.sum_apply]

/-- The parts of the number of a vertex over a vertex of the plane. -/
theorem levelVertex_div_mod {v k : ℕ} (hk : k < 8) :
    levelVertex v k / 8 = v ∧ levelVertex v k % 8 = k := by
  unfold levelVertex; omega

/-- The vertices of the tetrahedra of a prism are over its triangle at its two levels. -/
theorem mem_prism {t : ℕ × ℕ × ℕ} {k : ℕ} (hk : k < 7) {s : List ℕ} (hs : s ∈ prism t k) {v : ℕ}
    (hv : v ∈ s) : v / 8 ∈ triangleVertices t ∧ (v % 8 = k ∨ v % 8 = k + 1) := by
  simp only [prism, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hv <;>
    rcases hv with rfl | rfl | rfl | rfl <;>
    simp [triangleVertices, levelVertex_div_mod (show k < 8 by omega),
      levelVertex_div_mod (show k + 1 < 8 by omega)]

/-- The shape of the listed tetrahedra: a prism off the tube, a cap or a side. -/
theorem mem_tetrahedra {s : List ℕ} (hs : s ∈ tetrahedra R) :
    (∃ B ∈ blocks R, ∃ k < 7, cellInTube R B.1 B.2.2.1 ((levels R).getD k 0) = false ∧
      ∃ t ∈ blockTriangles R B, s ∈ prism t k) ∨ s ∈ capCone R ++ sideCone R := by
  rw [tetrahedra, List.append_assoc] at hs
  rcases List.mem_append.1 hs with h | h
  · simp only [prismTetrahedra, List.mem_flatMap, List.mem_filter, List.mem_range,
      Bool.not_eq_true'] at h
    obtain ⟨B, hB, k, ⟨hk, hc⟩, t, ht, hs⟩ := h
    exact .inl ⟨B, hB, k, hk, hc, t, ht, hs⟩
  · exact .inr h

/-- A side of the square is a side of a triangle. -/
theorem exists_triangle_of_squareRim {S : Bool × ℤ × ℤ × ℤ}
    (hS : S ∈ blockSides (-(boxRadius R : ℤ), (boxRadius R : ℤ), -(boxRadius R : ℤ),
      (boxRadius R : ℤ))) {x x' : ℤ} (s : IsStep R S.1 S.2.1 S.2.2.1 S.2.2.2 x x') :
    ∃ B ∈ blocks R, ((blocks R).idxOf B, cornerNumber R (linePoint S.1 S.2.1 x),
      cornerNumber R (linePoint S.1 S.2.1 x')) ∈ blockTriangles R B := by
  obtain ⟨B, hB, h⟩ := exists_block_of_squareRim hS s
  exact ⟨B, hB, List.mem_map.2 ⟨_, h, rfl⟩⟩

/-- The bases of the cones are faces of prisms: caps of the bottom and top, parts of the sides. -/
theorem mem_cones {s : List ℕ} (hs : s ∈ capCone R ++ sideCone R) :
    (∃ B ∈ blocks R, ∃ t ∈ blockTriangles R B, ∃ j : ℕ, (j = 0 ∨ j = 7) ∧
      s = [levelVertex t.1 j, levelVertex t.2.1 j, levelVertex t.2.2 j, poleVertex R]) ∨
    ∃ S ∈ blockSides (-(boxRadius R : ℤ), (boxRadius R : ℤ), -(boxRadius R : ℤ),
        (boxRadius R : ℤ)), ∃ x x', IsStep R S.1 S.2.1 S.2.2.1 S.2.2.2 x x' ∧ ∃ k < 7,
      s = [levelVertex (cornerNumber R (linePoint S.1 S.2.1 x)) k,
          levelVertex (cornerNumber R (linePoint S.1 S.2.1 x)) (k + 1),
          levelVertex (cornerNumber R (linePoint S.1 S.2.1 x')) (k + 1), poleVertex R] ∨
      s = [levelVertex (cornerNumber R (linePoint S.1 S.2.1 x)) k,
          levelVertex (cornerNumber R (linePoint S.1 S.2.1 x')) k,
          levelVertex (cornerNumber R (linePoint S.1 S.2.1 x')) (k + 1), poleVertex R] := by
  rcases List.mem_append.1 hs with h | h
  · simp only [capCone, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨B, hB, t, ht, h | h⟩ := h
    exacts [.inl ⟨B, hB, t, ht, 0, .inl rfl, h⟩, .inl ⟨B, hB, t, ht, 7, .inr rfl, h⟩]
  · simp only [sideCone, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at h
    obtain ⟨g, hg, k, hk, h⟩ := h
    obtain ⟨S, hS, hg⟩ := mem_rimSegments.1 hg
    obtain ⟨x, x', hx, rfl⟩ := mem_sideSegments.1 hg
    exact .inr ⟨S, hS, x, x', hx, k, hk, h⟩

/-- The tetrahedra are written by four increasing numbers up to that of the pole. -/
theorem tetrahedra_increasing {s : List ℕ} (hs : s ∈ tetrahedra R) :
    s.Pairwise (· < ·) ∧ (∀ v ∈ s, v < poleVertex R + 1) ∧ s.length = 4 := by
  rcases mem_tetrahedra hs with ⟨B, hB, k, hk, -, t, ht, h⟩ | h
  · obtain ⟨h1, h2, h3⟩ := blockTriangle_lt hB ht
    simp only [prism, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> simp [levelVertex, poleVertex] <;> omega
  · rcases mem_cones h with ⟨B, hB, t, ht, j, hj, rfl⟩ | ⟨S, -, x, x', hx, k, hk, rfl | rfl⟩
    · obtain ⟨h1, h2, h3⟩ := blockTriangle_lt hB ht
      simp [levelVertex, poleVertex]; omega
    all_goals
      obtain ⟨h1, h2, h3⟩ := cornerNumber_lt_of_segment hx
      simp [levelVertex, poleVertex]; omega

/-- The pole is on no prism. -/
theorem pole_notMem_prism {s : List ℕ} (hs : s ∈ prismTetrahedra R) : poleVertex R ∉ s := by
  intro hv
  simp only [prismTetrahedra, List.mem_flatMap, List.mem_filter, List.mem_range] at hs
  obtain ⟨B, hB, k, ⟨hk, -⟩, t, ht, h⟩ := hs
  obtain ⟨h1, h2, h3⟩ := blockTriangle_lt hB ht
  have := (mem_prism hk h hv).1
  simp [triangleVertices, poleVertex] at this
  omega

/-- The point of a vertex of the plane of a triangle is in the closed block. -/
theorem planePoint_mem_block {B : Block} (hB : B ∈ blocks R) {t : ℕ × ℕ × ℕ}
    (ht : t ∈ blockTriangles R B) {v : ℕ} (hv : v ∈ triangleVertices t) :
    (planePoint R v).1 ∈ Set.Icc (B.1 : ℝ) B.2.1 ∧
      (planePoint R v).2 ∈ Set.Icc (B.2.2.1 : ℝ) B.2.2.2 := by
  obtain ⟨S, hS, x, x', hx, rfl⟩ := mem_blockTriangles.1 ht
  have b1 := (block_bounds hB).2.1
  have b2 := (block_bounds hB).2.2.2.2.1
  have key : ∀ z, S.2.2.1 ≤ z → z ≤ S.2.2.2 → linePoint S.1 S.2.1 z ∈ corners R →
      (planePoint R (cornerNumber R (linePoint S.1 S.2.1 z))).1 ∈ Set.Icc (B.1 : ℝ) B.2.1 ∧
      (planePoint R (cornerNumber R (linePoint S.1 S.2.1 z))).2 ∈
        Set.Icc (B.2.2.1 : ℝ) B.2.2.2 := fun z h1 h2 hz => by
    rw [planePoint_corner hz]
    simp only [blockSides, List.mem_cons, List.not_mem_nil, or_false] at hS
    simp only [cornerPoint, Set.mem_Icc, Int.cast_le]
    rcases hS with rfl | rfl | rfl | rfl <;> simp [linePoint] at h1 h2 ⊢ <;> omega
  simp only [triangleVertices, mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · rw [planePoint_centre hB]
    have e1 : (B.1 : ℝ) ≤ B.2.1 := by exact_mod_cast b1.le
    have e2 : (B.2.2.1 : ℝ) ≤ B.2.2.2 := by exact_mod_cast b2.le
    simp only [centrePoint, Set.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · exact key x hx.lo_le (hx.lt.le.trans hx.le_hi) hx.left_mem
  · exact key x' (hx.lo_le.trans hx.lt.le) hx.le_hi hx.right_mem

/-- A point on the vertices of a prism is over its block, between its two levels. -/
theorem weightPoint_mem_block {B : Block} (hB : B ∈ blocks R) {t : ℕ × ℕ × ℕ}
    (ht : t ∈ blockTriangles R B) {k : ℕ} (hk : k < 7) {s : List ℕ}
    (hs : ∀ v ∈ s, v / 8 ∈ triangleVertices t ∧ (v % 8 = k ∨ v % 8 = k + 1)) {w : ℕ → ℝ}
    (hw : IsWeight s.toFinset w) :
    weightPoint R s w 0 ∈ Set.Icc (B.1 : ℝ) B.2.1 ∧
      weightPoint R s w 1 ∈ Set.Icc (B.2.2.1 : ℝ) B.2.2.2 ∧
      weightPoint R s w 2 ∈
        Set.Icc ((levels R).getD k 0 : ℝ) ((levels R).getD (k + 1) 0 : ℤ) := by
  have hL : (((levels R).getD k 0 : ℤ) : ℝ) ≤ ((levels R).getD (k + 1) 0 : ℤ) := by
    exact_mod_cast (levels_getD_lt R hk).le
  simp only [weightPoint_apply]
  refine ⟨mean_mem_Icc hw fun v hv => ?_, mean_mem_Icc hw fun v hv => ?_,
    mean_mem_Icc hw fun v hv => ?_⟩ <;> obtain ⟨h1, h2⟩ := hs v (List.mem_toFinset.1 hv)
  · exact (planePoint_mem_block hB ht h1).1
  · exact (planePoint_mem_block hB ht h1).2
  · rcases h2 with h | h <;> simp [vertexPoint, h] <;> simpa using hL

/-- The levels lie in the cube. -/
theorem levels_bounds (R : List Run) {k : ℕ} (hk : k < 8) :
    -(boxRadius R : ℤ) ≤ (levels R).getD k 0 ∧ (levels R).getD k 0 ≤ boxRadius R := by
  have h : 4 ≤ boxRadius R := Nat.le_add_left 4 _
  interval_cases k <;> simp [levels] <;> omega

/-- A point on the vertices of a prism is in the cube. -/
theorem weightPoint_mem_gridCube {B : Block} (hB : B ∈ blocks R) {t : ℕ × ℕ × ℕ}
    (ht : t ∈ blockTriangles R B) {k : ℕ} (hk : k < 7) {s : List ℕ}
    (hs : ∀ v ∈ s, v / 8 ∈ triangleVertices t ∧ (v % 8 = k ∨ v % 8 = k + 1)) {w : ℕ → ℝ}
    (hw : IsWeight s.toFinset w) : weightPoint R s w ∈ gridCube R := by
  obtain ⟨h0, h1, h2⟩ := weightPoint_mem_block hB ht hk hs hw
  obtain ⟨a1, -, a2, a3, -, a4⟩ := block_bounds hB
  obtain ⟨a5, -⟩ := levels_bounds R (show k < 8 by omega)
  obtain ⟨-, a6⟩ := levels_bounds R (show k + 1 < 8 by omega)
  have c := @Int.cast_le ℝ _ _ _ _
  refine Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_one.2 ?_⟩⟩
  · exact abs_le.2 ⟨le_trans (by exact_mod_cast a1) h0.1, h0.2.trans (by exact_mod_cast a2)⟩
  · exact abs_le.2 ⟨le_trans (by exact_mod_cast a3) h1.1, h1.2.trans (by exact_mod_cast a4)⟩
  · exact abs_le.2 ⟨le_trans (by exact_mod_cast a5) h2.1, h2.2.trans (by exact_mod_cast a6)⟩

/-- An interval of integers holds a unit interval about each of its real points. -/
theorem exists_unit_interval {a b : ℤ} (hab : a < b) {x : ℝ} (ha : (a : ℝ) ≤ x) (hb : x ≤ b) :
    ∃ i, a ≤ i ∧ i < b ∧ x ∈ Set.Icc (i : ℝ) (i + 1) := by
  refine ⟨min ⌊x⌋ (b - 1), le_min (Int.le_floor.2 ha) (by omega), (min_le_right _ _).trans_lt
    (by omega), le_trans (by exact_mod_cast min_le_left ⌊x⌋ (b - 1)) (Int.floor_le x), ?_⟩
  rcases le_total ⌊x⌋ (b - 1) with h | h
  · rw [min_eq_left h]; exact (Int.lt_floor_add_one x).le
  · rw [min_eq_right h, Int.cast_sub, Int.cast_one, sub_add_cancel]; exact hb

/-- The listed prisms are in the cube and off the tube. -/
theorem weightPoint_mem_prism (hz : ∀ r ∈ R, |r.1.2.2| ≤ 1 ∧ |r.2.2.2| ≤ 1) {s : List ℕ}
    (hs : s ∈ prismTetrahedra R) {w : ℕ → ℝ} (hw : IsWeight s.toFinset w) :
    weightPoint R s w ∈ gridCube R ∧ weightPoint R s w ∉ coveredSet R := by
  simp only [prismTetrahedra, List.mem_flatMap, List.mem_filter, List.mem_range,
    Bool.not_eq_true'] at hs
  obtain ⟨B, hB, k, ⟨hk, hc⟩, t, ht, h⟩ := hs
  have hv : ∀ v ∈ s, _ := fun v hv => mem_prism hk h hv
  refine ⟨weightPoint_mem_gridCube hB ht hk hv hw, ?_⟩
  obtain ⟨h0, h1, h2⟩ := weightPoint_mem_block hB ht hk hv hw
  obtain ⟨i, hi, hi', hxi⟩ := exists_unit_interval (block_bounds hB).2.1 h0.1 h0.2
  obtain ⟨j, hj, hj', hxj⟩ := exists_unit_interval (block_bounds hB).2.2.2.2.1 h1.1 h1.2
  exact notMem_coveredSet_of_cell hz hk ⟨hxi, hxj, h2⟩
    ((cellInTube_eq_of_block hB hi hi' hj hj' hk).trans hc)

/-- Every listed tetrahedron, the pole left out, is within a prism on a triangle of a block. -/
theorem exists_prism_face {s : List ℕ} (hs : s ∈ tetrahedra R) :
    ∃ B ∈ blocks R, ∃ t ∈ blockTriangles R B, ∃ k < 7, ∃ s' ∈ prism t k,
      ∀ v ∈ s, v ≠ poleVertex R → v ∈ s' := by
  rcases mem_tetrahedra hs with ⟨B, hB, k, hk, -, t, ht, h⟩ | h
  · exact ⟨B, hB, t, ht, k, hk, s, h, fun v hv _ => hv⟩
  rcases mem_cones h with ⟨B, hB, t, ht, j, rfl | rfl, rfl⟩ | ⟨S, hS, x, x', hx, k, hk, h⟩
  · refine ⟨B, hB, t, ht, 0, by norm_num, _, List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
    simp +contextual
  · refine ⟨B, hB, t, ht, 6, by norm_num, _, List.mem_cons_self, ?_⟩
    simp +contextual
  · obtain ⟨B, hB, ht⟩ := exists_triangle_of_squareRim hS hx
    rcases h with rfl | rfl
    · refine ⟨B, hB, _, ht, k, hk, _, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
      simp +contextual
    · refine ⟨B, hB, _, ht, k, hk, _, List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
      simp +contextual

/-- The level numbered by an integer, continued increasingly beyond the levels used. -/
def levelHeight (R : List Run) (j : ℤ) : ℝ :=
  if j < 0 then j - boxRadius R else if 7 < j then j + boxRadius R
  else ((levels R).getD j.toNat 0 : ℤ)

/-- The continued levels increase. -/
theorem levelHeight_strictMono (R : List Run) : StrictMono (levelHeight R) := by
  refine strictMono_int_of_lt_succ fun j => ?_
  have hN : (0 : ℝ) ≤ boxRadius R := Nat.cast_nonneg _
  have h : (4 : ℝ) ≤ boxRadius R := by exact_mod_cast Nat.le_add_left 4 (2 * coordBound R)
  by_cases h0 : j < 0
  · by_cases h1 : j + 1 < 0
    · simp [levelHeight, h0, h1]
    · obtain rfl : j = -1 := by omega
      simp [levelHeight, levels]
      linarith
  by_cases h7 : 7 < j
  · simp [levelHeight, h0, h7, show ¬j + 1 < 0 by omega, show 7 < j + 1 by omega]
  by_cases h8 : j = 7
  · subst h8
    simp [levelHeight, levels]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j by omega)
    have := levels_getD_lt R (k := n) (by omega)
    simp only [levelHeight, h0, h7, show ¬((n : ℤ) + 1 < 0) by omega,
      show ¬(7 < (n : ℤ) + 1) by omega, if_false, Int.toNat_natCast,
      show ((n : ℤ) + 1).toNat = n + 1 by omega]
    exact_mod_cast this

/-- The coordinates of a numbered vertex in a grid: a threshold for each vertex of the plane and
the level. -/
def thresholdCoord (v : ℕ) : Option ℕ → ℤ
  | some m => if m ≤ v / 8 then 1 else 0
  | none => (v % 8 : ℕ)

/-- A vertex is known by these coordinates. -/
theorem thresholdCoord_injective : Function.Injective thresholdCoord := fun u v h => by
  have h0 : u % 8 = v % 8 := by
    have := congrFun h none
    simp [thresholdCoord] at this
    omega
  have h1 := congrFun h (some (u / 8))
  have h2 := congrFun h (some (v / 8))
  simp [thresholdCoord] at h1 h2
  omega

/-- A tetrahedron of a prism is a grid face in these coordinates. -/
theorem isGridFace_prism {B : Block} (hB : B ∈ blocks R) {t : ℕ × ℕ × ℕ}
    (ht : t ∈ blockTriangles R B) {k : ℕ} (hk : k < 7) {s : List ℕ} (hs : s ∈ prism t k) :
    IsGridFace thresholdCoord s.toFinset := by
  obtain ⟨h1, h2, -⟩ := blockTriangle_lt hB ht
  have mono : ∀ u v : ℕ, u / 8 ≤ v / 8 → u % 8 ≤ v % 8 → thresholdCoord u ≤ thresholdCoord v := by
    rintro u v ha hb (_ | m)
    · simpa [thresholdCoord] using Int.ofNat_le.2 hb
    · simp only [thresholdCoord]
      split_ifs <;> omega
  intro u hu v hv
  have hu' := List.mem_toFinset.1 hu
  have hv' := List.mem_toFinset.1 hv
  refine ⟨?_, ?_⟩
  · have h : (u / 8 ≤ v / 8 ∧ u % 8 ≤ v % 8) ∨ (v / 8 ≤ u / 8 ∧ v % 8 ≤ u % 8) := by
      simp only [prism, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu' hv' <;>
        rcases hu' with rfl | rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl | rfl <;>
        simp only [levelVertex] <;> omega
    exact h.imp (fun h => mono u v h.1 h.2) fun h => mono v u h.1 h.2
  · rintro (_ | m)
    · have := (mem_prism hk hs hu').2
      have := (mem_prism hk hs hv').2
      simp [thresholdCoord]; omega
    · simp only [thresholdCoord, Pi.add_apply, Pi.one_apply]
      split_ifs <;> omega

/-- The weights of a tetrahedron of a prism, gathered over the vertices of its triangle. -/
theorem sum_gather {s : List ℕ} {t : ℕ × ℕ × ℕ} (hs : ∀ v ∈ s, v / 8 ∈ triangleVertices t)
    {E : Type*} [AddCommGroup E] [Module ℝ E] (w : ℕ → ℝ) (g : ℕ → E) :
    ∑ i ∈ triangleVertices t, (∑ v ∈ s.toFinset with v / 8 = i, w v) • g i =
      ∑ v ∈ s.toFinset, w v • g (v / 8) := by
  rw [← sum_fiberwise_of_maps_to (g := fun v => v / 8) fun v hv => hs v (List.mem_toFinset.1 hv)]
  exact sum_congr rfl fun i _ => by
    rw [sum_smul]
    exact sum_congr rfl fun v hv => by rw [(mem_filter.1 hv).2]

/-- The gathered weights are weights on the triangle. -/
theorem isWeight_gather {s : List ℕ} {t : ℕ × ℕ × ℕ} (hs : ∀ v ∈ s, v / 8 ∈ triangleVertices t)
    {w : ℕ → ℝ} (hw : IsWeight s.toFinset w) :
    IsWeight (triangleVertices t) fun i => ∑ v ∈ s.toFinset with v / 8 = i, w v where
  nonneg i := sum_nonneg fun v _ => hw.nonneg v
  eq_zero i hi := sum_eq_zero fun v hv => absurd
    ((mem_filter.1 hv).2 ▸ hs v (List.mem_toFinset.1 (mem_filter.1 hv).1)) hi
  sum_eq := by simpa [smul_eq_mul, hw.sum_eq] using sum_gather hs w (fun _ => (1 : ℝ))

/-- A point has one set of weights on the tetrahedra of all prisms. -/
theorem weightPoint_inj_prism {B B' : Block} (hB : B ∈ blocks R) (hB' : B' ∈ blocks R)
    {t t' : ℕ × ℕ × ℕ} (ht : t ∈ blockTriangles R B) (ht' : t' ∈ blockTriangles R B') {k k' : ℕ}
    (hk : k < 7) (hk' : k' < 7) {s s' : List ℕ} (hs : s ∈ prism t k) (hs' : s' ∈ prism t' k')
    {w w' : ℕ → ℝ} (hw : IsWeight s.toFinset w) (hw' : IsWeight s'.toFinset w')
    (he : weightPoint R s w = weightPoint R s' w') : w = w' := by
  have hd : ∀ v ∈ s, v / 8 ∈ triangleVertices t := fun v hv => (mem_prism hk hs hv).1
  have hd' : ∀ v ∈ s', v / 8 ∈ triangleVertices t' := fun v hv => (mem_prism hk' hs' hv).1
  have e : ∀ i, ∑ v ∈ s.toFinset, w v * vertexPoint R v i =
      ∑ v ∈ s'.toFinset, w' v * vertexPoint R v i := fun i => by
    simpa [weightPoint_apply] using congrFun he i
  have hplane : ∑ i ∈ triangleVertices t, (∑ v ∈ s.toFinset with v / 8 = i, w v) • planePoint R i =
      ∑ i ∈ triangleVertices t', (∑ v ∈ s'.toFinset with v / 8 = i, w' v) • planePoint R i := by
    rw [sum_gather hd, sum_gather hd']
    refine Prod.ext ?_ ?_
    · simpa [Prod.fst_sum, vertexPoint] using e 0
    · simpa [Prod.snd_sum, vertexPoint] using e 1
  have hu := planeWeight_eq hB hB' ht ht' (isWeight_gather hd hw) (isWeight_gather hd' hw') hplane
  refine IsGridFace.weight_eq thresholdCoord_injective
    (X := fun o => Option.elim o (levelHeight R) fun _ (z : ℤ) => (z : ℝ)) ?_
    (isGridFace_prism hB ht hk hs) (isGridFace_prism hB' ht' hk' hs') hw hw' ?_
  · rintro (_ | m)
    exacts [levelHeight_strictMono R, Int.cast_strictMono]
  rintro (_ | m)
  · have key : ∀ v, levelHeight R (thresholdCoord v none) = vertexPoint R v 2 := fun v => by
      have := Nat.mod_lt v (show 0 < 8 by norm_num)
      have h7 : ∀ n : ℕ, n < 8 → levelHeight R n = ((levels R).getD n 0 : ℤ) := fun n hn => by
        rw [levelHeight, if_neg (show ¬(n : ℤ) < 0 by omega), if_neg (show ¬7 < (n : ℤ) by omega),
          Int.toNat_natCast]
      exact (h7 _ this).trans (by simp [vertexPoint])
    simpa [key] using e 2
  · have h1 := sum_gather hd w (fun i => if m ≤ i then (1 : ℝ) else 0)
    have h2 := sum_gather hd' w' (fun i => if m ≤ i then (1 : ℝ) else 0)
    have h3 : ∑ i ∈ triangleVertices t,
        (∑ v ∈ s.toFinset with v / 8 = i, w v) * (if m ≤ i then (1 : ℝ) else 0) =
        ∑ i ∈ triangleVertices t',
        (∑ v ∈ s'.toFinset with v / 8 = i, w' v) * (if m ≤ i then (1 : ℝ) else 0) := by
      have hz := (isWeight_gather hd hw).eq_zero
      have hz' := (isWeight_gather hd' hw').eq_zero
      refine (sum_subset (subset_union_left (s₂ := triangleVertices t'))
        fun i _ hi => by simp [hz i hi]).trans (Eq.trans (sum_congr rfl fun i _ => ?_)
          (sum_subset (subset_union_right (s₁ := triangleVertices t))
            fun i _ hi => by simp [hz' i hi]).symm)
      rw [congrFun hu i]
    simp only [smul_eq_mul] at h1 h2
    rw [h1, h2] at h3
    simpa [thresholdCoord] using h3

/-- A weight on a listed tetrahedron without mass at the pole moves to its prism. -/
theorem weight_to_prism {s s' : List ℕ} (hss' : ∀ v ∈ s, v ≠ poleVertex R → v ∈ s') {w : ℕ → ℝ}
    (hw : IsWeight s.toFinset w) (h0 : w (poleVertex R) = 0) :
    IsWeight s'.toFinset w ∧ weightPoint R s' w = weightPoint R s w := by
  obtain ⟨h1, e1⟩ := hw.restrict (x := vertexPoint R)
    (filter_subset (· ≠ poleVertex R) s.toFinset) fun v hv hv' => by
      obtain rfl : v = poleVertex R := by simpa [hv] using hv'
      exact h0
  obtain ⟨h2, e2⟩ := h1.mono (x := vertexPoint R) (u := s'.toFinset) fun v hv => by
    obtain ⟨hv, hne⟩ := mem_filter.1 hv
    exact List.mem_toFinset.2 (hss' v (List.mem_toFinset.1 hv) hne)
  exact ⟨h2, e2.trans e1⟩

/-- A point has one set of weights without mass at the pole on the listed tetrahedra. -/
theorem weightPoint_inj {s s' : List ℕ} {w w' : ℕ → ℝ} (hs : s ∈ tetrahedra R)
    (hs' : s' ∈ tetrahedra R) (hw : IsWeight s.toFinset w) (hw' : IsWeight s'.toFinset w')
    (h0 : w (poleVertex R) = 0) (h0' : w' (poleVertex R) = 0)
    (he : weightPoint R s w = weightPoint R s' w') : w = w' := by
  obtain ⟨B, hB, t, ht, k, hk, u, hu, hsu⟩ := exists_prism_face hs
  obtain ⟨B', hB', t', ht', k', hk', u', hu', hsu'⟩ := exists_prism_face hs'
  obtain ⟨h1, e1⟩ := weight_to_prism hsu hw h0
  obtain ⟨h2, e2⟩ := weight_to_prism hsu' hw' h0'
  exact weightPoint_inj_prism hB hB' ht ht' hk hk' hu hu' h1 h2 (e1.trans (he.trans e2.symm))

/-- A cone is over a base on one side of the cube. -/
theorem mem_coneTetrahedron_base {s : List ℕ} (hs : s ∈ capCone R ++ sideCone R) :
    ∃ b, s = b ++ [poleVertex R] ∧ poleVertex R ∉ b ∧
      (∃ i, ∃ c : ℝ, (c = boxRadius R ∨ c = -(boxRadius R : ℝ)) ∧
        ∀ v ∈ b, vertexPoint R v i = c) ∧
      ∀ w, IsWeight b.toFinset w → weightPoint R b w ∈ gridCube R := by
  have hmem : s ∈ tetrahedra R := by
    rw [tetrahedra, List.append_assoc]; exact List.mem_append_right _ hs
  have hpw := (tetrahedra_increasing hmem).1
  obtain ⟨B, hB, t, ht, k, hk, u, hu, hsu⟩ := exists_prism_face hmem
  have hcube : ∀ b : List ℕ, s = b ++ [poleVertex R] → poleVertex R ∉ b ∧
      ∀ w, IsWeight b.toFinset w → weightPoint R b w ∈ gridCube R := by
    rintro b rfl
    have hnot : poleVertex R ∉ b := fun h =>
      lt_irrefl _ ((List.pairwise_append.1 hpw).2.2 _ h _ (List.mem_singleton_self _))
    exact ⟨hnot, fun w hw => weightPoint_mem_gridCube hB ht hk
      (fun v hv => mem_prism hk hu (hsu v (List.mem_append_left _ hv) fun e => hnot (e ▸ hv))) hw⟩
  rcases mem_cones hs with ⟨B', -, t', -, j, hj, rfl⟩ | ⟨S, hS, x, x', hx, k', hk', h⟩
  · refine ⟨[levelVertex t'.1 j, levelVertex t'.2.1 j, levelVertex t'.2.2 j], rfl,
      (hcube _ rfl).1, ⟨2, ((levels R).getD j 0 : ℝ), ?_, fun v hv => ?_⟩,
      (hcube _ rfl).2⟩
    · rcases hj with rfl | rfl <;> simp [levels]
    · have hj8 : j < 8 := by omega
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl <;> simp [vertexPoint, levelVertex_div_mod hj8]
  · have hpl : ∀ z, linePoint S.1 S.2.1 z ∈ corners R → ∀ j < 8, vertexPoint R
        (levelVertex (cornerNumber R (linePoint S.1 S.2.1 z)) j) (if S.1 then 0 else 1) =
          (S.2.1 : ℝ) := fun z hz j hj => by
      rw [vertexPoint, (levelVertex_div_mod hj).1, planePoint_corner hz]
      cases hb : S.1 <;> simp [cornerPoint, linePoint]
    have hc : (S.2.1 : ℝ) = boxRadius R ∨ (S.2.1 : ℝ) = -(boxRadius R : ℝ) := by
      simp only [blockSides, List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl | rfl | rfl <;> simp
    have e0 : k' < 8 ∧ k' + 1 < 8 := by omega
    rcases h with rfl | rfl
    · refine ⟨[_, _, _], rfl, (hcube _ rfl).1,
        ⟨(if S.1 then 0 else 1), _, hc, fun v hv => ?_⟩, (hcube _ rfl).2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      exacts [hpl x hx.left_mem _ e0.1, hpl x hx.left_mem _ e0.2, hpl x' hx.right_mem _ e0.2]
    · refine ⟨[_, _, _], rfl, (hcube _ rfl).1,
        ⟨(if S.1 then 0 else 1), _, hc, fun v hv => ?_⟩, (hcube _ rfl).2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      exacts [hpl x hx.left_mem _ e0.1, hpl x' hx.right_mem _ e0.1, hpl x' hx.right_mem _ e0.2]

/-- Four masses on increasing numbers are weights. -/
theorem fourWeight {a b c d : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d) {p q r u : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hu : 0 ≤ u) (h1 : p + q + r + u = 1) :
    IsWeight [a, b, c, d].toFinset
        (Pi.single a p + Pi.single b q + Pi.single c r + Pi.single d u) ∧
      weightPoint R [a, b, c, d] (Pi.single a p + Pi.single b q + Pi.single c r + Pi.single d u) =
        p • vertexPoint R a + q • vertexPoint R b + r • vertexPoint R c +
          u • vertexPoint R d := by
  have e1 := hab.ne
  have e2 := hbc.ne
  have e3 := hcd.ne
  have e4 := (hab.trans hbc).ne
  have e5 := (hbc.trans hcd).ne
  have e6 := (hab.trans (hbc.trans hcd)).ne
  refine ⟨⟨fun v => ?_, fun v hv => ?_, ?_⟩, ?_⟩
  · simp only [Pi.add_apply, Pi.single_apply]
    split_ifs <;> linarith
  · simp only [List.toFinset_cons, List.toFinset_nil, mem_insert, notMem_empty, or_false,
      not_or] at hv
    simp [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]
  · simp [sum_insert, e1, e2, e3, e4, e5, e6, e1.symm, e2.symm, e3.symm, e4.symm, e5.symm, e6.symm]
    linarith
  · simp [weightPoint, sum_insert, e1, e2, e3, e4, e5, e6, e1.symm, e2.symm, e3.symm, e4.symm,
      e5.symm, e6.symm, add_assoc]

/-- A point of the plane part and a height in a slab, as a vector. -/
theorem vertexPoint_levelVertex {v j : ℕ} (hj : j < 8) : vertexPoint R (levelVertex v j) =
    ![(planePoint R v).1, (planePoint R v).2, ((levels R).getD j 0 : ℝ)] := by
  simp [vertexPoint, levelVertex_div_mod hj]

/-- A point of the cube off the tube has weights on a listed prism. -/
theorem exists_prism_weight (hz : ∀ r ∈ R, |r.1.2.2| ≤ 1 ∧ |r.2.2.2| ≤ 1) {u : Fin 3 → ℝ}
    (hu : u ∈ gridCube R) (hnot : u ∉ coveredSet R) :
    ∃ s ∈ prismTetrahedra R, ∃ w, IsWeight s.toFinset w ∧ weightPoint R s w = u := by
  obtain ⟨i, j, k, hi, hi', hj, hj', hk, ⟨hxi, hxj, hxk⟩, hc⟩ :=
    exists_cell_of_notMem_coveredSet hz hu hnot
  obtain ⟨B, hB, b1, b2, b3, b4⟩ := exists_block_of_cell (R := R) (x := i) (y := j)
    ⟨hi, hi', hj, hj'⟩
  have k1 : (B.1 : ℝ) ≤ i ∧ (i : ℝ) + 1 ≤ B.2.1 ∧ (B.2.2.1 : ℝ) ≤ j ∧ (j : ℝ) + 1 ≤ B.2.2.2 :=
    ⟨by exact_mod_cast b1, by exact_mod_cast Int.add_one_le_iff.2 b2, by exact_mod_cast b3,
      by exact_mod_cast Int.add_one_le_iff.2 b4⟩
  obtain ⟨t, ht, a, ha, hau⟩ := exists_planeWeight hB (u := (u 0, u 1))
    (by linarith [hxi.1]) (by linarith [hxi.2]) (by linarith [hxj.1]) (by linarith [hxj.2])
  obtain ⟨l1, l2, l3⟩ := blockTriangle_lt hB ht
  obtain ⟨A, hA⟩ : ∃ A, A = a t.1 := ⟨_, rfl⟩
  obtain ⟨Bw, hBw⟩ : ∃ A, A = a t.2.1 := ⟨_, rfl⟩
  obtain ⟨Cw, hCw⟩ : ∃ A, A = a t.2.2 := ⟨_, rfl⟩
  have hsum : A + Bw + Cw = 1 := by
    rw [hA, hBw, hCw, ← ha.sum_eq, triangleVertices, sum_insert (by simp; omega),
      sum_insert (by simp; omega), sum_singleton, add_assoc]
  have hpt : A * (planePoint R t.1).1 + Bw * (planePoint R t.2.1).1 + Cw * (planePoint R t.2.2).1 =
      u 0 ∧ A * (planePoint R t.1).2 + Bw * (planePoint R t.2.1).2 +
        Cw * (planePoint R t.2.2).2 = u 1 := by
    rw [triangleVertices, sum_insert (by simp; omega), sum_insert (by simp; omega),
      sum_singleton, ← add_assoc, Prod.ext_iff] at hau
    simpa [hA, hBw, hCw] using hau
  have hL : (((levels R).getD k 0 : ℤ) : ℝ) < ((levels R).getD (k + 1) 0 : ℤ) := by
    exact_mod_cast levels_getD_lt R hk
  obtain ⟨lo, hlo⟩ : ∃ A : ℝ, A = ((levels R).getD k 0 : ℤ) := ⟨_, rfl⟩
  obtain ⟨hi₂, hhi₂⟩ : ∃ A : ℝ, A = ((levels R).getD (k + 1) 0 : ℤ) := ⟨_, rfl⟩
  rw [← hlo, ← hhi₂] at hL hxk
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (hi₂ - u 2) / (hi₂ - lo) := ⟨_, rfl⟩
  have hd : 0 < hi₂ - lo := sub_pos.2 hL
  have hσ0 : 0 ≤ σ := hσ ▸ div_nonneg (sub_nonneg.2 hxk.2) hd.le
  have hσ1 : σ ≤ 1 := hσ ▸ (div_le_one hd).2 (by linarith [hxk.1])
  have hz2 : σ * lo + (1 - σ) * hi₂ = u 2 := by rw [hσ]; field_simp; ring
  have hA0 : 0 ≤ A := hA ▸ ha.nonneg _
  have hB0 : 0 ≤ Bw := hBw ▸ ha.nonneg _
  have hC0 : 0 ≤ Cw := hCw ▸ ha.nonneg _
  have hin : ∀ s ∈ prism t k, s ∈ prismTetrahedra R := fun s hs => by
    simp only [prismTetrahedra, List.mem_flatMap, List.mem_filter, List.mem_range,
      Bool.not_eq_true']
    exact ⟨B, hB, k, ⟨hk, (cellInTube_eq_of_block hB b1 b2 b3 b4 hk).symm.trans hc⟩, t, ht, hs⟩
  have hk0 : k < 8 := by omega
  have hk1 : k + 1 < 8 := by omega
  have lt' : ∀ {a b : ℕ}, a < b → ∀ {i j : ℕ}, i < 8 → j < 8 →
      levelVertex a i < levelVertex b j := fun h _ _ hi hj => by unfold levelVertex; omega
  have up : ∀ a, levelVertex a k < levelVertex a (k + 1) := fun a => by unfold levelVertex; omega
  by_cases c1 : σ ≤ A
  · obtain ⟨hw, he⟩ := fourWeight (R := R) (up t.1) (lt' l1 hk1 hk1) (lt' l2 hk1 hk1) hσ0
      (sub_nonneg.2 c1) hB0 hC0 (by linarith)
    refine ⟨_, hin _ List.mem_cons_self, _, hw, he.trans ?_⟩
    simp only [vertexPoint_levelVertex hk0, vertexPoint_levelVertex hk1, ← hlo, ← hhi₂]
    ext l
    fin_cases l <;> simp
    exacts [by linear_combination hpt.1, by linear_combination hpt.2,
      by linear_combination hz2 + hi₂ * hsum]
  push Not at c1
  by_cases c2 : σ ≤ A + Bw
  · obtain ⟨hw, he⟩ := fourWeight (R := R) (lt' l1 hk0 hk0) (up t.2.1) (lt' l2 hk1 hk1) hA0
      (sub_nonneg.2 c1.le) (sub_nonneg.2 c2) hC0 (by linarith)
    refine ⟨_, hin _ (List.mem_cons_of_mem _ List.mem_cons_self), _, hw, he.trans ?_⟩
    simp only [vertexPoint_levelVertex hk0, vertexPoint_levelVertex hk1, ← hlo, ← hhi₂]
    ext l
    fin_cases l <;> simp
    exacts [by linear_combination hpt.1, by linear_combination hpt.2,
      by linear_combination hz2 + hi₂ * hsum]
  push Not at c2
  obtain ⟨hw, he⟩ := fourWeight (R := R) (lt' l1 hk0 hk0) (lt' l2 hk0 hk0) (up t.2.2) hA0 hB0
    (sub_nonneg.2 c2.le) (sub_nonneg.2 hσ1) (by linarith)
  refine ⟨_, hin _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), _, hw,
    he.trans ?_⟩
  simp only [vertexPoint_levelVertex hk0, vertexPoint_levelVertex hk1, ← hlo, ← hhi₂]
  ext l
  fin_cases l <;> simp
  exacts [by linear_combination hpt.1 + (planePoint R t.2.2).1 * hsum.symm,
    by linear_combination hpt.2 + (planePoint R t.2.2).2 * hsum.symm,
    by linear_combination hz2]

/-- A point of the boundary of the cube has weights on a listed base of a cone. -/
theorem exists_cone_weight {u : Fin 3 → ℝ} (hu : u ∈ gridCube R)
    (hb : ∃ i, |u i| = boxRadius R) :
    ∃ s ∈ capCone R ++ sideCone R, ∃ w, IsWeight s.toFinset w ∧ w (poleVertex R) = 0 ∧
      weightPoint R s w = u := by
  by_cases htop : |u 2| = boxRadius R
  · -- the bottom or the top
    obtain ⟨i, hi, hi', hxi⟩ := exists_unit_interval (a := -(boxRadius R : ℤ))
      (b := (boxRadius R : ℤ)) (by simp [boxRadius]; omega) (by simpa using (abs_le.1 (hu 0)).1)
      (by simpa using (abs_le.1 (hu 0)).2)
    obtain ⟨j, hj, hj', hxj⟩ := exists_unit_interval (a := -(boxRadius R : ℤ))
      (b := (boxRadius R : ℤ)) (by simp [boxRadius]; omega) (by simpa using (abs_le.1 (hu 1)).1)
      (by simpa using (abs_le.1 (hu 1)).2)
    obtain ⟨B, hB, b1, b2, b3, b4⟩ := exists_block_of_cell (R := R) (x := i) (y := j)
      ⟨hi, hi', hj, hj'⟩
    have k1 : (B.1 : ℝ) ≤ i ∧ (i : ℝ) + 1 ≤ B.2.1 ∧ (B.2.2.1 : ℝ) ≤ j ∧
        (j : ℝ) + 1 ≤ B.2.2.2 :=
      ⟨by exact_mod_cast b1, by exact_mod_cast Int.add_one_le_iff.2 b2, by exact_mod_cast b3,
        by exact_mod_cast Int.add_one_le_iff.2 b4⟩
    obtain ⟨t, ht, a, ha, hau⟩ := exists_planeWeight hB (u := (u 0, u 1))
      (by linarith [hxi.1]) (by linarith [hxi.2]) (by linarith [hxj.1]) (by linarith [hxj.2])
    obtain ⟨l1, l2, l3⟩ := blockTriangle_lt hB ht
    obtain ⟨n, hn, hn2⟩ : ∃ n : ℕ, (n = 0 ∨ n = 7) ∧
        (((levels R).getD n 0 : ℤ) : ℝ) = u 2 := by
      rcases abs_eq (Nat.cast_nonneg _) |>.1 htop with h | h
      exacts [⟨7, .inr rfl, by simp [levels, h]⟩, ⟨0, .inl rfl, by simp [levels, h]⟩]
    have hn8 : n < 8 := by omega
    obtain ⟨hw, he⟩ := fourWeight (R := R) (a := levelVertex t.1 n) (b := levelVertex t.2.1 n)
      (c := levelVertex t.2.2 n) (d := poleVertex R) (by unfold levelVertex; omega)
      (by unfold levelVertex; omega) (by unfold levelVertex poleVertex; omega) (ha.nonneg t.1)
      (ha.nonneg t.2.1) (ha.nonneg t.2.2) le_rfl (by
        rw [← ha.sum_eq, triangleVertices, sum_insert (by simp; omega),
          sum_insert (by simp; omega), sum_singleton]; ring)
    refine ⟨_, List.mem_append_left _ ?_, _, hw, ?_, he.trans ?_⟩
    · simp only [capCone, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      rcases hn with rfl | rfl
      exacts [⟨B, hB, t, ht, .inl rfl⟩, ⟨B, hB, t, ht, .inr rfl⟩]
    · have e : ∀ v, v < (blocks R).length + (corners R).length →
          poleVertex R ≠ levelVertex v n := fun v hv => by unfold levelVertex poleVertex; omega
      simp [e t.1 (by omega), e t.2.1 (by omega), e t.2.2 l3]
    · rw [triangleVertices, sum_insert (by simp; omega), sum_insert (by simp; omega),
        sum_singleton, ← add_assoc, Prod.ext_iff] at hau
      simp at hau
      simp only [vertexPoint_levelVertex hn8, zero_smul, add_zero, hn2]
      ext l
      fin_cases l <;> simp
      exacts [hau.1, hau.2, by
        rw [← add_mul, ← add_mul, show a t.1 + a t.2.1 + a t.2.2 = 1 by
          rw [← ha.sum_eq, triangleVertices, sum_insert (by simp; omega),
            sum_insert (by simp; omega), sum_singleton]; ring, one_mul]]
  · -- one of the four sides
    obtain ⟨k, hk, hxk, -⟩ := exists_level_cell R (abs_le.1 (hu 2))
    obtain ⟨S, hS, z, hz1, hz2, hzu⟩ : ∃ S ∈ blockSides (-(boxRadius R : ℤ), (boxRadius R : ℤ),
        -(boxRadius R : ℤ), (boxRadius R : ℤ)), ∃ z : ℝ, (S.2.2.1 : ℝ) ≤ z ∧ z ≤ S.2.2.2 ∧
          sidePoint S.1 S.2.1 z = (u 0, u 1) := by
      obtain ⟨h0, h0'⟩ := abs_le.1 (hu 0)
      obtain ⟨h1, h1'⟩ := abs_le.1 (hu 1)
      obtain ⟨i, hi⟩ := hb
      obtain rfl | rfl : i = 0 ∨ i = 1 := by
        fin_cases i
        exacts [.inl rfl, .inr rfl, absurd hi htop]
      · rcases abs_eq (Nat.cast_nonneg _) |>.1 hi with h | h
        · exact ⟨(true, (boxRadius R : ℤ), -(boxRadius R : ℤ), (boxRadius R : ℤ)),
            by simp [blockSides], u 1, by simpa using h1, by simpa using h1',
            by simp [sidePoint, h]⟩
        · exact ⟨(true, -(boxRadius R : ℤ), -(boxRadius R : ℤ), (boxRadius R : ℤ)),
            by simp [blockSides], u 1, by simpa using h1, by simpa using h1',
            by simp [sidePoint, h]⟩
      · rcases abs_eq (Nat.cast_nonneg _) |>.1 hi with h | h
        · exact ⟨(false, (boxRadius R : ℤ), -(boxRadius R : ℤ), (boxRadius R : ℤ)),
            by simp [blockSides], u 0, by simpa using h0, by simpa using h0',
            by simp [sidePoint, h]⟩
        · exact ⟨(false, -(boxRadius R : ℤ), -(boxRadius R : ℤ), (boxRadius R : ℤ)),
            by simp [blockSides], u 0, by simpa using h0, by simpa using h0',
            by simp [sidePoint, h]⟩
    have hend : ∀ e, (e = S.2.2.1 ∨ e = S.2.2.2) → linePoint S.1 S.2.1 e ∈ corners R := by
      intro e he
      simp only [blockSides, List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl | rfl | rfl <;> simp [linePoint] at he ⊢ <;>
        exact squareCorner_mem (by omega) (by omega)
    have hlt : S.2.2.1 < S.2.2.2 := by
      simp only [blockSides, List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl | rfl | rfl <;> simp [boxRadius] <;> omega
    obtain ⟨x, x', hx, hxz, hzx⟩ :=
      exists_segment_through hlt (hend _ (.inl rfl)) (hend _ (.inr rfl)) hz1 hz2
    obtain ⟨n1, n2, n3⟩ := cornerNumber_lt_of_segment hx
    obtain ⟨p, hp⟩ : ∃ p, p = cornerNumber R (linePoint S.1 S.2.1 x) := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = cornerNumber R (linePoint S.1 S.2.1 x') := ⟨_, rfl⟩
    rw [← hp] at n1 n2
    rw [← hq] at n2 n3
    have hlt' : (0 : ℝ) < x' - x := sub_pos.2 (by exact_mod_cast hx.lt)
    obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = ((x' : ℝ) - z) / (x' - x) := ⟨_, rfl⟩
    have hβ0 : 0 ≤ β := hβ ▸ div_nonneg (by linarith) hlt'.le
    have hβ1 : β ≤ 1 := hβ ▸ (div_le_one hlt').2 (by linarith)
    have hmean : β * x + (1 - β) * x' = z := by rw [hβ]; field_simp; ring
    have hpt : β • planePoint R p + (1 - β) • planePoint R q = (u 0, u 1) := by
      rw [hp, hq, planePoint_corner hx.left_mem, planePoint_corner hx.right_mem,
        cornerPoint_linePoint, cornerPoint_linePoint, sidePoint_mean _ _ _ _ (add_sub_cancel β 1),
        hmean, hzu]
    obtain ⟨hp0, hp1⟩ : β * (planePoint R p).1 + (1 - β) * (planePoint R q).1 = u 0 ∧
        β * (planePoint R p).2 + (1 - β) * (planePoint R q).2 = u 1 := by
      simpa [Prod.ext_iff] using hpt
    have hL : (((levels R).getD k 0 : ℤ) : ℝ) < ((levels R).getD (k + 1) 0 : ℤ) := by
      exact_mod_cast levels_getD_lt R hk
    obtain ⟨lo, hlo⟩ : ∃ A : ℝ, A = ((levels R).getD k 0 : ℤ) := ⟨_, rfl⟩
    obtain ⟨hi₂, hhi₂⟩ : ∃ A : ℝ, A = ((levels R).getD (k + 1) 0 : ℤ) := ⟨_, rfl⟩
    rw [← hlo, ← hhi₂] at hL hxk
    obtain ⟨σ, hσ⟩ : ∃ σ, σ = (hi₂ - u 2) / (hi₂ - lo) := ⟨_, rfl⟩
    have hd : 0 < hi₂ - lo := sub_pos.2 hL
    have hσ0 : 0 ≤ σ := hσ ▸ div_nonneg (sub_nonneg.2 hxk.2) hd.le
    have hσ1 : σ ≤ 1 := hσ ▸ (div_le_one hd).2 (by linarith [hxk.1])
    have hz3 : σ * lo + (1 - σ) * hi₂ = u 2 := by rw [hσ]; field_simp; ring
    have hk0 : k < 8 := by omega
    have hk1 : k + 1 < 8 := by omega
    have hW : ∀ v i, v < (blocks R).length + (corners R).length → i < 8 →
        levelVertex v i < poleVertex R := fun v i hv hi => by
      unfold levelVertex poleVertex; omega
    have hside : ∀ s ∈ [[levelVertex p k, levelVertex p (k + 1), levelVertex q (k + 1),
          poleVertex R], [levelVertex p k, levelVertex q k, levelVertex q (k + 1), poleVertex R]],
        s ∈ capCone R ++ sideCone R := fun s hs => by
      refine List.mem_append_right _ (List.mem_flatMap.2 ⟨_, mem_rimSegments.2 ⟨S, hS,
        mem_sideSegments.2 ⟨x, x', hx, rfl⟩⟩, List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, ?_⟩⟩)
      simpa [← hp, ← hq] using hs
    by_cases c1 : σ ≤ β
    · obtain ⟨hw, he⟩ := fourWeight (R := R) (a := levelVertex p k) (b := levelVertex p (k + 1))
        (c := levelVertex q (k + 1)) (d := poleVertex R) (by unfold levelVertex; omega)
        (by unfold levelVertex; omega) (hW q _ n3 hk1) hσ0 (sub_nonneg.2 c1) (sub_nonneg.2 hβ1)
        le_rfl (by ring)
      refine ⟨_, hside _ List.mem_cons_self, _, hw, ?_, he.trans ?_⟩
      · simp [(hW p k (by omega) hk0).ne', (hW p _ (by omega) hk1).ne', (hW q _ n3 hk1).ne']
      · simp only [vertexPoint_levelVertex hk0, vertexPoint_levelVertex hk1, ← hlo, ← hhi₂,
          zero_smul, add_zero]
        ext l
        fin_cases l <;> simp
        exacts [by linear_combination hp0, by linear_combination hp1, by linear_combination hz3]
    push Not at c1
    obtain ⟨hw, he⟩ := fourWeight (R := R) (a := levelVertex p k) (b := levelVertex q k)
      (c := levelVertex q (k + 1)) (d := poleVertex R) (by unfold levelVertex; omega)
      (by unfold levelVertex; omega) (hW q _ n3 hk1) hβ0 (sub_nonneg.2 c1.le) (sub_nonneg.2 hσ1)
      le_rfl (by ring)
    refine ⟨_, hside _ (List.mem_cons_of_mem _ List.mem_cons_self), _, hw, ?_, he.trans ?_⟩
    · simp [(hW p k (by omega) hk0).ne', (hW q k n3 hk0).ne', (hW q _ n3 hk1).ne']
    · simp only [vertexPoint_levelVertex hk0, vertexPoint_levelVertex hk1, ← hlo, ← hhi₂,
        zero_smul, add_zero]
      ext l
      fin_cases l <;> simp
      exacts [by linear_combination hp0, by linear_combination hp1, by linear_combination hz3]

/-- The tetrahedra are linear in the number of pairs of runs with meeting shadows. -/
theorem length_tetrahedra_le (R : List Run) :
    (tetrahedra R).length ≤ 6000 * ((meetingPairs R).length + 1) := by
  have hb := length_blocks_le R
  have hc := length_corners_le R
  have ht := length_blockTriangles_le R
  have hr := length_squareRim_le R
  have h1 : (prismTetrahedra R).length ≤
      21 * ((blocks R).map fun B => (blockTriangles R B).length).sum := by
    rw [prismTetrahedra, List.length_flatMap, ← List.sum_map_mul_left]
    refine List.sum_le_sum fun B _ => ?_
    simp only [List.length_flatMap, prism, List.length_cons, List.length_nil, List.map_const',
      List.sum_replicate, smul_eq_mul]
    have := (List.range 7).length_filter_le
      (p := fun k => !cellInTube R B.1 B.2.2.1 ((levels R).getD k 0))
    rw [List.length_range] at this
    nlinarith
  have h2 : (capCone R).length = 2 * ((blocks R).map fun B => (blockTriangles R B).length).sum := by
    rw [capCone, List.length_flatMap, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun B _ => ?_
    simp [List.length_flatMap, mul_comm]
  have h3 : (sideCone R).length = 14 * (rimSegments R (-(boxRadius R : ℤ), (boxRadius R : ℤ),
      -(boxRadius R : ℤ), (boxRadius R : ℤ))).length := by
    simp [sideCone, List.length_flatMap, mul_comm]
  simp only [tetrahedra, List.length_append]
  omega

end Canon.RunTube

end
