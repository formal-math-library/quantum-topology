import Canon.Other.Proofs.Lemmas.Manifold.GridExterior.GridFace
import Canon.Other.Proofs.Lemmas.Manifold.RunTube.FaceList
import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# The cells of the grid about a tube of runs

The planes at `i - 1 / 8` and `i + 1 / 8` are numbered `2 * i` and `2 * i + 1`. In the coordinates
numbering the planes the tube is a union of open boxes with integer sides, and the points of a
cube off it are those of the closed cells of the cube which are off it.

## Main definitions

* `Canon.RunTube.planeHeight`, `Canon.RunTube.gridMap`: the position of the planes.
* `Canon.RunTube.coveredSet`: the tube in the coordinates of the planes.

## Main results

* `Canon.RunTube.tube_eq_image`, `Canon.RunTube.exists_cell_of_notMem_coveredSet`,
  `Canon.RunTube.notMem_coveredSet_of_cell`.
-/

noncomputable section

open Set

namespace Canon.RunTube

/-- The height of the plane numbered `m`. -/
def planeHeight (m : ℤ) : ℝ := (m : ℝ) / 2 - 1 / 8 - if m % 2 = 0 then 0 else 1 / 4

/-- An even plane lies just below its integer. -/
theorem planeHeight_two_mul (i : ℤ) : planeHeight (2 * i) = i - 1 / 8 := by
  simp [planeHeight]

/-- An odd plane lies just above its integer. -/
theorem planeHeight_two_mul_add_one (i : ℤ) : planeHeight (2 * i + 1) = i + 1 / 8 := by
  simp [planeHeight, Int.add_emod]
  ring

/-- The planes increase. -/
theorem planeHeight_strictMono : StrictMono planeHeight := by
  refine strictMono_int_of_lt_succ fun m => ?_
  obtain ⟨i, rfl | rfl⟩ := Int.even_or_odd' m
  · rw [planeHeight_two_mul, planeHeight_two_mul_add_one]; linarith
  · rw [planeHeight_two_mul_add_one, show 2 * i + 1 + 1 = 2 * (i + 1) by ring,
      planeHeight_two_mul, Int.cast_add, Int.cast_one]
    linarith

/-- The heights continued to the line reach every number. -/
theorem gridInterp_planeHeight_surjective :
    Function.Surjective (gridInterp planeHeight) := by
  intro y
  have h1 := Int.floor_le (y + 1 / 8)
  have h2 := Int.lt_floor_add_one (y + 1 / 8)
  set i := ⌊y + 1 / 8⌋
  by_cases h : y < i + 1 / 8
  · refine ⟨((2 * i : ℤ) : ℝ) + 4 * (y - (i - 1 / 8)), ?_⟩
    rw [gridInterp_add _ _ (by linarith) (by linarith), planeHeight_two_mul,
      planeHeight_two_mul_add_one]
    ring
  · refine ⟨((2 * i + 1 : ℤ) : ℝ) + 4 / 3 * (y - (i + 1 / 8)), ?_⟩
    rw [gridInterp_add _ _ (by linarith) (by linarith), planeHeight_two_mul_add_one,
      show 2 * i + 1 + 1 = 2 * (i + 1) by ring, planeHeight_two_mul, Int.cast_add, Int.cast_one]
    ring

/-- The line in the numbers of the planes, carried to the heights. -/
def heightHomeomorph : ℝ ≃ₜ ℝ :=
  ((gridInterp_strictMono planeHeight_strictMono).orderIsoOfSurjective _
    gridInterp_planeHeight_surjective).toHomeomorph

/-- A whole number goes to the height of its plane. -/
theorem heightHomeomorph_intCast (m : ℤ) : heightHomeomorph m = planeHeight m := by
  have := gridInterp_add planeHeight m le_rfl zero_le_one
  simpa [heightHomeomorph] using this

/-- The continuation increases. -/
theorem heightHomeomorph_strictMono : StrictMono heightHomeomorph :=
  gridInterp_strictMono planeHeight_strictMono

/-- Space in the numbers of the planes, carried to space. -/
def gridMap : (Fin 3 → ℝ) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
  (Homeomorph.piCongrRight fun _ => heightHomeomorph).trans
    (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.symm

/-- The coordinates of the image of a point. -/
theorem gridMap_apply (u : Fin 3 → ℝ) (i : Fin 3) : gridMap u i = heightHomeomorph (u i) := rfl

/-- The coordinates of an end of a run, by the axis. -/
def endCoord (p : ℤ × ℤ × ℤ) : Fin 3 → ℤ := ![p.1, p.2.1, p.2.2]

/-- The coordinates of an integer point. -/
theorem spacePoint_apply (p : ℤ × ℤ × ℤ) (i : Fin 3) : spacePoint p i = endCoord p i := by
  fin_cases i <;> simp [spacePoint, endCoord]

/-- The tube in the numbers of the planes: a union of open boxes. -/
def coveredSet (R : List Run) : Set (Fin 3 → ℝ) :=
  {u | ∃ r ∈ R, ∀ i, ((2 * min (endCoord r.1 i) (endCoord r.2 i) : ℤ) : ℝ) < u i ∧
    u i < ((2 * max (endCoord r.1 i) (endCoord r.2 i) + 1 : ℤ) : ℝ)}

/-- In an axis-parallel run at most one coordinate changes. -/
theorem IsAxisParallel.exists_axis {r : Run} (h : IsAxisParallel r) :
    ∃ j, ∀ i, i ≠ j → endCoord r.1 i = endCoord r.2 i := by
  rcases h with ⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩
  · exact ⟨2, fun i hi => by fin_cases i <;> simp_all [endCoord]⟩
  · exact ⟨1, fun i hi => by fin_cases i <;> simp_all [endCoord]⟩
  · exact ⟨0, fun i hi => by fin_cases i <;> simp_all [endCoord]⟩

/-- A point with its coordinates between those of the ends of an axis-parallel run is on it. -/
theorem mem_segment_of_between {r : Run} (h : IsAxisParallel r) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : ∀ i, q i ∈ uIcc (endCoord r.1 i : ℝ) (endCoord r.2 i)) :
    q ∈ segment ℝ (spacePoint r.1) (spacePoint r.2) := by
  obtain ⟨j, hj⟩ := h.exists_axis
  obtain ⟨α, β, hα, hβ, hab, he⟩ := (segment_eq_uIcc (endCoord r.1 j : ℝ) _).symm ▸ hq j
  refine ⟨α, β, hα, hβ, hab, ?_⟩
  ext i
  rcases eq_or_ne i j with rfl | hi
  · simpa [spacePoint_apply] using he
  · have := hq i
    rw [hj i hi, uIcc_self, mem_singleton_iff] at this
    simp [spacePoint_apply, hj i hi, this, ← add_mul, hab]

/-- A point on a run has its coordinates between those of the ends. -/
theorem mem_uIcc_of_mem_segment {r : Run} {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ segment ℝ (spacePoint r.1) (spacePoint r.2)) (i : Fin 3) :
    q i ∈ uIcc (endCoord r.1 i : ℝ) (endCoord r.2 i) := by
  obtain ⟨α, β, hα, hβ, hab, rfl⟩ := hq
  rw [← segment_eq_uIcc]
  exact ⟨α, β, hα, hβ, hab, by simp [spacePoint_apply]⟩

/-- The tube is the union of the open boxes of the runs, read in space. -/
theorem tube_eq_image {R : List Run} (hR : ∀ r ∈ R, IsAxisParallel r) :
    tube R = gridMap '' coveredSet R := by
  refine Subset.antisymm (fun x hx => ?_) ?_
  · obtain ⟨q, hq, hxq⟩ := hx
    obtain ⟨r, hr, hq⟩ := mem_iUnion₂.1 hq
    refine ⟨gridMap.symm x, ⟨r, hr, fun i => ?_⟩, gridMap.apply_symm_apply x⟩
    have hx' : heightHomeomorph (gridMap.symm x i) = x i :=
      (gridMap_apply _ i).symm.trans (congrArg (· i) (gridMap.apply_symm_apply x))
    rw [← heightHomeomorph_strictMono.lt_iff_lt (a := (_ : ℝ)) (b := gridMap.symm x i),
      ← heightHomeomorph_strictMono.lt_iff_lt (a := gridMap.symm x i),
      heightHomeomorph_intCast, heightHomeomorph_intCast, planeHeight_two_mul,
      planeHeight_two_mul_add_one, hx', Int.cast_min, Int.cast_max]
    obtain ⟨h1, h2⟩ := mem_Icc.1 (mem_uIcc_of_mem_segment hq i)
    obtain ⟨h3, h4⟩ := abs_lt.1 (hxq i)
    exact ⟨by linarith, by linarith⟩
  · rintro _ ⟨u, ⟨r, hr, hu⟩, rfl⟩
    refine ⟨WithLp.toLp 2 fun i => max (min (endCoord r.1 i : ℝ) (endCoord r.2 i))
      (min (gridMap u i) (max (endCoord r.1 i : ℝ) (endCoord r.2 i))),
      mem_iUnion₂.2 ⟨r, hr, mem_segment_of_between (hR r hr) fun i => ?_⟩, fun i => ?_⟩
    · exact ⟨le_max_left _ _, max_le min_le_max (min_le_right _ _)⟩
    · obtain ⟨h1, h2⟩ := hu i
      rw [← heightHomeomorph_strictMono.lt_iff_lt, heightHomeomorph_intCast, planeHeight_two_mul,
        Int.cast_min] at h1
      rw [← heightHomeomorph_strictMono.lt_iff_lt, heightHomeomorph_intCast,
        planeHeight_two_mul_add_one, Int.cast_max] at h2
      simp only [gridMap_apply, abs_lt] at *
      have hmm : min (endCoord r.1 i : ℝ) (endCoord r.2 i) ≤
        max (endCoord r.1 i : ℝ) (endCoord r.2 i) := min_le_max
      rcases le_total (heightHomeomorph (u i)) (max (endCoord r.1 i : ℝ) (endCoord r.2 i))
        with h | h
      · rw [min_eq_left h]
        rcases le_total (min (endCoord r.1 i : ℝ) (endCoord r.2 i)) (heightHomeomorph (u i))
          with h' | h'
        · rw [max_eq_right h']; constructor <;> linarith
        · rw [max_eq_left h']; constructor <;> linarith
      · rw [min_eq_right h, max_eq_right hmm]; constructor <;> linarith

/-- The coordinates of the runs are bounded by their bound. -/
theorem natAbs_endCoord_le {R : List Run} {r : Run} (hr : r ∈ R) (i : Fin 3) :
    (endCoord r.1 i).natAbs ≤ coordBound R ∧ (endCoord r.2 i).natAbs ≤ coordBound R := by
  induction R with
  | nil => simp at hr
  | cons s R ih =>
    simp only [coordBound, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.1 hr with rfl | hr
    · fin_cases i <;> simp [endCoord]
    · obtain ⟨h1, h2⟩ := ih hr
      exact ⟨h1.trans (le_max_left _ _), h2.trans (le_max_left _ _)⟩

/-- The cube holds the boxes of all runs. -/
theorem endCoord_bounds {R : List Run} {r : Run} (hr : r ∈ R) (i : Fin 3) :
    -(boxRadius R : ℤ) + 4 ≤ 2 * min (endCoord r.1 i) (endCoord r.2 i) ∧
      2 * max (endCoord r.1 i) (endCoord r.2 i) + 4 ≤ boxRadius R := by
  obtain ⟨h1, h2⟩ := natAbs_endCoord_le hr i
  simp only [boxRadius]
  omega

/-- A covered interval of planes, by inequalities. -/
theorem coversPlane_iff {a b i : ℤ} :
    coversPlane a b i = true ↔ 2 * min a b ≤ i ∧ i ≤ 2 * max a b := by
  simp [coversPlane]

/-- A cell in the tube is in the box of a run. -/
theorem cellInTube_iff {R : List Run} {c : Fin 3 → ℤ} :
    cellInTube R (c 0) (c 1) (c 2) = true ↔ ∃ r ∈ R, ∀ i,
      2 * min (endCoord r.1 i) (endCoord r.2 i) ≤ c i ∧
        c i ≤ 2 * max (endCoord r.1 i) (endCoord r.2 i) := by
  simp [cellInTube, coversPlane_iff, Fin.forall_fin_succ, endCoord, and_assoc]

/-- A point of the line between planes of the cube has a neighbouring cell which is covered by no
interval not covering the point. -/
theorem exists_plane_cell {N : ℤ} (hN : Even N) {x : ℝ} (hN0 : 0 < N)
    (hx : x ∈ Icc (-N : ℝ) N) :
    ∃ i : ℤ, -N ≤ i ∧ i < N ∧ x ∈ Icc (i : ℝ) (i + 1) ∧ ∀ a b : ℤ,
      -N < 2 * min a b → 2 * min a b ≤ i → i ≤ 2 * max a b →
        ((2 * min a b : ℤ) : ℝ) < x ∧ x < ((2 * max a b + 1 : ℤ) : ℝ) := by
  obtain ⟨hlo, hhi⟩ := hx
  by_cases hint : (⌊x⌋ : ℝ) = x
  · -- on a plane
    set n := ⌊x⌋
    have hn1 : -N ≤ n := by exact_mod_cast hint.symm ▸ hlo
    have hn2 : n ≤ N := by exact_mod_cast hint.symm ▸ hhi
    obtain ⟨k, rfl⟩ := hN
    by_cases hev : n % 2 = 0
    · by_cases hl : n = -(k + k)
      · refine ⟨n, by omega, by omega, by simp [hint], fun a b h1 h2 h3 => by omega⟩
      · refine ⟨n - 1, by omega, by omega, by simp [hint], fun a b h1 h2 h3 => ?_⟩
        rw [← hint, Int.cast_lt, Int.cast_lt]
        omega
    · refine ⟨n, by omega, by omega, by simp [hint], fun a b h1 h2 h3 => ?_⟩
      rw [← hint, Int.cast_lt, Int.cast_lt]
      omega
  · have h1 : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) hint
    refine ⟨⌊x⌋, ?_, ?_, ⟨h1.le, (Int.lt_floor_add_one x).le⟩, fun a b _ h2 h3 => ⟨?_, ?_⟩⟩
    · exact Int.le_floor.2 (by push_cast; linarith)
    · exact_mod_cast h1.trans_le hhi
    · exact lt_of_le_of_lt (by exact_mod_cast h2) h1
    · refine (Int.lt_floor_add_one x).trans_le ?_
      exact_mod_cast show ⌊x⌋ + 1 ≤ 2 * max a b + 1 by omega

/-- The levels increase. -/
theorem levels_getD_lt (R : List Run) {k : ℕ} (hk : k < 7) :
    (levels R).getD k 0 < (levels R).getD (k + 1) 0 := by
  have h : 4 ≤ boxRadius R := Nat.le_add_left 4 _
  interval_cases k <;> simp [levels] <;> omega

/-- A height of the cube has a neighbouring slab which is covered by no low interval not covering
the height. -/
theorem exists_level_cell (R : List Run) {x : ℝ}
    (hx : x ∈ Icc (-(boxRadius R : ℝ)) (boxRadius R)) :
    ∃ k < 7, x ∈ Icc ((levels R).getD k 0 : ℝ) ((levels R).getD (k + 1) 0 : ℤ) ∧
      ∀ a b : ℤ, -1 ≤ min a b → max a b ≤ 1 → 2 * min a b ≤ (levels R).getD k 0 →
        (levels R).getD k 0 ≤ 2 * max a b →
          ((2 * min a b : ℤ) : ℝ) < x ∧ x < ((2 * max a b + 1 : ℤ) : ℝ) := by
  have hN : 4 ≤ boxRadius R := Nat.le_add_left 4 _
  have hN' : (4 : ℝ) ≤ boxRadius R := by exact_mod_cast hN
  by_cases h0 : x ≤ -2 ∧ ¬(-2 ≤ x)
  · refine ⟨0, by norm_num, ?_, fun a b h1 _ h3 _ => ?_⟩
    · simpa [levels] using And.intro hx.1 h0.1
    · simp [levels] at h3; omega
  by_cases h6 : 3 ≤ x
  · refine ⟨6, by norm_num, ?_, fun a b _ h2 _ h4 => ?_⟩
    · simpa [levels] using And.intro h6 hx.2
    · simp [levels] at h4; omega
  obtain ⟨i, hi1, hi2, ⟨hxi, hxi'⟩, hc⟩ :=
    exists_plane_cell (N := (boxRadius R : ℤ)) ⟨(coordBound R : ℤ) + 2, by simp [boxRadius]; ring⟩
      (by omega) (by simpa using hx)
  push Not at h0 h6
  have hx2 : -2 ≤ x := by
    by_contra h
    exact h (h0 (le_of_not_ge h))
  have hi3 : i ≤ 2 := by
    have : (i : ℝ) < 3 := hxi.trans_lt h6
    exact_mod_cast Int.lt_add_one_iff.1 (show i < (2 : ℤ) + 1 by exact_mod_cast this)
  by_cases hi : i < -2
  · refine ⟨0, by norm_num, ?_, fun a b h1 _ h3 _ => ?_⟩
    · have : (i : ℝ) + 1 ≤ -2 := by exact_mod_cast show i + 1 ≤ -2 by omega
      simpa [levels] using And.intro hx.1 (hxi'.trans this)
    · simp [levels] at h3; omega
  · refine ⟨(i + 3).toNat, by omega, ?_, fun a b h1 h2 h3 h4 => ?_⟩
    · obtain rfl | rfl | rfl | rfl | rfl : i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 := by omega
      all_goals simp [levels] at hxi hxi' ⊢; constructor <;> linarith
    · refine hc a b (by omega) ?_ ?_ <;>
        obtain rfl | rfl | rfl | rfl | rfl : i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 := by omega
      all_goals simp [levels] at h3 h4 ⊢; omega

/-- A slab meeting a low interval is covered by it. -/
theorem level_covered_of_mem (R : List Run) {k : ℕ} (hk : k < 7) {x : ℝ} {a b : ℤ}
    (hx : x ∈ Icc ((levels R).getD k 0 : ℝ) ((levels R).getD (k + 1) 0 : ℤ))
    (h1 : -1 ≤ min a b) (h2 : max a b ≤ 1)
    (h3 : ((2 * min a b : ℤ) : ℝ) < x) (h4 : x < ((2 * max a b + 1 : ℤ) : ℝ)) :
    2 * min a b ≤ (levels R).getD k 0 ∧ (levels R).getD k 0 ≤ 2 * max a b := by
  have e1 : 2 * min a b < (levels R).getD (k + 1) 0 := by exact_mod_cast h3.trans_le hx.2
  have e2 : (levels R).getD k 0 < 2 * max a b + 1 := by exact_mod_cast hx.1.trans_lt h4
  have hN : 4 ≤ boxRadius R := Nat.le_add_left 4 _
  interval_cases k <;> simp [levels] at e1 e2 ⊢ <;> omega

/-- The closed cube in the numbers of the planes. -/
def gridCube (R : List Run) : Set (Fin 3 → ℝ) :=
  {u | ∀ i, |u i| ≤ boxRadius R}

/-- The closed cell with least corner `(i, j)` in the slab numbered `k`. -/
def gridCell (R : List Run) (i j : ℤ) (k : ℕ) : Set (Fin 3 → ℝ) :=
  {u | u 0 ∈ Icc (i : ℝ) (i + 1) ∧ u 1 ∈ Icc (j : ℝ) (j + 1) ∧
    u 2 ∈ Icc ((levels R).getD k 0 : ℝ) ((levels R).getD (k + 1) 0 : ℤ)}

/-- The boxes of the runs lie inside the cube. -/
theorem abs_lt_of_mem_coveredSet {R : List Run} {u : Fin 3 → ℝ} (hu : u ∈ coveredSet R)
    (i : Fin 3) : |u i| < boxRadius R := by
  obtain ⟨r, hr, h⟩ := hu
  obtain ⟨h1, h2⟩ := h i
  obtain ⟨h3, h4⟩ := endCoord_bounds hr i
  rw [abs_lt]
  constructor
  · refine lt_of_le_of_lt ?_ h1
    exact_mod_cast show -(boxRadius R : ℤ) ≤ 2 * min (endCoord r.1 i) (endCoord r.2 i) by omega
  · refine h2.trans_le ?_
    exact_mod_cast show 2 * max (endCoord r.1 i) (endCoord r.2 i) + 1 ≤ (boxRadius R : ℤ) by omega

variable {R : List Run}

/-- A point of the cube off the tube lies in a closed cell of the cube off the tube. -/
theorem exists_cell_of_notMem_coveredSet
    (hz : ∀ r ∈ R, |r.1.2.2| ≤ 1 ∧ |r.2.2.2| ≤ 1) {u : Fin 3 → ℝ} (hu : u ∈ gridCube R)
    (hnot : u ∉ coveredSet R) :
    ∃ (i j : ℤ) (k : ℕ), -(boxRadius R : ℤ) ≤ i ∧ i < boxRadius R ∧ -(boxRadius R : ℤ) ≤ j ∧
      j < boxRadius R ∧ k < 7 ∧ u ∈ gridCell R i j k ∧
      cellInTube R i j ((levels R).getD k 0) = false := by
  have hev : Even (boxRadius R : ℤ) := ⟨(coordBound R : ℤ) + 2, by simp [boxRadius]; ring⟩
  have hN : 0 < (boxRadius R : ℤ) := by simp [boxRadius]; omega
  have hI : ∀ l, u l ∈ Icc (-((boxRadius R : ℤ) : ℝ)) ((boxRadius R : ℤ) : ℝ) := fun l => by
    simpa using abs_le.1 (hu l)
  obtain ⟨i, hi1, hi2, hxi, hci⟩ := exists_plane_cell hev hN (hI 0)
  obtain ⟨j, hj1, hj2, hxj, hcj⟩ := exists_plane_cell hev hN (hI 1)
  obtain ⟨k, hk, hxk, hck⟩ := exists_level_cell R (abs_le.1 (hu 2))
  refine ⟨i, j, k, hi1, hi2, hj1, hj2, hk, ⟨hxi, hxj, hxk⟩, ?_⟩
  refine Bool.eq_false_iff.2 fun hc => hnot ?_
  obtain ⟨r, hr, h⟩ := cellInTube_iff (c := ![i, j, (levels R).getD k 0]).1 hc
  refine ⟨r, hr, Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_one.2 ?_⟩⟩⟩
  · exact hci _ _ (by have := (endCoord_bounds hr 0).1; omega) (h 0).1 (h 0).2
  · exact hcj (endCoord r.1 1) (endCoord r.2 1) (by have := (endCoord_bounds hr 1).1; omega)
      (h 1).1 (h 1).2
  · obtain ⟨h1, h2⟩ := hz r hr
    refine hck _ _ ?_ ?_ (h 2).1 (h 2).2 <;> simp [endCoord, abs_le] at h1 h2 ⊢ <;> omega

/-- A closed cell off the tube has no point of the tube. -/
theorem notMem_coveredSet_of_cell (hz : ∀ r ∈ R, |r.1.2.2| ≤ 1 ∧ |r.2.2.2| ≤ 1) {i j : ℤ} {k : ℕ}
    (hk : k < 7) {u : Fin 3 → ℝ} (hu : u ∈ gridCell R i j k)
    (hc : cellInTube R i j ((levels R).getD k 0) = false) : u ∉ coveredSet R := by
  rintro ⟨r, hr, h⟩
  refine Bool.eq_false_iff.1 hc (cellInTube_iff (c := ![i, j, (levels R).getD k 0]).2 ⟨r, hr,
    Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_one.2 ?_⟩⟩⟩)
  · obtain ⟨h1, h2⟩ := h 0
    have e1 : 2 * min (endCoord r.1 0) (endCoord r.2 0) < i + 1 := by
      exact_mod_cast h1.trans_le hu.1.2
    have e2 : i < 2 * max (endCoord r.1 0) (endCoord r.2 0) + 1 := by
      exact_mod_cast hu.1.1.trans_lt h2
    simp
    omega
  · obtain ⟨h1, h2⟩ := h 1
    have e1 : 2 * min (endCoord r.1 1) (endCoord r.2 1) < j + 1 := by
      exact_mod_cast h1.trans_le hu.2.1.2
    have e2 : j < 2 * max (endCoord r.1 1) (endCoord r.2 1) + 1 := by
      exact_mod_cast hu.2.1.1.trans_lt h2
    simp
    omega
  · obtain ⟨h1, h2⟩ := hz r hr
    obtain ⟨h3, h4⟩ := h 2
    refine level_covered_of_mem R hk hu.2.2 ?_ ?_ h3 h4 <;>
      simp [endCoord, abs_le] at h1 h2 ⊢ <;> omega

end Canon.RunTube
