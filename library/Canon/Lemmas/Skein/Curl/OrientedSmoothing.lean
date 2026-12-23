/-
The oriented smoothing of the curl, with the directions of its strands.
-/
import Canon.Lemmas.Skein.Curl.OrientedLoop
import Canon.Lemmas.Skein.Curl.WalkIsotopy

/-!
# The oriented smoothing of the curl

The bump and the loop `Skein.Curl.squareLoop 1 0 0` sweep out what the bump and the rounded
square loop of the `0`-smoothing do, and their cores run, outside the cube of the crossing, along
the core of the curl in the direction of the curl.  The loop is joined to the standard circle of
the oriented cube `Skein.Curl.circleChart` by a family of germs of bands.

## Main statements

* `Skein.Curl.stripSet_bump_squareLoop`: the subset swept out.
* `Skein.Curl.curl_follows`, `Skein.Curl.bump_follows`, `Skein.Curl.squareLoop_follows`: the
  cores follow each other outside the cube of the crossing.
* `Skein.Curl.stripIsotopic_squareLoop`, `Skein.Curl.isOrientedBall_circleChart`,
  `Skein.Curl.disjoint_circleChart`: the loop becomes a split standard circle.
-/

open Set Filter
open scoped ContDiff Topology Manifold
open Skein.StripSurgery

noncomputable section

namespace Skein.Curl

/-! ### The parameter along a walk and its inverse -/

/-- Every real number is a parameter along a walk. -/
theorem surjective_param {m : ℤ} : Function.Surjective (param m) := by
  intro y
  by_cases h1 : y ≤ 0
  · exact ⟨(y - 2) / 2, by rw [param_of_le m (by linarith)]; ring⟩
  · by_cases h2 : 2 * (m : ℝ) + 4 ≤ y
    · exact ⟨(y - 2 - 2 * m) / 2, by rw [param_of_ge m (by linarith)]; ring⟩
    · obtain ⟨t, -, ht⟩ := exists_param_eq (m := m) (Λ := y) (by linarith [not_le.1 h1])
        (by linarith [not_le.1 h2])
      exact ⟨t, ht⟩

/-- The parameter along a walk as an order isomorphism. -/
def paramIso {m : ℤ} (hm : 0 ≤ m) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (param m) (strictMono_param hm) surjective_param

/-- The values of the parameter on the strip. -/
theorem paramIso_symm_mem {m : ℤ} (hm : 0 ≤ m) {y : ℝ} (h1 : -4 ≤ y) (h2 : y ≤ 2 * m + 8) :
    (paramIso hm).symm y ∈ Icc (-3 : ℝ) 3 := by
  have e1 : paramIso hm (-3) = -4 := by
    show param m (-3) = -4
    rw [param_of_le m (by norm_num)]
    norm_num
  have e2 : paramIso hm 3 = 2 * m + 8 := by
    show param m 3 = _
    rw [param_of_ge m (by norm_num)]
    ring
  constructor
  · rw [OrderIso.le_symm_apply, e1]
    exact h1
  · rw [OrderIso.symm_apply_le, e2]
    exact h2

/-- The parameter undoes its inverse. -/
theorem param_paramIso_symm {m : ℤ} (hm : 0 ≤ m) (y : ℝ) :
    param m ((paramIso hm).symm y) = y :=
  (paramIso hm).apply_symm_apply y

/-! ### The cores of the walks -/

/-- The core of the band along a walk, at the height `H`. -/
def walkPoint (c : ℤ → Cell) (H : ℝ → ℝ) (Λ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(chain c (Λ, 0)).1 / 2, (chain c (Λ, 0)).2 / 2, H Λ / 32]

/-- The core of a strip along a walk. -/
theorem strip_core (c : ℤ → Cell) (m : ℤ) (H : ℝ → ℝ) (t : ℝ) :
    strip c m H (t, 0) = walkPoint c H (param m t) := by
  simp [strip, walkPoint, StripSurgery.clamp]

/-- The core of the band along a walk, in a cell. -/
theorem chain_core {c : ℤ → Cell} (hw : IsWalk c) (j : ℤ) {Λ : ℝ} (hΛ : |Λ - j| < 3 / 4) :
    chain c (Λ, 0) = (c j).place (cellMap (1 / 16) (c j).turn (Λ - j, 0)) := by
  rw [chain_eq_cellBand hw j (q := (Λ, 0)) hΛ, cellBand_apply c j (by norm_num)]

/-- The core of the left-turn cell. -/
theorem cellMap_left_zero (τ : ℝ) : cellMap (1 / 16) Turn.left (τ, 0) =
    ((τ - corner (1 / 16) τ) / 2, (τ + corner (1 / 16) τ) / 2) := by
  simp [cellMap, leftCell]

/-- The core of the straight cell. -/
theorem cellMap_straight_zero (τ : ℝ) : cellMap (1 / 16) Turn.straight (τ, 0) = (τ, 0) := by
  simp [cellMap]

/-- Before the crossing the bump runs along the curl. -/
theorem chain_cellK_in {Λ : ℝ} (hΛ : Λ ≤ 13 / 16) : chain cellK (Λ, 0) = chain cellZ (Λ, 0) := by
  have hr := sub_round_mem Λ
  rcases le_or_gt (round Λ) 0 with h | h
  · rw [chain_core isWalk_cellK (round Λ) (by rw [abs_lt]; constructor <;> linarith),
      chain_core isWalk_cellZ (round Λ) (by rw [abs_lt]; constructor <;> linarith),
      cellK_of_le (by omega), cellZ_of_le h]
  · have h' : (1 : ℝ) ≤ round Λ := by exact_mod_cast h
    have hj : |Λ - ((1 : ℤ) : ℝ)| < 3 / 4 := by
      push_cast
      rw [abs_lt]
      constructor <;> linarith
    rw [chain_core isWalk_cellK 1 hj, chain_core isWalk_cellZ 1 hj]
    simp only [cellK_one, cellZ_one, cellMap_straight_zero, cellMap_left_zero]
    rw [corner_eq_abs (by norm_num) (by push_cast; rw [abs_of_neg (by linarith)]; linarith),
      abs_of_neg (by push_cast; linarith)]
    unfold Cell.place
    simp [quarter, dirX, dirY]
    ring

/-- The cells of the curl after the crossing are those of the bump four steps earlier. -/
theorem cellK_out {j : ℤ} (hj : 6 ≤ j) : (cellK j).gx = (cellZ (j - 4)).gx ∧
    (cellK j).gy = (cellZ (j - 4)).gy ∧ (cellK j).n % 4 = (cellZ (j - 4)).n % 4 ∧
      (cellK j).turn = (cellZ (j - 4)).turn := by
  rcases le_or_gt 10 j with h | h
  · rw [cellK_of_ge h, cellZ_of_ge (by omega)]
    exact ⟨show j - 8 = j - 4 - 4 by omega, rfl, rfl, rfl⟩
  · interval_cases j <;> simp [cellK, cellZ]

/-- After the crossing the bump runs along the curl. -/
theorem chain_cellK_out {Λ : ℝ} (hΛ : 83 / 16 ≤ Λ) :
    chain cellK (Λ, 0) = chain cellZ (Λ - 4, 0) := by
  have hr := sub_round_mem Λ
  rcases le_or_gt 6 (round Λ) with h | h
  · rw [chain_core isWalk_cellK (round Λ) (by rw [abs_lt]; constructor <;> linarith),
      chain_core isWalk_cellZ (round Λ - 4)
        (by push_cast; rw [abs_lt]; constructor <;> linarith)]
    obtain ⟨hx, hy, hn, ht⟩ := cellK_out h
    unfold Cell.place
    rw [hx, hy, quarter_congr hn, ht,
      show Λ - 4 - ((round Λ - 4 : ℤ) : ℝ) = Λ - round Λ by push_cast; ring]
  · have h' : (round Λ : ℝ) ≤ 5 := by exact_mod_cast (by omega : round Λ ≤ 5)
    rw [chain_core isWalk_cellK 5 (by push_cast; rw [abs_lt]; constructor <;> linarith),
      chain_core isWalk_cellZ 1 (by push_cast; rw [abs_lt]; constructor <;> linarith)]
    simp only [cellK_five, cellZ_one, cellMap_straight_zero, cellMap_left_zero]
    rw [corner_eq_abs (by norm_num) (by push_cast; rw [abs_of_pos (by linarith)]; linarith),
      abs_of_pos (by push_cast; linarith)]
    unfold Cell.place
    simp [quarter, dirX, dirY]
    ring

/-- Between its two passages the curl runs along the loop. -/
theorem chain_cellK_loop {Λ : ℝ} (h1 : 19 / 16 ≤ Λ) (h5 : Λ ≤ 77 / 16) :
    chain cellK (Λ, 0) = chain loopCell (Λ, 0) := by
  have hr := sub_round_mem Λ
  have l1 : 1 ≤ round Λ := by
    by_contra hcon
    have : (round Λ : ℝ) ≤ 0 := by exact_mod_cast (by omega : round Λ ≤ 0)
    linarith
  have l5 : round Λ ≤ 5 := by
    by_contra hcon
    have : (6 : ℝ) ≤ round Λ := by exact_mod_cast (by omega : 6 ≤ round Λ)
    linarith
  have hj : |Λ - round Λ| < 3 / 4 := by rw [abs_lt]; constructor <;> linarith
  rw [chain_core isWalk_cellK _ hj, chain_core isWalk_loopCell _ hj]
  generalize round Λ = j at *
  interval_cases j
  · have e : loopCell 1 = ⟨-1, 0, 1, Turn.right⟩ := by simp [loopCell]
    rw [cellK_one, e]
    simp only [cellMap_straight_zero, cellMap_right_zero]
    rw [corner_eq_abs (by norm_num) (by push_cast; rw [abs_of_pos (by linarith)]; linarith),
      abs_of_pos (by push_cast; linarith)]
    unfold Cell.place
    simp [quarter, dirX, dirY]
  · simp [cellK, loopCell]
  · simp [cellK, loopCell]
  · simp [cellK, loopCell]
  · have e : loopCell 5 = ⟨-1, 0, -3, Turn.right⟩ := by simp [loopCell]
    rw [cellK_five, e]
    simp only [cellMap_straight_zero, cellMap_right_zero]
    rw [corner_eq_abs (by norm_num) (by push_cast; rw [abs_of_neg (by linarith)]; linarith),
      abs_of_neg (by push_cast; linarith)]
    unfold Cell.place
    simp [quarter, dirX, dirY]
    ring

/-! ### The cores in the cube of the crossing -/

/-- A point over the middle of the square of the crossing lies in the cube of the crossing. -/
theorem mem_cube_of_near {x y z : ℝ} (h0 : |x + 1| ≤ 3 / 16) (h1 : |y| ≤ 3 / 16) (h2 : |z| ≤ 1) :
    (!₂[x / 2, y / 2, z / 32] : EuclideanSpace ℝ (Fin 3)) ∈ crossChart '' standardBall := by
  rw [mem_crossChart_ball]
  have a0 := abs_le.1 h0
  have a1 := abs_le.1 h1
  have a2 := abs_le.1 h2
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> simp <;> linarith

/-- The rounded corner near its middle. -/
theorem corner_mem_of_abs_le {τ : ℝ} (h : |τ| ≤ 3 / 16) :
    0 ≤ corner (1 / 16) τ ∧ corner (1 / 16) τ ≤ 3 / 16 := by
  refine ⟨(abs_nonneg τ).trans (abs_le_corner (by norm_num) τ), ?_⟩
  rcases le_or_gt (3 / 32) |τ| with h' | h'
  · rw [corner_eq_abs (by norm_num) (by linarith)]
    exact h
  · linarith [corner_le (l := 1 / 16) (by norm_num) τ]

/-- The curl near a passage through the crossing is in the cube. -/
theorem walkPoint_cellK_mem {Λ : ℝ} (h : |Λ - 1| ≤ 3 / 16 ∨ |Λ - 5| ≤ 3 / 16) :
    walkPoint cellK curlHeight Λ ∈ crossChart '' standardBall := by
  rcases h with h | h
  · have := abs_le.1 h
    refine mem_cube_of_near ?_ ?_ (abs_curlHeight_le Λ) <;>
      rw [chain_core isWalk_cellK 1 (by push_cast; rw [abs_lt]; constructor <;> linarith),
        cellK_one] <;>
      simp only [Cell.place, cellMap_straight_zero] <;> simp [quarter, dirX, dirY]
    all_goals linarith
  · have := abs_le.1 h
    refine mem_cube_of_near ?_ ?_ (abs_curlHeight_le Λ) <;>
      rw [chain_core isWalk_cellK 5 (by push_cast; rw [abs_lt]; constructor <;> linarith),
        cellK_five] <;>
      simp only [Cell.place, cellMap_straight_zero] <;> simp [quarter, dirX, dirY]
    all_goals linarith

/-- The bump near its turn at the crossing is in the cube. -/
theorem walkPoint_cellZ_mem {Λ : ℝ} (h : |Λ - 1| ≤ 3 / 16) :
    walkPoint cellZ (fun _ => 0) Λ ∈ crossChart '' standardBall := by
  have := abs_le.1 h
  obtain ⟨c0, c1⟩ := corner_mem_of_abs_le h
  refine mem_cube_of_near ?_ ?_ (by simp) <;>
    rw [chain_core isWalk_cellZ 1 (by push_cast; rw [abs_lt]; constructor <;> linarith),
      cellZ_one] <;>
    simp only [Cell.place, cellMap_left_zero] <;> simp [quarter, dirX, dirY] <;>
    rw [abs_le] <;> constructor <;> linarith

/-- The loop near its turn at the crossing is in the cube. -/
theorem walkPoint_loopCell_mem {Λ : ℝ} (h : |Λ - 1| ≤ 3 / 16 ∨ |Λ - 5| ≤ 3 / 16) :
    walkPoint loopCell (fun _ => 0) Λ ∈ crossChart '' standardBall := by
  obtain ⟨j, hj, hτ⟩ : ∃ j : ℤ, loopCell j = ⟨-1, 0, 2 - j, Turn.right⟩ ∧
      |Λ - j| ≤ 3 / 16 ∧ quarter (2 - j) = quarter 1 := by
    rcases h with h | h
    · exact ⟨1, by simp [loopCell], by push_cast; exact h, rfl⟩
    · exact ⟨5, by simp [loopCell], by push_cast; exact h, quarter_congr (by norm_num)⟩
  obtain ⟨hτ, hq⟩ := hτ
  have := abs_le.1 hτ
  obtain ⟨c0, c1⟩ := corner_mem_of_abs_le hτ
  refine mem_cube_of_near ?_ ?_ (by simp) <;>
    rw [chain_core isWalk_loopCell j (by rw [abs_lt]; constructor <;> linarith), hj] <;>
    simp only [Cell.place, cellMap_right_zero, hq, quarter_one] <;> simp <;>
    rw [abs_le] <;> constructor <;> linarith

/-- The core of the loop along the periodic walk. -/
theorem squareLoop_core (τ : ℝ) :
    squareLoop 1 0 0 (τ, 0) = walkPoint loopCell (fun _ => 0) (4 * τ + 5 / 2) := by
  simp [squareLoop_first, walkPoint]

/-! ### The cores follow each other -/

/-- An open set of parameters contains an interval about each of its points. -/
theorem exists_Ioo_of_isOpen {S : Set ℝ} (hS : IsOpen S) {t : ℝ} (ht : t ∈ S) :
    ∃ δ : ℝ, 0 < δ ∧ Ioo (t - δ) (t + δ) ⊆ S := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hS t ht
  exact ⟨δ, hδ, by rwa [Real.ball_eq_Ioo] at hsub⟩

/-- Outside the cube of the crossing the curl follows the bump or the loop. -/
theorem curl_follows {t : ℝ} (ht : |t| ≤ 2) (hout : curl (t, 0) ∉ crossChart '' standardBall) :
    ∃ (δ : ℝ) (g : ℝ → ℝ), 0 < δ ∧ StrictMonoOn g (Ioo (t - δ) (t + δ)) ∧
      ((∀ w ∈ Ioo (t - δ) (t + δ), g w ∈ Icc (-3 : ℝ) 3 ∧ bump (g w, 0) = curl (w, 0)) ∨
        ∀ w ∈ Ioo (t - δ) (t + δ), squareLoop 1 0 0 (g w, 0) = curl (w, 0)) := by
  have hout' : ¬(|param 3 t - 1| ≤ 3 / 16 ∨ |param 3 t - 5| ≤ 3 / 16) := fun h =>
    hout (by rw [curl, strip_core]; exact walkPoint_cellK_mem h)
  have hc := (contDiff_param 3).continuous
  have hb : ∀ w, |w| < 3 → -4 ≤ param 3 w ∧ param 3 w ≤ 14 := fun w hw => by
    have h1 := (strictMono_param (m := 3) (by norm_num)).monotone (abs_lt.1 hw).1.le
    have h2 := (strictMono_param (m := 3) (by norm_num)).monotone (abs_lt.1 hw).2.le
    rw [param_of_le 3 (t := -3) (by norm_num)] at h1
    rw [param_of_ge 3 (t := 3) (by norm_num)] at h2
    push_cast at h2
    exact ⟨by linarith, by linarith⟩
  rcases (by
      by_contra hcon
      simp only [not_or, not_lt, not_and_or] at hcon
      refine hout' ?_
      rw [abs_le, abs_le]
      rcases hcon.2.2 with h | h
      · exact Or.inl ⟨by linarith [hcon.1], by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith [hcon.2.1]⟩ :
    param 3 t < 13 / 16 ∨ 83 / 16 < param 3 t ∨ (19 / 16 < param 3 t ∧ param 3 t < 77 / 16))
    with h | h | ⟨h, h'⟩
  · obtain ⟨δ, hδ, hsub⟩ := exists_Ioo_of_isOpen (S := {w | param 3 w < 13 / 16 ∧ |w| < 3})
      ((isOpen_lt hc continuous_const).inter (isOpen_lt continuous_abs continuous_const))
      (t := t) ⟨h, by linarith⟩
    refine ⟨δ, fun w => (paramIso (m := 1) zero_le_one).symm (param 3 w), hδ, fun x _ y _ hxy =>
      (paramIso (m := 1) zero_le_one).symm.strictMono (strictMono_param (by norm_num) hxy),
      Or.inl fun w hw => ?_⟩
    obtain ⟨hw1, hw2⟩ := hsub hw
    refine ⟨paramIso_symm_mem _ (hb w hw2).1 (by push_cast; linarith), ?_⟩
    rw [bump, curl, strip_core, strip_core, param_paramIso_symm, walkPoint, walkPoint,
      chain_cellK_in hw1.le, curlHeight_eq_zero]
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_neg (by linarith)]; linarith
  · obtain ⟨δ, hδ, hsub⟩ := exists_Ioo_of_isOpen (S := {w | 83 / 16 < param 3 w ∧ |w| < 3})
      ((isOpen_lt continuous_const hc).inter (isOpen_lt continuous_abs continuous_const))
      (t := t) ⟨h, by linarith⟩
    refine ⟨δ, fun w => (paramIso (m := 1) zero_le_one).symm (param 3 w - 4), hδ,
      fun x _ y _ hxy => (paramIso (m := 1) zero_le_one).symm.strictMono
        (sub_lt_sub_right (strictMono_param (by norm_num) hxy) 4), Or.inl fun w hw => ?_⟩
    obtain ⟨hw1, hw2⟩ := hsub hw
    refine ⟨paramIso_symm_mem _ (by linarith) (by push_cast; linarith [(hb w hw2).2]), ?_⟩
    rw [bump, curl, strip_core, strip_core, param_paramIso_symm, walkPoint, walkPoint,
      chain_cellK_out hw1.le, curlHeight_eq_zero]
    · rw [abs_of_pos (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  · obtain ⟨δ, hδ, hsub⟩ := exists_Ioo_of_isOpen
      (S := {w | 19 / 16 < param 3 w ∧ param 3 w < 77 / 16})
      ((isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const))
      (t := t) ⟨h, h'⟩
    refine ⟨δ, fun w => (param 3 w - 5 / 2) / 4, hδ, fun x _ y _ hxy => by
      have := strictMono_param (m := 3) (by norm_num) hxy
      dsimp only
      linarith, Or.inr fun w hw => ?_⟩
    obtain ⟨hw1, hw2⟩ := hsub hw
    rw [squareLoop_core, curl, strip_core,
      show 4 * ((param 3 w - 5 / 2) / 4) + 5 / 2 = param 3 w by ring, walkPoint, walkPoint,
      chain_cellK_loop hw1.le hw2.le, curlHeight_eq_zero]
    · rw [abs_of_pos (by linarith)]; linarith
    · rw [abs_of_neg (by linarith)]; linarith

/-- Outside the cube of the crossing the bump follows the curl. -/
theorem bump_follows {t : ℝ} (ht : |t| ≤ 2) (hout : bump (t, 0) ∉ crossChart '' standardBall) :
    ∃ (δ : ℝ) (g : ℝ → ℝ), 0 < δ ∧ StrictMonoOn g (Ioo (t - δ) (t + δ)) ∧
      ∀ w ∈ Ioo (t - δ) (t + δ), g w ∈ Icc (-3 : ℝ) 3 ∧ curl (g w, 0) = bump (w, 0) := by
  have hout' : ¬|param 1 t - 1| ≤ 3 / 16 := fun h =>
    hout (by rw [bump, strip_core]; exact walkPoint_cellZ_mem h)
  have hc := (contDiff_param 1).continuous
  have hb : ∀ w, |w| < 3 → -4 ≤ param 1 w ∧ param 1 w ≤ 10 := fun w hw => by
    have h1 := (strictMono_param (m := 1) zero_le_one).monotone (abs_lt.1 hw).1.le
    have h2 := (strictMono_param (m := 1) zero_le_one).monotone (abs_lt.1 hw).2.le
    rw [param_of_le 1 (t := -3) (by norm_num)] at h1
    rw [param_of_ge 1 (t := 3) (by norm_num)] at h2
    push_cast at h2
    exact ⟨by linarith, by linarith⟩
  rcases (by
      by_contra hcon
      simp only [not_or, not_lt] at hcon
      exact hout' (abs_le.2 ⟨by linarith [hcon.1], by linarith [hcon.2]⟩) :
    param 1 t < 13 / 16 ∨ 19 / 16 < param 1 t) with h | h
  · obtain ⟨δ, hδ, hsub⟩ := exists_Ioo_of_isOpen (S := {w | param 1 w < 13 / 16 ∧ |w| < 3})
      ((isOpen_lt hc continuous_const).inter (isOpen_lt continuous_abs continuous_const))
      (t := t) ⟨h, by linarith⟩
    refine ⟨δ, fun w => (paramIso (m := 3) (by norm_num)).symm (param 1 w), hδ, fun x _ y _ hxy =>
      (paramIso (m := 3) (by norm_num)).symm.strictMono (strictMono_param zero_le_one hxy),
      fun w hw => ?_⟩
    obtain ⟨hw1, hw2⟩ := hsub hw
    refine ⟨paramIso_symm_mem _ (hb w hw2).1 (by push_cast; linarith), ?_⟩
    rw [bump, curl, strip_core, strip_core, param_paramIso_symm, walkPoint, walkPoint,
      chain_cellK_in hw1.le, curlHeight_eq_zero]
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_neg (by linarith)]; linarith
  · obtain ⟨δ, hδ, hsub⟩ := exists_Ioo_of_isOpen (S := {w | 19 / 16 < param 1 w ∧ |w| < 3})
      ((isOpen_lt continuous_const hc).inter (isOpen_lt continuous_abs continuous_const))
      (t := t) ⟨h, by linarith⟩
    refine ⟨δ, fun w => (paramIso (m := 3) (by norm_num)).symm (param 1 w + 4), hδ,
      fun x _ y _ hxy => (paramIso (m := 3) (by norm_num)).symm.strictMono
        (by linarith [strictMono_param (m := 1) zero_le_one hxy]), fun w hw => ?_⟩
    obtain ⟨hw1, hw2⟩ := hsub hw
    refine ⟨paramIso_symm_mem _ (by linarith) (by push_cast; linarith [(hb w hw2).2]), ?_⟩
    rw [bump, curl, strip_core, strip_core, param_paramIso_symm, walkPoint, walkPoint,
      chain_cellK_out (by linarith), add_sub_cancel_right, curlHeight_eq_zero]
    · rw [abs_of_pos (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith

/-- Outside the cube of the crossing the loop follows the curl. -/
theorem squareLoop_follows {τ : ℝ}
    (hout : squareLoop 1 0 0 (τ, 0) ∉ crossChart '' standardBall) :
    ∃ (δ : ℝ) (g : ℝ → ℝ), 0 < δ ∧ StrictMonoOn g (Ioo (τ - δ) (τ + δ)) ∧
      ∀ w ∈ Ioo (τ - δ) (τ + δ),
        g w ∈ Icc (-3 : ℝ) 3 ∧ curl (g w, 0) = squareLoop 1 0 0 (w, 0) := by
  set k := ⌊τ + 3 / 8⌋ with hk
  have k1 := Int.floor_le (τ + 3 / 8)
  have k2 := Int.lt_floor_add_one (τ + 3 / 8)
  rw [← hk] at k1 k2
  have hper : ∀ w, squareLoop 1 0 0 (w, 0) =
      walkPoint loopCell (fun _ => 0) (4 * (w - k) + 5 / 2) := fun w => by
    rw [← squareLoop_core]
    have hp : Function.Periodic (fun x : ℝ => squareLoop 1 0 0 (x, 0)) 1 := fun x =>
      squareLoop_add_one 1 0 0 x 0
    simpa using (hp.sub_int_mul_eq k (x := w)).symm
  have hout' : ¬(|4 * (τ - k) + 5 / 2 - 1| ≤ 3 / 16 ∨ |4 * (τ - k) + 5 / 2 - 5| ≤ 3 / 16) :=
    fun h => hout (by rw [hper]; exact walkPoint_loopCell_mem h)
  simp only [not_or, not_le] at hout'
  have h : 19 / 16 < 4 * (τ - k) + 5 / 2 ∧ 4 * (τ - k) + 5 / 2 < 77 / 16 := by
    constructor
    · rcases lt_abs.1 hout'.1 with h | h <;> linarith
    · rcases lt_abs.1 hout'.2 with h | h <;> linarith
  have hc : Continuous fun w : ℝ => 4 * (w - k) + 5 / 2 := by fun_prop
  obtain ⟨δ, hδ, hsub⟩ := exists_Ioo_of_isOpen
    (S := {w : ℝ | 19 / 16 < 4 * (w - k) + 5 / 2 ∧ 4 * (w - k) + 5 / 2 < 77 / 16})
    ((isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)) h
  refine ⟨δ, fun w => (paramIso (m := 3) (by norm_num)).symm (4 * (w - k) + 5 / 2), hδ,
    fun x _ y _ hxy => (paramIso (m := 3) (by norm_num)).symm.strictMono (by linarith),
    fun w hw => ?_⟩
  obtain ⟨hw1, hw2⟩ := hsub hw
  refine ⟨paramIso_symm_mem _ (by linarith) (by push_cast; linarith), ?_⟩
  rw [hper, curl, strip_core, param_paramIso_symm, walkPoint, walkPoint,
    chain_cellK_loop hw1.le hw2.le, curlHeight_eq_zero]
  · rw [abs_of_pos (by linarith)]; linarith
  · rw [abs_of_neg (by linarith)]; linarith

/-! ### The subset swept out -/

/-- The band along the periodic walk sweeps out the bands of the four cells around the square. -/
theorem image_squareLoop_first : squareLoop 1 0 0 '' {q : ℝ × ℝ | |q.2| ≤ 1} =
    flatLift (Cell.band ⟨-1, 0, 1, Turn.right⟩ ∪ Cell.band ⟨0, 0, 0, Turn.right⟩ ∪
      Cell.band ⟨0, -1, -1, Turn.right⟩ ∪ Cell.band ⟨-1, -1, -2, Turn.right⟩) := by
  have hlift : ∀ j : ℤ, cellLift loopCell (fun _ => 0) j = flatLift (loopCell j).band :=
    fun j => cellLift_eq_flatLift isWalk_loopCell fun _ _ => rfl
  ext p
  constructor
  · rintro ⟨⟨τ, s⟩, hs, rfl⟩
    set Λ := 4 * τ + 5 / 2
    have hr := sub_round_mem Λ
    have h : squareLoop 1 0 0 (τ, s) ∈ flatLift (loopCell (round Λ)).band := by
      rw [← hlift]
      refine ⟨(Λ, s), ⟨⟨by linarith, by linarith⟩, abs_le.1 hs⟩, ?_⟩
      rw [squareLoop_first]
      simp [Λ]
    obtain ⟨h2, hb⟩ := h
    refine ⟨h2, ?_⟩
    have hc : ∀ (i : ℤ), (round Λ - i) % 4 = 0 → (loopCell (round Λ)).band = (loopCell i).band :=
      fun i hi => by
        have e : (2 - round Λ) % 4 = (2 - i) % 4 := by omega
        exact Cell.band_congr (by simp [loopCell, e]) (by simp [loopCell, e])
          (by simpa [loopCell] using e) rfl
    rcases (by omega : (round Λ - 1) % 4 = 0 ∨ (round Λ - 2) % 4 = 0 ∨ (round Λ - 3) % 4 = 0 ∨
      (round Λ - 4) % 4 = 0) with h | h | h | h <;> rw [hc _ h] at hb <;>
      simp only [loopCell] at hb <;> norm_num at hb
    · exact Or.inl (Or.inl (Or.inl hb))
    · exact Or.inl (Or.inl (Or.inr hb))
    · exact Or.inl (Or.inr hb)
    · exact Or.inr hb
  · rintro ⟨h2, hb⟩
    obtain ⟨j, hj⟩ : ∃ j : ℤ, (2 * p 0, 2 * p 1) ∈ (loopCell j).band := by
      rcases hb with ((hb | hb) | hb) | hb
      · exact ⟨1, by simpa [loopCell] using hb⟩
      · exact ⟨2, by simpa [loopCell] using hb⟩
      · exact ⟨3, by simpa [loopCell] using hb⟩
      · exact ⟨4, by simpa [loopCell] using hb⟩
    have h : p ∈ cellLift loopCell (fun _ => 0) j := by
      rw [hlift]
      exact ⟨h2, hj⟩
    obtain ⟨⟨Λ, s⟩, ⟨-, hs⟩, rfl⟩ := h
    refine ⟨((Λ - 5 / 2) / 4, s), abs_le.2 hs, ?_⟩
    rw [squareLoop_first, show 4 * ((Λ - 5 / 2) / 4) + 5 / 2 = Λ by ring]
    simp

/-- The bump with the loop along the periodic walk sweeps out the bump with the rounded square
loop. -/
theorem stripSet_bump_squareLoop :
    stripSet bump (fun _ : Fin 1 => squareLoop 1 0 0) =
      stripSet bump (fun _ : Fin 1 => curlLoop 0) := by
  rw [stripSet_loop bump Fin.elim0, stripSet_loop bump Fin.elim0, image_squareLoop_first]
  congr 1
  rw [← image_smul_loopBand]
  exact (image_smul_loopBandParam_zero (1 / 2) (by norm_num) (by norm_num) (1 / 8) _).symm

/-! ### The loops beside the bump -/

variable {α β γ : ℝ}

/-- The loops lie in the standard ball. -/
theorem squareLoop_mem_standardBall (hw : IsLoopWeight α β γ) (τ : ℝ) {s : ℝ}
    (hs : IsLoopWidth α β γ s) : squareLoop α β γ (τ, s) ∈ standardBall := by
  obtain ⟨h1, h2⟩ := squareLoop_diamond hw τ hs
  have a0 := abs_nonneg (squareLoop α β γ (τ, s) 0 + 1 / 4)
  have a1 := abs_nonneg (squareLoop α β γ (τ, s) 1 + 1 / 4)
  intro k
  fin_cases k
  · show |squareLoop α β γ (τ, s) 0| ≤ 3
    have := abs_lt.1 (lt_of_le_of_lt (le_add_of_nonneg_right a1) h1)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · show |squareLoop α β γ (τ, s) 1| ≤ 3
    have := abs_lt.1 (lt_of_le_of_lt (le_add_of_nonneg_left a0) h1)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · show |squareLoop α β γ (τ, s) 2| ≤ 3
    rw [h2]
    norm_num

/-- The bump and a loop are bands of the standard ball, at the parameters at which the loop is
one. -/
theorem isStripOn_bump_squareLoop (hw : IsLoopWeight α β γ) {w : ℝ} (hw1 : w ≤ 1)
    (hwidth : ∀ s, |s| ≤ w → IsLoopWidth α β γ s) :
    IsStripOn w bump (fun _ : Fin 1 => squareLoop α β γ) := by
  refine ((isStripOn_bump Fin.elim0).mono hw1).loop ?_ (squareLoop_add_one α β γ)
    (fun τ s hs => squareLoop_mem_standardBall hw τ (hwidth s hs))
    (fun τ s τ' s' hs hs' h => squareLoop_eq_imp hw (hwidth s hs) (hwidth s' hs') h)
    (fun τ s hs => injective_fderiv_squareLoop hw τ (hwidth s hs))
    (fun τ s t ht s' hs hs' h => ?_)
  · have hp : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((0 : ℝ), q) := contDiff_const.prodMk contDiff_id
    have hq := (contDiff_squareLoop (α := fun _ => α) (β := fun _ => β) (γ := fun _ => γ)
      contDiff_const contDiff_const contDiff_const).comp hp
    exact hq
  · have h1 := (squareLoop_diamond hw τ (hwidth s hs)).1
    have h2 := le_of_mem_stripSet_bump Fin.elim0 (p := squareLoop α β γ (τ, s))
      (Or.inl (h ▸ mem_image_of_mem _ ⟨ht, abs_le.1 (hs'.trans hw1)⟩))
    linarith

/-- The bump and the band along the periodic walk. -/
theorem isStripOn_bump_squareLoop_first :
    IsStripOn 1 bump (fun _ : Fin 1 => squareLoop 1 0 0) :=
  isStripOn_bump_squareLoop ⟨zero_le_one, le_rfl, le_rfl, by norm_num, Or.inr rfl⟩ le_rfl
    fun _ hs => ⟨hs, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩

/-- The bump and the standard circle. -/
theorem isStripOn_bump_squareLoop_last :
    IsStripOn 1 bump (fun _ : Fin 1 => squareLoop 0 0 1) :=
  isStripOn_bump_squareLoop ⟨le_rfl, le_rfl, zero_le_one, by norm_num, Or.inl rfl⟩ le_rfl
    fun _ hs => ⟨hs, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩

/-- Beside the bump the band along the periodic walk is joined to the standard circle. -/
theorem stripIsotopic_squareLoop :
    StripIsotopic bump (fun _ : Fin 1 => squareLoop 1 0 0) bump
      (fun _ : Fin 1 => squareLoop 0 0 1) := by
  have hZ : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => bump p.2 :=
    (isStripOn_bump Fin.elim0).contDiff.comp contDiff_snd
  have hend := fun _ : ℝ => (isStripOn_bump Fin.elim0).flat
  have hgerm : ∀ {a b c : ℝ}, IsLoopWeight a b c →
      IsStripOn 0 bump (fun _ : Fin 1 => squareLoop a b c) := fun h =>
    isStripOn_bump_squareLoop h zero_le_one fun s hs =>
      ⟨hs.trans zero_le_one, Or.inl (abs_nonpos_iff.1 hs)⟩
  have h1 : StripIsotopic bump (fun _ : Fin 1 => squareLoop 1 0 0) bump
      (fun _ : Fin 1 => squareLoop 0 1 0) :=
    ⟨fun _ => bump, fun u _ => squareLoop (1 - u) u 0, hZ, hend,
      fun _ => contDiff_squareLoop (α := fun u => 1 - u) (β := fun u => u) (γ := fun _ => 0)
        (contDiff_const.sub contDiff_id) contDiff_id contDiff_const,
      fun u hu => hgerm ⟨by linarith [hu.2], hu.1, le_rfl, by ring, Or.inr rfl⟩,
      rfl, by simp, rfl, by simp⟩
  have h2 : StripIsotopic bump (fun _ : Fin 1 => squareLoop 0 1 0) bump
      (fun _ : Fin 1 => squareLoop 0 0 1) :=
    ⟨fun _ => bump, fun u _ => squareLoop 0 (1 - u) u, hZ, hend,
      fun _ => contDiff_squareLoop (α := fun _ => 0) (β := fun u => 1 - u) (γ := fun u => u)
        contDiff_const (contDiff_const.sub contDiff_id) contDiff_id,
      fun u hu => hgerm ⟨le_rfl, by linarith [hu.2], hu.1, by ring, Or.inl rfl⟩,
      rfl, by simp, rfl, by simp⟩
  exact h1.trans h2

/-- The linear part of the cube of the standard circle. -/
def circleLin : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    (Matrix.toLpLin 2 2 !![(1 / 16 : ℝ), 0, 0; 0, -(1 / 16), 0; 0, 0, -(1 / 16)])

/-- The cube of the standard circle is affine. -/
theorem circleChart_eq : circleChart = fun p => !₂[-(1 / 4), -(1 / 4), 0] + circleLin p := by
  funext p
  ext k
  fin_cases k <;>
    simp [circleChart, circleLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three] <;> ring

/-- The cube of the standard circle is an oriented coordinate ball. -/
theorem isOrientedBall_circleChart :
    IsOrientedBall (Manifold.Orientation.euclidean 3) circleChart := by
  have hC : ContDiff ℝ ∞ circleChart := by
    rw [circleChart_eq]
    exact contDiff_const.add circleLin.contDiff
  have hdet : 0 < circleLin.det := by
    rw [ContinuousLinearMap.det, circleLin, LinearMap.coe_toContinuousLinearMap,
      Matrix.toLpLin_eq_toLin, LinearMap.det_toLin, Matrix.det_fin_three]
    simp
  refine ⟨hC.contMDiff, fun x => ?_, fun p _ q _ h => ?_⟩
  · exact Manifold.Orientation.preservesAt_ofModel_of_det_pos
      (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) (F := circleChart) (z := x)
      (by rw [circleChart_eq, (circleLin.hasFDerivAt.const_add _).fderiv]; exact hdet)
  · ext k
    have hk := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v k) h
    fin_cases k <;> simp [circleChart] at hk ⊢ <;> linarith

/-- The cube of the standard circle lies in the diamond below the crossing. -/
theorem circleChart_image {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ circleChart '' standardBall) :
    |p 0 + 1 / 4| + |p 1 + 1 / 4| < 1 / 2 ∧ p ∈ standardBall := by
  obtain ⟨x, hx, rfl⟩ := hp
  have a0 := abs_le.1 (hx 0)
  have a1 := abs_le.1 (hx 1)
  have a2 := abs_le.1 (hx 2)
  constructor
  · have b0 : |circleChart x 0 + 1 / 4| ≤ 3 / 16 := by
      rw [abs_le]
      constructor <;> simp [circleChart] <;> linarith
    have b1 : |circleChart x 1 + 1 / 4| ≤ 3 / 16 := by
      rw [abs_le]
      constructor <;> simp [circleChart] <;> linarith
    linarith
  · intro k
    fin_cases k <;> simp [circleChart] <;> rw [abs_le] <;> constructor <;> linarith

/-- The cube of the standard circle misses the bump. -/
theorem disjoint_circleChart (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    Disjoint (circleChart '' standardBall) (stripSet bump ℓ) := by
  rw [Set.disjoint_left]
  intro p hp hp'
  linarith [(circleChart_image hp).1, le_of_mem_stripSet_bump ℓ hp']

end Skein.Curl
