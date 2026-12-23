/-
Every point of a CW complex is a nondegenerate base point.
-/
import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.CompactOpen
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Module

/-!
# A point of a CW complex and a neighbourhood that contracts to it

Let `x₀` be a point of a CW complex `X`, in the open cell of the dimension `k`.  There are an open
neighbourhood `V` of `x₀` and a deformation of `X`, starting at the identity, that fixes `x₀`,
maps `V` into itself at all times and ends at a map sending `V` to `x₀`.  Both are built cell by
cell: below the dimension `k` nothing moves; in the cell of `x₀` a small ball about it is shrunk
to it; in a cell of higher dimension the outer shell over the part of `V` on the boundary sphere
is pushed radially to the sphere, where the deformation that is built already takes over.

## Main statements

* `Topology.CWComplex.exists_deformation_to_point`: the neighbourhood and the deformation.
-/

noncomputable section

open Metric Set Function unitInterval

namespace Topology.CWComplex

/-- A map on the image of a compact set in a Hausdorff space is continuous if its composite with
the map onto the image is. -/
theorem continuousOn_image_of_comp {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [T2Space B] {K : Set A} (hK : IsCompact K) {g : A → B} {f : B → C}
    (hg : ContinuousOn g K) (hfg : ContinuousOn (f ∘ g) K) : ContinuousOn f (g '' K) := by
  refine continuousOn_iff_isClosed.2 fun S hS => ?_
  obtain ⟨u, hu, hu'⟩ := continuousOn_iff_isClosed.1 hfg S hS
  refine ⟨g '' (u ∩ K), ((hK.inter_left hu).image_of_continuousOn
    (hg.mono inter_subset_right)).isClosed, ?_⟩
  ext b
  constructor
  · rintro ⟨hb, a, ha, rfl⟩
    exact ⟨⟨a, hu' ▸ ⟨hb, ha⟩, rfl⟩, a, ha, rfl⟩
  · rintro ⟨⟨a, ha, rfl⟩, hb⟩
    exact ⟨((Set.ext_iff.1 hu') a).2 ha |>.1, hb⟩

variable {X : Type*} [TopologicalSpace X] [CWComplex (univ : Set X)]

/-- Every point lies in an open cell. -/
theorem exists_mem_openCell (x : X) :
    ∃ (n : ℕ) (i : cell (univ : Set X) n), x ∈ openCell n i := by
  have h : x ∈ ⋃ (n : ℕ) (i : cell (univ : Set X) n), openCell n i := by
    rw [iUnion_openCell_eq_complex]
    exact mem_univ x
  simpa only [mem_iUnion] using h

/-- Open cells that share a point have one dimension. -/
theorem dim_eq_of_mem {n m : ℕ} {i : cell (univ : Set X) n} {j : cell (univ : Set X) m} {x : X}
    (hi : x ∈ openCell n i) (hj : x ∈ openCell m j) : n = m :=
  congrArg Sigma.fst (eq_of_not_disjoint_openCell (not_disjoint_iff.2 ⟨x, hi, hj⟩))

/-- Open cells of one dimension that share a point are one cell. -/
theorem cell_eq_of_mem {n : ℕ} {i j : cell (univ : Set X) n} {x : X}
    (hi : x ∈ openCell n i) (hj : x ∈ openCell n j) : i = j :=
  eq_of_heq (Sigma.mk.inj (eq_of_not_disjoint_openCell (not_disjoint_iff.2 ⟨x, hi, hj⟩))).2

/-- The inverse of a characteristic map gives a point of the open ball over the point. -/
theorem symm_mem_ball {n : ℕ} {i : cell (univ : Set X) n} {x : X} (hx : x ∈ openCell n i) :
    (map n i).symm x ∈ ball (0 : Fin n → ℝ) 1 ∧ map n i ((map n i).symm x) = x := by
  obtain ⟨v, hv, rfl⟩ := hx
  rw [(map n i).left_inv (by rwa [source_eq n i])]
  exact ⟨hv, rfl⟩

/-- The inverse of a characteristic map undoes it on the open ball. -/
theorem symm_map {n : ℕ} (i : cell (univ : Set X) n) {v : Fin n → ℝ}
    (hv : v ∈ ball (0 : Fin n → ℝ) 1) : (map n i).symm (map n i v) = v :=
  (map n i).left_inv (by rwa [source_eq n i])

/-- A point of the boundary sphere of a cell lies in an open cell of lower dimension. -/
theorem exists_lower_openCell {n : ℕ} (i : cell (univ : Set X) n) {θ : Fin n → ℝ}
    (hθ : θ ∈ sphere (0 : Fin n → ℝ) 1) :
    ∃ (m : ℕ) (j : cell (univ : Set X) m), m < n ∧ map n i θ ∈ openCell m j := by
  obtain ⟨J, hJ⟩ := cellFrontier_subset_finite_openCell (C := (univ : Set X)) n i
  have h := hJ (mem_image_of_mem _ hθ)
  simp only [mem_iUnion, exists_prop] at h
  obtain ⟨m, hm, j, -, hj⟩ := h
  exact ⟨m, j, hm, hj⟩

variable (x₀ : X)

/-- The dimension of the open cell of a point. -/
def dimAt (x : X) : ℕ :=
  Classical.choose (exists_mem_openCell x)

/-- The point lies in an open cell of that dimension. -/
theorem exists_mem_openCell_dimAt (x : X) :
    ∃ i : cell (univ : Set X) (dimAt x), x ∈ openCell (dimAt x) i :=
  Classical.choose_spec (exists_mem_openCell x)

/-- The dimension at a point of an open cell is that of the cell. -/
theorem dimAt_eq {n : ℕ} {i : cell (univ : Set X) n} {x : X} (hx : x ∈ openCell n i) :
    dimAt x = n :=
  dim_eq_of_mem (exists_mem_openCell_dimAt x).choose_spec hx

/-- Half the room that the coordinate `c` of `x₀` leaves in the ball. -/
def room {n : ℕ} (c : Fin n → ℝ) : ℝ := (1 - ‖c‖) / 2

/-- The weight of the shrinking of a ball about `c`: one on that ball, zero off the one twice as
large. -/
def shrinkWeight {n : ℕ} (c v : Fin n → ℝ) : ℝ :=
  max 0 (min 1 ((2 * room c - ‖v - c‖) / room c))

/-- The time that is left for the deformation on the sphere when the radial push has arrived. -/
def lateTime (t : I) (r : ℝ) : I :=
  projIcc 0 1 zero_le_one (min (t : ℝ) (4 * ((1 + (t : ℝ)) * r - 1)))

open Classical in
/-- The deformation in one cell, given that on the cells of lower dimension. -/
def cellPush {n : ℕ} (i : cell (univ : Set X) n) (prev : X → I → X) (v : Fin n → ℝ) (t : I) : X :=
  if x₀ ∈ openCell n i then
    map n i (v - ((t : ℝ) * shrinkWeight ((map n i).symm x₀) v) • (v - (map n i).symm x₀))
  else if dimAt x₀ < n then
    if (1 + (t : ℝ)) * ‖v‖ ≤ 1 then map n i ((1 + (t : ℝ)) • v)
    else prev (map n i (‖v‖⁻¹ • v)) (lateTime t ‖v‖)
  else map n i v

open Classical in
/-- The deformation on the cells below the dimension `n`; the other points stay. -/
def stage : ℕ → X → I → X
  | 0, x, _ => x
  | n + 1, x, t =>
    if h : ∃ i : cell (univ : Set X) n, x ∈ openCell n i then
      cellPush x₀ h.choose (stage n) ((map n h.choose).symm x) t
    else stage n x t

/-- The deformation. -/
def deform (x : X) (t : I) : X :=
  stage x₀ (dimAt x + 1) x t

open Classical in
/-- The part of a cell, in its coordinates, that is contracted to `x₀`, given the part `W` of the
cells of lower dimension. -/
def cellPart {n : ℕ} (i : cell (univ : Set X) n) (W : Set X) : Set (Fin n → ℝ) :=
  if x₀ ∈ openCell n i then ball ((map n i).symm x₀) (room ((map n i).symm x₀))
  else {v | 5 / 8 < ‖v‖ ∧ map n i (‖v‖⁻¹ • v) ∈ W}

open Classical in
/-- The neighbourhood below the dimension `n`. -/
def nbhdStage : ℕ → Set X
  | 0 => ∅
  | n + 1 => nbhdStage n ∪
      ⋃ i : cell (univ : Set X) n, map n i '' (ball 0 1 ∩ cellPart x₀ i (nbhdStage n))

/-- The neighbourhood. -/
def nbhd : Set X :=
  ⋃ n, nbhdStage x₀ n

variable {x₀}

/-- Above the dimension of a point the stages agree at it. -/
theorem stage_eq_deform {x : X} {N : ℕ} (hN : dimAt x < N) (t : I) :
    stage x₀ N x t = deform x₀ x t := by
  induction N, hN using Nat.le_induction with
  | base => rfl
  | succ N hN ih =>
    rw [stage, dif_neg, ih]
    rintro ⟨i, hi⟩
    have := dimAt_eq hi
    omega

/-- The stages of the neighbourhood below a dimension only contain points of lower dimension. -/
theorem dimAt_lt_of_mem_nbhdStage {n : ℕ} {x : X} (hx : x ∈ nbhdStage x₀ n) : dimAt x < n := by
  induction n with
  | zero => exact absurd hx (notMem_empty x)
  | succ n ih =>
    rcases hx with hx | hx
    · exact (ih hx).trans (Nat.lt_succ_self n)
    · obtain ⟨i, v, ⟨hv, -⟩, rfl⟩ := mem_iUnion.1 hx
      rw [dimAt_eq (mem_image_of_mem _ hv)]
      exact Nat.lt_succ_self n

/-- The stages of the neighbourhood increase. -/
theorem nbhdStage_mono {n m : ℕ} (h : n ≤ m) : nbhdStage x₀ n ⊆ nbhdStage x₀ m := by
  induction m, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ m _ ih => exact ih.trans subset_union_left

/-- Below a dimension the neighbourhood is its stage. -/
theorem mem_nbhd_iff {x : X} {n : ℕ} (hx : dimAt x < n) :
    x ∈ nbhd x₀ ↔ x ∈ nbhdStage x₀ n := by
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨n, h⟩⟩
  obtain ⟨m, hm⟩ := mem_iUnion.1 h
  induction m with
  | zero => exact absurd hm (notMem_empty x)
  | succ m ih =>
    rcases hm with hm | hm
    · exact ih hm
    · refine nbhdStage_mono (Nat.succ_le_of_lt ?_) (Or.inr hm)
      obtain ⟨i, v, ⟨hv, -⟩, hvx⟩ := mem_iUnion.1 hm
      have := dimAt_eq (hvx ▸ mem_image_of_mem _ hv : x ∈ openCell m i)
      omega

/-- The dimension at a point of the boundary sphere of a cell is below that of the cell. -/
theorem dimAt_map_sphere {n : ℕ} (i : cell (univ : Set X) n) {θ : Fin n → ℝ}
    (hθ : θ ∈ sphere (0 : Fin n → ℝ) 1) : dimAt (map n i θ) < n := by
  obtain ⟨m, j, hm, hj⟩ := exists_lower_openCell i hθ
  rwa [dimAt_eq hj]

/-- A nonzero vector normalised lies on the sphere. -/
theorem normalise_mem_sphere {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) :
    ‖v‖⁻¹ • v ∈ sphere (0 : Fin n → ℝ) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]

/-- The pushes with two deformations of the lower cells agree if these agree on the sphere. -/
theorem cellPush_congr {n : ℕ} (i : cell (univ : Set X) n) {F G : X → I → X}
    (h : ∀ θ ∈ sphere (0 : Fin n → ℝ) 1, ∀ t, F (map n i θ) t = G (map n i θ) t)
    (v : Fin n → ℝ) (t : I) : cellPush x₀ i F v t = cellPush x₀ i G v t := by
  unfold cellPush
  split_ifs with _ _ h₃ <;> try rfl
  refine h _ (normalise_mem_sphere fun hv => h₃ ?_) _
  simp [hv]

/-- In an open cell the deformation is the push. -/
theorem deform_map_of_mem_ball {n : ℕ} (i : cell (univ : Set X) n) {v : Fin n → ℝ}
    (hv : v ∈ ball (0 : Fin n → ℝ) 1) (t : I) :
    deform x₀ (map n i v) t = cellPush x₀ i (deform x₀) v t := by
  have hx : map n i v ∈ openCell n i := mem_image_of_mem _ hv
  have he : ∃ j : cell (univ : Set X) n, map n i v ∈ openCell n j := ⟨i, hx⟩
  rw [deform, dimAt_eq hx, stage, dif_pos he, cell_eq_of_mem he.choose_spec hx, symm_map i hv]
  exact cellPush_congr i (fun θ hθ t => stage_eq_deform (dimAt_map_sphere i hθ) t) v t

/-- In an open cell the neighbourhood is its part. -/
theorem map_mem_nbhd_of_mem_ball {n : ℕ} (i : cell (univ : Set X) n) {v : Fin n → ℝ}
    (hv : v ∈ ball (0 : Fin n → ℝ) 1) :
    map n i v ∈ nbhd x₀ ↔ v ∈ cellPart x₀ i (nbhd x₀) := by
  have hx : map n i v ∈ openCell n i := mem_image_of_mem _ hv
  have hsphere : ∀ w : Fin n → ℝ, 5 / 8 < ‖w‖ →
      (map n i (‖w‖⁻¹ • w) ∈ nbhd x₀ ↔ map n i (‖w‖⁻¹ • w) ∈ nbhdStage x₀ n) := fun w hw =>
    mem_nbhd_iff (dimAt_map_sphere i (normalise_mem_sphere fun h => by simp [h] at hw; linarith))
  have hpart : v ∈ cellPart x₀ i (nbhd x₀) ↔ v ∈ cellPart x₀ i (nbhdStage x₀ n) := by
    unfold cellPart
    split_ifs
    · exact Iff.rfl
    · exact and_congr_right fun h => hsphere v h
  rw [hpart, mem_nbhd_iff (show dimAt (map n i v) < n + 1 by rw [dimAt_eq hx]; omega)]
  constructor
  · rintro (h | h)
    · have := dimAt_lt_of_mem_nbhdStage h
      rw [dimAt_eq hx] at this
      omega
    · obtain ⟨j, w, ⟨hw, hw'⟩, hwx⟩ := mem_iUnion.1 h
      obtain rfl : j = i := cell_eq_of_mem (hwx ▸ mem_image_of_mem _ hw) hx
      obtain rfl : w = v := (map n j).injOn (by rwa [source_eq n j]) (by rwa [source_eq n j]) hwx
      exact hw'
  · exact fun h => Or.inr (mem_iUnion.2 ⟨i, v, ⟨hv, h⟩, rfl⟩)

/-- Points in dimensions below that of `x₀` do not move and are outside the neighbourhood. -/
theorem deform_eq_and_notMem_of_dimAt_lt {x : X} (hx : dimAt x < dimAt x₀) :
    (∀ t, deform x₀ x t = x) ∧ x ∉ nbhd x₀ := by
  induction hn : dimAt x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    obtain ⟨i, hi⟩ := exists_mem_openCell_dimAt x
    obtain ⟨hv, hmap⟩ := symm_mem_ball hi
    have h0 : x₀ ∉ openCell (dimAt x) i := fun h => by
      have := dimAt_eq h
      omega
    constructor
    · intro t
      rw [← hmap, deform_map_of_mem_ball i hv, cellPush, if_neg h0, if_neg (by omega)]
    · rw [← hmap, map_mem_nbhd_of_mem_ball i hv, cellPart, if_neg h0]
      rintro ⟨hr, hmem⟩
      have hlt := dimAt_map_sphere i (normalise_mem_sphere fun h => by
        rw [h, norm_zero] at hr; linarith : ‖(map _ i).symm x‖⁻¹ • (map _ i).symm x ∈ _)
      exact (ih _ (by omega) (by omega) rfl).2 hmem

/-- The coordinate of `x₀` leaves room in the ball. -/
theorem room_pos {n : ℕ} {c : Fin n → ℝ} (hc : c ∈ ball (0 : Fin n → ℝ) 1) : 0 < room c := by
  rw [mem_ball_zero_iff] at hc
  unfold room
  linarith

/-- A point of the sphere is outside the double ball about the coordinate of `x₀`. -/
theorem two_room_le {n : ℕ} {c v : Fin n → ℝ} (hv : v ∈ sphere (0 : Fin n → ℝ) 1) :
    2 * room c ≤ ‖v - c‖ := by
  have := norm_sub_norm_le v c
  rw [mem_sphere_zero_iff_norm.1 hv] at this
  unfold room
  linarith

/-- The weight of the shrinking lies in `[0, 1]`. -/
theorem shrinkWeight_mem {n : ℕ} (c v : Fin n → ℝ) : shrinkWeight c v ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The weight is zero off the double ball. -/
theorem shrinkWeight_eq_zero {n : ℕ} {c v : Fin n → ℝ} (hc : 0 < room c)
    (h : 2 * room c ≤ ‖v - c‖) : shrinkWeight c v = 0 :=
  max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hc.le))

/-- The weight is one on the small ball. -/
theorem shrinkWeight_eq_one {n : ℕ} {c v : Fin n → ℝ} (hc : 0 < room c)
    (h : ‖v - c‖ ≤ room c) : shrinkWeight c v = 1 := by
  have : 1 ≤ (2 * room c - ‖v - c‖) / room c := by
    rw [le_div_iff₀ hc]
    linarith
  rw [shrinkWeight, min_eq_left this, max_eq_right zero_le_one]

/-- The time left on the sphere is the whole time. -/
theorem lateTime_one (t : I) : lateTime t 1 = t := by
  have h : min (t : ℝ) (4 * ((1 + (t : ℝ)) * 1 - 1)) = t := min_eq_left (by linarith [t.2.1])
  rw [lateTime, h, projIcc_val]

/-- At time zero nothing has moved. -/
theorem deform_zero (x : X) : deform x₀ x 0 = x := by
  obtain ⟨i, hi⟩ := exists_mem_openCell_dimAt x
  obtain ⟨hv, hmap⟩ := symm_mem_ball hi
  have h := deform_map_of_mem_ball (x₀ := x₀) i hv 0
  rw [hmap] at h
  rw [h, cellPush]
  split_ifs with _ _ h₃
  · simpa using hmap
  · simpa using hmap
  · exact absurd (by simpa using (mem_ball_zero_iff.1 hv).le) h₃
  · exact hmap

/-- On a closed cell the deformation is the push. -/
theorem deform_map {n : ℕ} (i : cell (univ : Set X) n) {v : Fin n → ℝ}
    (hv : v ∈ closedBall (0 : Fin n → ℝ) 1) (t : I) :
    deform x₀ (map n i v) t = cellPush x₀ i (deform x₀) v t := by
  rcases (mem_closedBall_zero_iff.1 hv).lt_or_eq with hlt | heq
  · exact deform_map_of_mem_ball i (mem_ball_zero_iff.2 hlt) t
  have hs : v ∈ sphere (0 : Fin n → ℝ) 1 := mem_sphere_zero_iff_norm.2 heq
  have hd := dimAt_map_sphere i hs
  rw [cellPush]
  split_ifs with h₁ h₂ h₃
  · rw [shrinkWeight_eq_zero (room_pos (symm_mem_ball h₁).1) (two_room_le hs), mul_zero, zero_smul,
      sub_zero, (deform_eq_and_notMem_of_dimAt_lt (by rw [dimAt_eq h₁]; omega)).1]
  · have ht : (t : ℝ) = 0 := le_antisymm (by rw [heq, mul_one] at h₃; linarith) t.2.1
    rw [show t = 0 from Subtype.ext ht, deform_zero]
    simp
  · rw [heq, inv_one, one_smul, lateTime_one]
  · rcases (Nat.le_of_not_lt h₂).lt_or_eq with h | h
    · exact (deform_eq_and_notMem_of_dimAt_lt (by omega)).1 t
    · subst h
      exact (deform_eq_and_notMem_of_dimAt_lt hd).1 t

/-- On a closed cell the neighbourhood is its part. -/
theorem map_mem_nbhd {n : ℕ} (i : cell (univ : Set X) n) {v : Fin n → ℝ}
    (hv : v ∈ closedBall (0 : Fin n → ℝ) 1) :
    map n i v ∈ nbhd x₀ ↔ v ∈ cellPart x₀ i (nbhd x₀) := by
  rcases (mem_closedBall_zero_iff.1 hv).lt_or_eq with hlt | heq
  · exact map_mem_nbhd_of_mem_ball i (mem_ball_zero_iff.2 hlt)
  have hs : v ∈ sphere (0 : Fin n → ℝ) 1 := mem_sphere_zero_iff_norm.2 heq
  rw [cellPart]
  split_ifs with h₁
  · refine iff_of_false ?_ fun h => ?_
    · exact (deform_eq_and_notMem_of_dimAt_lt
        (by rw [dimAt_eq h₁]; exact dimAt_map_sphere i hs)).2
    · rw [mem_ball_iff_norm] at h
      linarith [two_room_le (c := (map n i).symm x₀) hs, room_pos (symm_mem_ball h₁).1]
  · simp only [mem_ofPred_eq, heq, inv_one, one_smul]
    norm_num

/-- The chosen point lies in the neighbourhood. -/
theorem self_mem_nbhd : x₀ ∈ nbhd x₀ := by
  obtain ⟨i, hi⟩ := exists_mem_openCell_dimAt x₀
  obtain ⟨hv, hmap⟩ := symm_mem_ball hi
  have h := (map_mem_nbhd_of_mem_ball (x₀ := x₀) i hv).2 (by
    rw [cellPart, if_pos hi]
    exact mem_ball_self (room_pos hv))
  rwa [hmap] at h

/-- The chosen point stays. -/
theorem deform_self (t : I) : deform x₀ x₀ t = x₀ := by
  obtain ⟨i, hi⟩ := exists_mem_openCell_dimAt x₀
  obtain ⟨hv, hmap⟩ := symm_mem_ball hi
  have h := deform_map_of_mem_ball (x₀ := x₀) i hv t
  rw [cellPush, if_pos hi] at h
  simpa [hmap] using h

/-- The neighbourhood stays in itself and is sent to the point at time one. -/
theorem deform_mem_nbhd {x : X} (hx : x ∈ nbhd x₀) :
    (∀ t, deform x₀ x t ∈ nbhd x₀) ∧ deform x₀ x 1 = x₀ := by
  induction hn : dimAt x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    obtain ⟨i, hi⟩ := exists_mem_openCell_dimAt x
    obtain ⟨hv, hmap⟩ := symm_mem_ball hi
    set v := (map _ i).symm x
    rw [← hmap, map_mem_nbhd_of_mem_ball i hv] at hx
    by_cases h₁ : x₀ ∈ openCell (dimAt x) i
    · rw [cellPart, if_pos h₁, mem_ball_iff_norm] at hx
      obtain ⟨hc, hcmap⟩ := symm_mem_ball h₁
      set c := (map _ i).symm x₀
      have hd : ∀ t : I, deform x₀ x t = map _ i (v - (t : ℝ) • (v - c)) := fun t => by
        conv_lhs => rw [← hmap]
        rw [deform_map_of_mem_ball i hv, cellPush, if_pos h₁,
          shrinkWeight_eq_one (room_pos hc) hx.le, mul_one]
      refine ⟨fun t => ?_, ?_⟩
      · have he : v - (t : ℝ) • (v - c) - c = (1 - (t : ℝ)) • (v - c) := by module
        have hball : ‖v - (t : ℝ) • (v - c) - c‖ < room c := by
          rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 t.2.2)]
          exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self 1 t.2.1)).trans_lt hx
        have hw : v - (t : ℝ) • (v - c) ∈ ball (0 : Fin (dimAt x) → ℝ) 1 := by
          rw [mem_ball_zero_iff]
          have := norm_le_norm_add_norm_sub' (v - (t : ℝ) • (v - c)) c
          have := room_pos hc
          unfold room at *
          linarith
        rw [hd, map_mem_nbhd_of_mem_ball i hw, cellPart, if_pos h₁, mem_ball_iff_norm]
        exact hball
      · rw [hd, Set.Icc.coe_one, one_smul, sub_sub_cancel, hcmap]
    · rw [cellPart, if_neg h₁] at hx
      obtain ⟨hr, hmem⟩ := hx
      have hv0 : v ≠ 0 := fun h => by rw [h, norm_zero] at hr; linarith
      have hθ := normalise_mem_sphere hv0
      have hlt := dimAt_map_sphere i hθ
      have h₂ : dimAt x₀ < dimAt x := by
        by_contra hcon
        exact (deform_eq_and_notMem_of_dimAt_lt (by omega)).2 hmem
      obtain ⟨hstay, hend⟩ := ih _ (by omega) hmem rfl
      have hd : ∀ t : I, deform x₀ x t =
          if (1 + (t : ℝ)) * ‖v‖ ≤ 1 then map _ i ((1 + (t : ℝ)) • v)
          else deform x₀ (map _ i (‖v‖⁻¹ • v)) (lateTime t ‖v‖) := fun t => by
        conv_lhs => rw [← hmap]
        rw [deform_map_of_mem_ball i hv, cellPush, if_neg h₁, if_pos h₂]
      refine ⟨fun t => ?_, ?_⟩
      · rw [hd]
        split_ifs with h₃
        · have ha : 0 < 1 + (t : ℝ) := by linarith [t.2.1]
          have hnorm : ‖(1 + (t : ℝ)) • v‖ = (1 + (t : ℝ)) * ‖v‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
          rw [map_mem_nbhd i (mem_closedBall_zero_iff.2 (hnorm ▸ h₃)), cellPart, if_neg h₁]
          refine ⟨hnorm ▸ hr.trans_le (le_mul_of_one_le_left (norm_nonneg _)
            (by linarith [t.2.1])), ?_⟩
          rwa [hnorm, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ ha.ne', mul_one]
        · exact hstay _
      · rw [hd, if_neg (by rw [Set.Icc.coe_one]; linarith)]
        have hlate : lateTime 1 ‖v‖ = 1 := by
          rw [lateTime, Set.Icc.coe_one, min_eq_left (by linarith)]
          exact Subtype.ext (by simp)
        rw [hlate]
        exact hend

variable [T2Space X]

/-- The deformation is continuous on every closed cell times the interval. -/
theorem continuousOn_deform (n : ℕ) (i : cell (univ : Set X) n) :
    ContinuousOn (fun p : X × I => deform x₀ p.1 p.2) (closedCell n i ×ˢ univ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hfr : ContinuousOn (fun p : X × I => deform x₀ p.1 p.2)
        (cellFrontier n i ×ˢ univ) := by
      obtain ⟨J, hJ⟩ := cellFrontier_subset_finite_closedCell (C := (univ : Set X)) n i
      let κ := Σ m : Fin n, {j // j ∈ J m}
      refine ((locallyFinite_of_finite fun q : κ => closedCell (q.1 : ℕ) q.2.1 ×ˢ
        (univ : Set I)).continuousOn_iUnion (fun q => isClosed_closedCell.prod isClosed_univ)
        fun q => ih _ q.1.2 _).mono ?_
      rintro ⟨x, t⟩ ⟨hx, -⟩
      have h := hJ hx
      simp only [mem_iUnion, exists_prop] at h
      obtain ⟨m, hm, j, hj, hxj⟩ := h
      exact mem_iUnion.2 ⟨⟨⟨m, hm⟩, ⟨j, hj⟩⟩, hxj, mem_univ _⟩
    rw [show closedCell n i ×ˢ (univ : Set I) =
        Prod.map (map n i) id '' (closedBall (0 : Fin n → ℝ) 1 ×ˢ univ) by
      rw [prodMap_image_prod, image_id]
      rfl]
    have hmap : ContinuousOn (Prod.map (map n i) (id : I → I))
        (closedBall (0 : Fin n → ℝ) 1 ×ˢ univ) :=
      (continuousOn n i).prodMap continuousOn_id
    refine continuousOn_image_of_comp ((isCompact_closedBall _ _).prod isCompact_univ) hmap ?_
    refine ContinuousOn.congr ?_ fun p hp => deform_map i hp.1 p.2
    change ContinuousOn (fun p : (Fin n → ℝ) × I => cellPush x₀ i (deform x₀) p.1 p.2) _
    unfold cellPush
    by_cases h₁ : x₀ ∈ openCell n i
    · simp only [if_pos h₁]
      set c := (map n i).symm x₀
      obtain ⟨hc, -⟩ := symm_mem_ball h₁
      refine (continuousOn n i).comp (Continuous.continuousOn ?_) fun p hp => ?_
      · have : room c ≠ 0 := (room_pos hc).ne'
        unfold shrinkWeight
        fun_prop
      · have hs : (p.2 : ℝ) * shrinkWeight c p.1 ∈ Icc (0 : ℝ) 1 :=
          ⟨mul_nonneg p.2.2.1 (shrinkWeight_mem c p.1).1,
            mul_le_one₀ p.2.2.2 (shrinkWeight_mem c p.1).1 (shrinkWeight_mem c p.1).2⟩
        have h := (convex_closedBall (0 : Fin n → ℝ) 1) hp.1 (ball_subset_closedBall hc)
          (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 _)
        convert h using 1
        module
    simp only [if_neg h₁]
    by_cases h₂ : dimAt x₀ < n
    swap
    · simp only [if_neg h₂]
      exact (continuousOn n i).comp continuousOn_fst fun p hp => hp.1
    simp only [if_pos h₂]
    set K : Set ((Fin n → ℝ) × I) := closedBall 0 1 ×ˢ univ
    let r : (Fin n → ℝ) × I → ℝ := fun p => (1 + (p.2 : ℝ)) * ‖p.1‖
    have hr : Continuous r := by fun_prop
    have hne : ∀ p : (Fin n → ℝ) × I, 1 ≤ r p → p.1 ≠ 0 := fun p hp h => by
      simp [r, h] at hp
      linarith
    have hpull : ContinuousOn (fun p : (Fin n → ℝ) × I =>
        deform x₀ (map n i (‖p.1‖⁻¹ • p.1)) (lateTime p.2 ‖p.1‖)) {p | 1 ≤ r p} := by
      refine hfr.comp (f := fun p : (Fin n → ℝ) × I =>
        (map n i (‖p.1‖⁻¹ • p.1), lateTime p.2 ‖p.1‖)) (ContinuousOn.prodMk ?_ ?_) fun p hp =>
          ⟨mem_image_of_mem _ (normalise_mem_sphere (hne p hp)), mem_univ _⟩
      · refine (continuousOn n i).comp ((continuous_fst.norm.continuousOn.inv₀ fun p hp =>
          norm_ne_zero_iff.2 (hne p hp)).smul continuousOn_fst) fun p hp =>
            sphere_subset_closedBall (normalise_mem_sphere (hne p hp))
      · unfold lateTime
        exact (continuous_projIcc.comp (by fun_prop)).continuousOn
    refine ContinuousOn.if (fun p hp => ?_) ?_ ?_
    · have hp1 : r p = 1 := frontier_le_subset_eq hr continuous_const hp.2
      have hv := hne p hp1.ge
      have he : (‖p.1‖⁻¹ : ℝ) • p.1 = (1 + (p.2 : ℝ)) • p.1 := by
        congr 1
        exact (eq_inv_of_mul_eq_one_left hp1).symm
      have ht : lateTime p.2 ‖p.1‖ = 0 := by
        rw [lateTime, show (1 + (p.2 : ℝ)) * ‖p.1‖ = 1 from hp1, sub_self, mul_zero,
          min_eq_right p.2.2.1, projIcc_of_le_left _ le_rfl]
        rfl
      rw [ht, deform_zero, he]
    · refine (continuousOn n i).comp (Continuous.continuousOn (by fun_prop)) fun p hp => ?_
      have hle : r p ≤ 1 := closure_minimal (fun _ h => h) (isClosed_le hr continuous_const) hp.2
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [p.2.2.1] : (0 : ℝ) ≤ 1 + (p.2 : ℝ))]
      exact hle
    · refine hpull.mono fun p hp => ?_
      exact closure_minimal (fun q hq => (not_le.1 hq).le) (isClosed_le continuous_const hr) hp.2

/-- The neighbourhood is open. -/
theorem isOpen_nbhd : IsOpen (nbhd x₀) := by
  rw [← isClosed_compl_iff, closed (univ : Set X) _ (subset_univ _)]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i
    have hfr : IsClosed ((nbhd x₀)ᶜ ∩ cellFrontier n i) := by
      cases n with
      | zero => simp [cellFrontier_zero_eq_empty]
      | succ m =>
        exact isClosed_inter_cellFrontier_succ_of_le_isClosed_inter_closedCell
          (fun l hl j => ih l (Nat.lt_succ_of_le hl) j) i
    have heq : (nbhd x₀)ᶜ ∩ closedCell n i =
        map n i '' (closedBall 0 1 \ cellPart x₀ i (nbhd x₀)) := by
      ext x
      constructor
      · rintro ⟨hx, v, hv, rfl⟩
        exact ⟨v, ⟨hv, fun h => hx ((map_mem_nbhd i hv).2 h)⟩, rfl⟩
      · rintro ⟨v, ⟨hv, hv'⟩, rfl⟩
        exact ⟨fun h => hv' ((map_mem_nbhd i hv).1 h), v, hv, rfl⟩
    rw [heq]
    refine (IsCompact.image_of_continuousOn ?_ ((continuousOn n i).mono sdiff_subset)).isClosed
    refine (isCompact_closedBall (0 : Fin n → ℝ) 1).of_isClosed_subset ?_ sdiff_subset
    rw [cellPart]
    split_ifs with h₁
    · exact isClosed_closedBall.sdiff isOpen_ball
    set S : Set (Fin n → ℝ) := {v | 5 / 8 ≤ ‖v‖} ∩ closedBall 0 1
    have hg : ContinuousOn (fun v : Fin n → ℝ => map n i (‖v‖⁻¹ • v)) S := by
      have hne : ∀ v ∈ S, v ≠ 0 := fun v hv h => by
        have := hv.1
        simp [h] at this
        linarith
      exact (continuousOn n i).comp ((continuous_norm.continuousOn.inv₀ fun v hv =>
        norm_ne_zero_iff.2 (hne v hv)).smul continuousOn_id) fun v hv =>
          sphere_subset_closedBall (normalise_mem_sphere (hne v hv))
    have hS : IsClosed S := (isClosed_le continuous_const continuous_norm).inter isClosed_closedBall
    have hpre := hg.preimage_isClosed_of_isClosed hS hfr
    have hsplit : closedBall (0 : Fin n → ℝ) 1 \
        {v | 5 / 8 < ‖v‖ ∧ map n i (‖v‖⁻¹ • v) ∈ nbhd x₀} =
        (closedBall 0 1 ∩ {v | ‖v‖ ≤ 5 / 8}) ∪
          (S ∩ (fun v => map n i (‖v‖⁻¹ • v)) ⁻¹' ((nbhd x₀)ᶜ ∩ cellFrontier n i)) := by
      ext v
      constructor
      · rintro ⟨hv, hv'⟩
        rcases le_or_gt ‖v‖ (5 / 8) with h | h
        · exact Or.inl ⟨hv, h⟩
        · refine Or.inr ⟨⟨h.le, hv⟩, fun hm => hv' ⟨h, hm⟩, mem_image_of_mem _
            (normalise_mem_sphere fun h0 => by rw [h0, norm_zero] at h; linarith)⟩
      · rintro (⟨hv, h⟩ | ⟨⟨-, hv⟩, hm, -⟩)
        · exact ⟨hv, fun h' => (not_lt.2 h) h'.1⟩
        · exact ⟨hv, fun h' => hm h'.2⟩
    rw [hsplit]
    exact (isClosed_closedBall.inter (isClosed_le continuous_norm continuous_const)).union hpre

/-- The deformation is continuous. -/
theorem continuous_deform : Continuous fun p : I × X => deform x₀ p.2 p.1 := by
  have hpt : ∀ x : X, Continuous fun t => deform x₀ x t := fun x => by
    obtain ⟨i, hi⟩ := exists_mem_openCell_dimAt x
    exact (continuousOn_deform _ i).comp_continuous (by fun_prop : Continuous fun t : I => (x, t))
      fun t => ⟨openCell_subset_closedCell _ _ hi, mem_univ _⟩
  let Φ : X → C(I, X) := fun x => ⟨fun t => deform x₀ x t, hpt x⟩
  have hΦ : ∀ n (i : cell (univ : Set X) n), ContinuousOn Φ (closedCell n i) := fun n i => by
    rw [continuousOn_iff_continuous_domRestrict]
    have h : Continuous fun p : closedCell n i × I => deform x₀ p.1 p.2 :=
      (continuousOn_deform n i).comp_continuous
        (by fun_prop : Continuous fun p : closedCell n i × I => ((p.1 : X), p.2))
        fun p => ⟨p.1.2, mem_univ _⟩
    exact (ContinuousMap.curry ⟨_, h⟩).continuous
  have hc : Continuous Φ := by
    refine continuous_iff_isClosed.2 fun S hS => ?_
    rw [closed (univ : Set X) _ (subset_univ _)]
    intro n i
    obtain ⟨u, hu, hu'⟩ := continuousOn_iff_isClosed.1 (hΦ n i) S hS
    rw [hu']
    exact hu.inter isClosed_closedCell
  exact (ContinuousMap.continuous_uncurry_of_continuous ⟨Φ, hc⟩).comp continuous_swap

/-- **Points of CW complexes are nondegenerate base points.**  A point of a CW complex has an
open neighbourhood with a deformation of the complex that starts at the identity, fixes the point,
maps the neighbourhood into itself and ends at a map sending the neighbourhood to the point. -/
theorem exists_deformation_to_point (x₀ : X) :
    ∃ (V : Set X) (h : C(I × X, X)), IsOpen V ∧ x₀ ∈ V ∧ (∀ x, h (0, x) = x) ∧
      (∀ t, h (t, x₀) = x₀) ∧ (∀ t, ∀ x ∈ V, h (t, x) ∈ V) ∧ ∀ x ∈ V, h (1, x) = x₀ :=
  ⟨nbhd x₀, ⟨fun p => deform x₀ p.2 p.1, continuous_deform⟩, isOpen_nbhd, self_mem_nbhd,
    deform_zero, deform_self, fun t _ hx => (deform_mem_nbhd hx).1 t,
    fun _ hx => (deform_mem_nbhd hx).2⟩

end Topology.CWComplex

end
