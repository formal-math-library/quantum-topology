import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Handle
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Cells of the integer grid in space as handles

A cell of the integer grid is given by its lowest vertex and the set of its directions. Its open
cell, thickened in the other directions, is the image of an open handle whose end lies as near
the boundary of the cell as wished.

## Main definitions

* `Canon.Smoothing.gridCell`: the closed cell.
* `Canon.Smoothing.gridBox`: the open cell thickened in the other directions.

## Main results

* `Canon.Smoothing.exists_handle_of_gridCell`
* `Canon.Smoothing.disjoint_gridBox`, `Canon.Smoothing.disjoint_gridBox_gridCell`
-/

noncomputable section

open Set Filter Topology Real
open scoped Manifold ContDiff

namespace Canon.Smoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {c c' : Fin 3 → ℤ} {S S' : Finset (Fin 3)} {y z : E3}

/-- The closed cell with lowest vertex `c` and directions `S`. -/
def gridCell (c : Fin 3 → ℤ) (S : Finset (Fin 3)) : Set E3 :=
  {y | ∀ i, (i ∈ S → y i ∈ Icc (c i : ℝ) (c i + 1)) ∧ (i ∉ S → y i = c i)}

/-- The open cell with lowest vertex `c` and directions `S`, thickened by less than one half in
the other directions. -/
def gridBox (c : Fin 3 → ℤ) (S : Finset (Fin 3)) : Set E3 :=
  {y | ∀ i, (i ∈ S → y i ∈ Ioo (c i : ℝ) (c i + 1)) ∧ (i ∉ S → |y i - c i| < 1 / 2)}

theorem isOpen_gridBox (c : Fin 3 → ℤ) (S : Finset (Fin 3)) : IsOpen (gridBox c S) := by
  have : gridBox c S = ⋂ i, (fun y : E3 => y i) ⁻¹'
      (if i ∈ S then Ioo (c i : ℝ) (c i + 1) else Metric.ball (c i : ℝ) (1 / 2)) := by
    ext y
    simp only [gridBox, mem_ofPred_eq, mem_iInter, mem_preimage]
    refine forall_congr' fun i => ?_
    by_cases hi : i ∈ S <;> simp [hi, Metric.mem_ball, Real.dist_eq]
  rw [this]
  refine isOpen_iInter_of_finite fun i => IsOpen.preimage (by fun_prop) ?_
  split_ifs
  · exact isOpen_Ioo
  · exact Metric.isOpen_ball

theorem isCompact_gridCell (c : Fin 3 → ℤ) (S : Finset (Fin 3)) : IsCompact (gridCell c S) := by
  have : gridCell c S = ⋂ i, (fun y : E3 => y i) ⁻¹'
      (if i ∈ S then Icc (c i : ℝ) (c i + 1) else {(c i : ℝ)}) := by
    ext y
    simp only [gridCell, mem_ofPred_eq, mem_iInter, mem_preimage]
    refine forall_congr' fun i => ?_
    by_cases hi : i ∈ S <;> simp [hi]
  have hclosed : IsClosed (gridCell c S) := by
    rw [this]
    refine isClosed_iInter fun i => IsClosed.preimage (by fun_prop) ?_
    split_ifs
    · exact isClosed_Icc
    · exact isClosed_singleton
  refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
  refine (Metric.isBounded_closedBall (x := (0 : E3))
    (r := Real.sqrt (∑ i, (|(c i : ℝ)| + 1) ^ 2))).subset fun y hy => ?_
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  rw [Real.norm_eq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  by_cases hi : i ∈ S
  · obtain ⟨h1, h2⟩ := (hy i).1 hi
    rw [abs_le]
    constructor <;> linarith [abs_nonneg (c i : ℝ), le_abs_self (c i : ℝ), neg_abs_le (c i : ℝ)]
  · rw [(hy i).2 hi]; linarith

theorem disjoint_gridBox_gridCell (hcard : S'.card ≤ S.card) (hne : (c', S') ≠ (c, S)) :
    Disjoint (gridBox c S) (gridCell c' S') := by
  refine disjoint_left.2 fun y hy hy' => hne ?_
  have hsub : S ⊆ S' := fun i hi => by
    by_contra hi'
    obtain ⟨h1, h2⟩ := (hy i).1 hi
    rw [(hy' i).2 hi'] at h1 h2
    norm_cast at h1 h2
    omega
  obtain rfl := Finset.eq_of_subset_of_card_le hsub hcard
  refine Prod.ext (funext fun i => ?_) rfl
  by_cases hi : i ∈ S
  · obtain ⟨h1, h2⟩ := (hy i).1 hi
    obtain ⟨h3, h4⟩ := (hy' i).1 hi
    have h5 : c i < c' i + 1 := by exact_mod_cast h1.trans_le h4
    have h6 : c' i < c i + 1 := by exact_mod_cast h3.trans_lt h2
    show c' i = c i
    omega
  · have h := (hy i).2 hi
    rw [(hy' i).2 hi, abs_lt] at h
    have h5 : ((c' i : ℝ) - c i) < 1 := by linarith
    have h6 : -1 < ((c' i : ℝ) - c i) := by linarith
    norm_cast at h5 h6
    show c' i = c i
    omega

/-- Thickened open cells with the same directions are disjoint. -/
theorem disjoint_gridBox (hne : c' ≠ c) : Disjoint (gridBox c S) (gridBox c' S) := by
  refine disjoint_left.2 fun y hy hy' => hne (funext fun i => ?_)
  by_cases hi : i ∈ S
  · obtain ⟨h1, h2⟩ := (hy i).1 hi
    obtain ⟨h3, h4⟩ := (hy' i).1 hi
    have h5 : c i < c' i + 1 := by exact_mod_cast h1.trans h4
    have h6 : c' i < c i + 1 := by exact_mod_cast h3.trans h2
    omega
  · have h := abs_lt.1 ((hy i).2 hi)
    have h' := abs_lt.1 ((hy' i).2 hi)
    have h5 : (c i : ℝ) < (c' i : ℝ) + 1 := by linarith
    have h6 : (c' i : ℝ) < (c i : ℝ) + 1 := by linarith
    norm_cast at h5 h6
    omega

/-- A thickened open cell lies near any point of the cell. -/
theorem dist_le_of_mem_gridBox (hy : y ∈ gridBox c S) (hz : z ∈ gridBox c S) : dist y z ≤ 2 := by
  have h : ∀ i, |y i - z i| ≤ 1 := by
    intro i
    by_cases hi : i ∈ S
    · obtain ⟨h1, h2⟩ := (hy i).1 hi
      obtain ⟨h3, h4⟩ := (hz i).1 hi
      rw [abs_le]; constructor <;> linarith
    · have h1 := abs_lt.1 ((hy i).2 hi)
      have h2 := abs_lt.1 ((hz i).2 hi)
      rw [abs_le]; constructor <;> linarith
  rw [dist_eq_norm, EuclideanSpace.norm_eq,
    Real.sqrt_le_left (by norm_num), Fin.sum_univ_three]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  nlinarith [h 0, h 1, h 2, abs_le.1 (h 0), abs_le.1 (h 1), abs_le.1 (h 2)]

/-- The boundary of a cell consists of cells with one direction fewer. -/
theorem exists_face_of_notMem_gridBox (hy : y ∈ gridCell c S) (hy' : y ∉ gridBox c S) :
    ∃ i ∈ S, ∃ c', y ∈ gridCell c' (S.erase i) ∧
      gridCell c' (S.erase i) ⊆ gridCell c S := by
  obtain ⟨i, hi, hend⟩ : ∃ i ∈ S, y i = c i ∨ y i = c i + 1 := by
    by_contra hcon
    push Not at hcon
    refine hy' fun i => ⟨fun hi => ?_, fun hi => by rw [(hy i).2 hi]; norm_num⟩
    obtain ⟨h1, h2⟩ := (hy i).1 hi
    exact ⟨h1.lt_of_ne (hcon i hi).1.symm, h2.lt_of_ne (hcon i hi).2⟩
  obtain ⟨v, hv, hvy⟩ : ∃ v, (v = c i ∨ v = c i + 1) ∧ y i = v := by
    rcases hend with h | h
    · exact ⟨c i, .inl rfl, h⟩
    · exact ⟨c i + 1, .inr rfl, by push_cast; exact h⟩
  refine ⟨i, hi, Function.update c i v, fun j => ⟨fun hj => ?_, fun hj => ?_⟩, ?_⟩
  · obtain ⟨hji, hjS⟩ := Finset.mem_erase.1 hj
    simpa [hji] using (hy j).1 hjS
  · rcases eq_or_ne j i with rfl | hji
    · simpa using hvy
    · simpa [hji] using (hy j).2 fun h => hj (Finset.mem_erase.2 ⟨hji, h⟩)
  · intro z hz j
    rcases eq_or_ne j i with rfl | hji
    · refine ⟨fun _ => ?_, fun h => absurd hi h⟩
      rw [(hz j).2 (by simp), Function.update_self]
      rcases hv with rfl | rfl <;> simp
    · have := hz j
      simp only [Finset.mem_erase, ne_eq, hji, not_false_eq_true, true_and,
        Function.update_of_ne hji] at this
      exact this

/-- Every point lies in a cube of the grid. -/
theorem mem_gridCell_floor (y : E3) : y ∈ gridCell (fun i => ⌊y i⌋) Finset.univ := fun i =>
  ⟨fun _ => ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩, fun hi => absurd (Finset.mem_univ i) hi⟩

theorem dist_le_of_mem_gridCell (hy : y ∈ gridCell c S) (hz : z ∈ gridCell c S) :
    dist y z ≤ 2 := by
  have h : ∀ i, |y i - z i| ≤ 1 := by
    intro i
    by_cases hi : i ∈ S
    · obtain ⟨h1, h2⟩ := (hy i).1 hi
      obtain ⟨h3, h4⟩ := (hz i).1 hi
      rw [abs_le]; constructor <;> linarith
    · simp [(hy i).2 hi, (hz i).2 hi]
  rw [dist_eq_norm, EuclideanSpace.norm_eq,
    Real.sqrt_le_left (by norm_num), Fin.sum_univ_three]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  nlinarith [h 0, h 1, h 2, abs_le.1 (h 0), abs_le.1 (h 1), abs_le.1 (h 2)]

/-- The integer vertices of a bounded box are finite. -/
theorem finite_setOf_gridCell_inter {B : Set E3} (hB : Bornology.IsBounded B)
    (S : Finset (Fin 3)) : {c | (gridCell c S ∩ B).Nonempty}.Finite := by
  obtain ⟨R, hR⟩ := hB.subset_closedBall 0
  refine (Set.Finite.pi fun _ : Fin 3 => finite_Icc (-⌈R⌉ - 1) (⌈R⌉ + 1)).subset ?_
  rintro c ⟨y, hy, hyB⟩ i -
  have h1 : |y i| ≤ R := by
    have h2 := PiLp.norm_apply_le y i
    rw [Real.norm_eq_abs] at h2
    exact h2.trans (by simpa using hR hyB)
  have h3 : y i - 1 ≤ c i ∧ (c i : ℝ) ≤ y i := by
    by_cases hi : i ∈ S
    · obtain ⟨a, b⟩ := (hy i).1 hi
      exact ⟨by linarith, a⟩
    · rw [(hy i).2 hi]; constructor <;> linarith
  have h4 := Int.le_ceil R
  rw [abs_le] at h1
  constructor <;> (rw [← Int.cast_le (R := ℝ)]; push_cast; linarith)

/-- The vertices and lower faces of the cubes of a finite family form a finite family. -/
theorem finite_setOf_gridCell_subset {Q : Set (Fin 3 → ℤ)} (hQ : Q.Finite)
    (S : Finset (Fin 3)) :
    {c | ∃ q ∈ Q, gridCell c S ⊆ gridCell q Finset.univ}.Finite := by
  have hb : Bornology.IsBounded (⋃ q ∈ Q, gridCell q Finset.univ) :=
    (hQ.isCompact_biUnion fun q _ => isCompact_gridCell q _).isBounded
  refine (finite_setOf_gridCell_inter hb S).subset ?_
  rintro c ⟨q, hq, hsub⟩
  have hc : WithLp.toLp 2 (fun i => (c i : ℝ)) ∈ gridCell c S := fun i => by simp
  exact ⟨_, hc, mem_biUnion hq (hsub hc)⟩

/-- A permutation of the coordinates putting the directions of a cell first. -/
theorem exists_perm_lt_card (S : Finset (Fin 3)) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ i, (σ i : ℕ) < S.card ↔ i ∈ S := by
  revert S
  decide

/-- Where the coordinate `a` of the middle of a handle of half-width `r` sends `t`. -/
def squash (a r : ℝ) (t : ℝ) : ℝ := a + r * (2 / π * arctan t)

theorem abs_squash_sub_lt {a r : ℝ} (hr : 0 < r) (t : ℝ) : |squash a r t - a| < r := by
  rw [squash, add_sub_cancel_left, abs_mul, abs_of_pos hr]
  refine mul_lt_of_lt_one_right hr ?_
  rw [abs_lt]
  have h1 := arctan_lt_pi_div_two t
  have h2 := neg_pi_div_two_lt_arctan t
  constructor
  · rw [show (-1 : ℝ) = 2 / π * -(π / 2) by field_simp]
    exact mul_lt_mul_of_pos_left h2 (by positivity)
  · rw [show (1 : ℝ) = 2 / π * (π / 2) by field_simp]
    exact mul_lt_mul_of_pos_left h1 (by positivity)

/-- The inverse of `squash` on the interval it fills. -/
def unsquash (a r : ℝ) (s : ℝ) : ℝ := tan (π / 2 * ((s - a) / r))

theorem unsquash_squash {a r : ℝ} (hr : 0 < r) (t : ℝ) : unsquash a r (squash a r t) = t := by
  rw [unsquash, squash]
  rw [show π / 2 * ((a + r * (2 / π * arctan t) - a) / r) = arctan t by field_simp; ring]
  exact tan_arctan t

theorem angle_mem_Ioo {a r s : ℝ} (hr : 0 < r) (hs : |s - a| < r) :
    π / 2 * ((s - a) / r) ∈ Ioo (-(π / 2)) (π / 2) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hs
  have e : π / 2 * ((s - a) / r) = (π / 2) * (s - a) / r := by ring
  rw [e, mem_Ioo, lt_div_iff₀ hr, div_lt_iff₀ hr]
  constructor <;> nlinarith [pi_pos]

theorem squash_unsquash {a r s : ℝ} (hr : 0 < r) (hs : |s - a| < r) :
    squash a r (unsquash a r s) = s := by
  obtain ⟨h1, h2⟩ := angle_mem_Ioo hr hs
  rw [squash, unsquash, arctan_tan h1 h2]
  field_simp
  ring

theorem contDiffAt_unsquash {a r s : ℝ} (hr : 0 < r) (hs : |s - a| < r) :
    ContDiffAt ℝ ∞ (unsquash a r) s :=
  (contDiffAt_tan.2 (cos_pos_of_mem_Ioo (angle_mem_Ioo hr hs)).ne').comp s
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).div_const r)).contDiffAt

/-- The chart of a handle: the coordinate `σ i` stretched by `l` and squashed to the interval
of radius `r i` about `m i`. -/
def handleChart (σ : Equiv.Perm (Fin 3)) (m r : Fin 3 → ℝ) (l : ℝ) (x : E3) : E3 :=
  WithLp.toLp 2 fun i => squash (m i) (r i) (l * x (σ i))

theorem handleChart_mem {σ : Equiv.Perm (Fin 3)} {m r : Fin 3 → ℝ} {l : ℝ} (hr : ∀ i, 0 < r i)
    (x : E3) (i : Fin 3) : |handleChart σ m r l x i - m i| < r i :=
  abs_squash_sub_lt (hr i) _

/-- The inverse of the chart of a handle on the box it fills. -/
def handleChartInv (σ : Equiv.Perm (Fin 3)) (m r : Fin 3 → ℝ) (l : ℝ) (y : E3) : E3 :=
  WithLp.toLp 2 fun j => unsquash (m (σ.symm j)) (r (σ.symm j)) (y (σ.symm j)) / l

theorem handleChart_handleChartInv {σ : Equiv.Perm (Fin 3)} {m r : Fin 3 → ℝ} {l : ℝ}
    (hr : ∀ i, 0 < r i) (hl : 0 < l) {y : E3} (hy : ∀ i, |y i - m i| < r i) :
    handleChart σ m r l (handleChartInv σ m r l y) = y := by
  ext i
  simp [handleChart, handleChartInv, mul_div_cancel₀ _ hl.ne', squash_unsquash (hr _) (hy i)]

theorem contDiff_handleChart (σ : Equiv.Perm (Fin 3)) (m r : Fin 3 → ℝ) (l : ℝ) :
    ContDiff ℝ ∞ (handleChart σ m r l) :=
  contDiff_euclidean.2 fun i => by
    have h : ContDiff ℝ ∞ fun x : E3 => l * x (σ i) :=
      contDiff_const.mul (EuclideanSpace.proj (σ i) : E3 →L[ℝ] ℝ).contDiff
    exact contDiff_const.add (contDiff_const.mul (contDiff_const.mul (contDiff_arctan.comp h)))

theorem contDiffOn_handleChartInv (σ : Equiv.Perm (Fin 3)) {m r : Fin 3 → ℝ} {l : ℝ}
    (hr : ∀ i, 0 < r i) :
    ContDiffOn ℝ ∞ (handleChartInv σ m r l) {y | ∀ i, |y i - m i| < r i} := fun y hy =>
  (contDiffAt_euclidean.2 fun j => (ContDiffAt.comp (g := unsquash (m (σ.symm j)) (r (σ.symm j))) y
    (contDiffAt_unsquash (hr _) (hy _))
    (EuclideanSpace.proj (σ.symm j) : E3 →L[ℝ] ℝ).contDiff.contDiffAt).div_const l).contDiffWithinAt

/-- The chart of a handle as a diffeomorphism onto its box. -/
theorem exists_partialDiffeomorph_handleChart (σ : Equiv.Perm (Fin 3)) {m r : Fin 3 → ℝ} {l : ℝ}
    (hr : ∀ i, 0 < r i) (hl : 0 < l) :
    ∃ Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
      ⇑Φ.toPartialEquiv = handleChart σ m r l ∧ Φ.source = univ :=
  ⟨{ toFun := handleChart σ m r l
     invFun := handleChartInv σ m r l
     source := univ
     target := {y | ∀ i, |y i - m i| < r i}
     map_source' := fun x _ => handleChart_mem hr x
     map_target' := fun _ _ => mem_univ _
     left_inv' := fun x _ => by
       ext j
       simp [handleChart, handleChartInv, unsquash_squash (hr _), hl.ne']
     right_inv' := fun y hy => handleChart_handleChartInv hr hl hy
     open_source := isOpen_univ
     open_target := by
       simp only [ofPred_forall]
       exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
     contMDiffOn_toFun := (contDiff_handleChart σ m r l).contMDiff.contMDiffOn
     contMDiffOn_invFun := (contDiffOn_handleChartInv σ hr).contMDiffOn }, rfl, rfl⟩

theorem isOpenEmbedding_handleChart (σ : Equiv.Perm (Fin 3)) {m r : Fin 3 → ℝ} {l : ℝ}
    (hr : ∀ i, 0 < r i) (hl : 0 < l) :
    IsOpenEmbedding (handleChart σ m r l) ∧
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (handleChart σ m r l) := by
  obtain ⟨Φ, hΦ, hs⟩ := exists_partialDiffeomorph_handleChart σ (m := m) hr hl
  exact ⟨hΦ ▸ Φ.toOpenPartialHomeomorph.isOpenEmbedding hs,
    fun x => ⟨Φ, hs ▸ mem_univ x, fun y _ => (congrFun hΦ y).symm⟩⟩

/-- A cell with an open set about its boundary and one about itself is the core of a handle whose
end lies in the first and which lies in the second. -/
theorem exists_handle_of_gridCell {Ω U : Set E3} (hΩ : IsOpen Ω) (hU : IsOpen U)
    (hbd : gridCell c S \ gridBox c S ⊆ Ω) (hcU : gridCell c S ⊆ U) :
    ∃ φ : E3 → E3, IsOpenEmbedding φ ∧ IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ ∧
      range φ ⊆ gridBox c S ∩ U ∧ φ '' handleEnd S.card ⊆ Ω ∧
      gridCell c S ∩ gridBox c S ⊆ φ '' handleCore S.card := by
  obtain ⟨δ, hδ, hδΩ⟩ := ((isCompact_gridCell c S).diff (isOpen_gridBox c S))
    |>.exists_thickening_subset_open hΩ hbd
  obtain ⟨δ', hδ', hδU⟩ := (isCompact_gridCell c S).exists_thickening_subset_open hU hcU
  -- `e` bounds the distance to the boundary of each coordinate
  obtain ⟨e, he, heδ, heδ', he2⟩ : ∃ e > 0, 2 * e < δ ∧ 2 * e < δ' ∧ e < 1 / 2 :=
    ⟨min (min (δ / 3) (δ' / 3)) (1 / 4), by positivity,
      by linarith [min_le_left (δ / 3) (δ' / 3), min_le_left (min (δ / 3) (δ' / 3)) (1 / 4)],
      by linarith [min_le_right (δ / 3) (δ' / 3), min_le_left (min (δ / 3) (δ' / 3)) (1 / 4)],
      by linarith [min_le_right (min (δ / 3) (δ' / 3)) (1 / 4)]⟩
  let l : ℝ := tan (π / 2 * (1 - 2 * e))
  have hang : π / 2 * (1 - 2 * e) ∈ Ioo (0 : ℝ) (π / 2) := by
    constructor <;> nlinarith [pi_pos]
  have hl : 0 < l := tan_pos_of_pos_of_lt_pi_div_two hang.1 hang.2
  have harc : arctan l = π / 2 * (1 - 2 * e) := arctan_tan (by linarith [hang.1, pi_pos]) hang.2
  obtain ⟨σ, hσ⟩ := exists_perm_lt_card S
  let m : Fin 3 → ℝ := fun i => if i ∈ S then c i + 1 / 2 else c i
  let r : Fin 3 → ℝ := fun i => if i ∈ S then 1 / 2 else e
  have hr : ∀ i, 0 < r i := fun i => by simp only [r]; split_ifs <;> linarith
  let φ := handleChart σ m r l
  have hφT : ∀ x i, |φ x i - m i| < r i := fun x => handleChart_mem hr x
  have hopen := isOpenEmbedding_handleChart σ (m := m) hr hl
  have hclose : ∀ {w z : E3}, (∀ i, |w i - z i| ≤ e) → dist w z ≤ 2 * e := by
    intro w z h
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity),
      Fin.sum_univ_three]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    nlinarith [h 0, h 1, h 2, abs_le.1 (h 0), abs_le.1 (h 1), abs_le.1 (h 2)]
  have hbox : ∀ {i} x, i ∈ S → φ x i ∈ Ioo (c i : ℝ) (c i + 1) := by
    intro i x hi
    have := hφT x i
    simp only [m, r, if_pos hi, abs_lt] at this
    constructor <;> linarith
  refine ⟨φ, hopen.1, hopen.2, ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    refine ⟨fun i => ⟨hbox x, fun hi => ?_⟩, hδU (Metric.mem_thickening_iff.2 ?_)⟩
    · have := hφT x i
      simp only [m, r, if_neg hi] at this
      linarith
    · refine ⟨WithLp.toLp 2 fun i => if i ∈ S then φ x i else c i,
        fun i => ⟨fun hi => ?_, fun hi => ?_⟩,
        (hclose fun i => ?_).trans_lt heδ'⟩
      · simpa [hi] using Ioo_subset_Icc_self (hbox x hi)
      · simp [hi]
      · by_cases hi : i ∈ S
        · simp [hi, he.le]
        · have := hφT x i
          simp only [m, r, if_neg hi] at this
          simpa [hi] using this.le
  · rintro _ ⟨x, ⟨j, hj, hxj⟩, rfl⟩
    -- the direction whose coordinate is near an end of the cell
    set i₀ := σ.symm j
    have hi₀ : i₀ ∈ S := (hσ i₀).1 (by simpa [i₀] using hj)
    have hsq : φ x i₀ = squash (c i₀ + 1 / 2) (1 / 2) (l * x j) := by
      simp [φ, handleChart, m, r, hi₀, i₀]
    obtain ⟨v, hv, hvd⟩ : ∃ v, (v = (c i₀ : ℝ) ∨ v = c i₀ + 1) ∧ |φ x i₀ - v| ≤ e := by
      rcases le_or_gt 0 (x j) with h | h
      · refine ⟨c i₀ + 1, .inr rfl, ?_⟩
        rw [abs_of_nonneg h] at hxj
        have h1 : arctan l ≤ arctan (l * x j) :=
          arctan_mono (le_mul_of_one_le_right hl.le hxj)
        rw [harc] at h1
        have h2 := hbox x hi₀
        rw [abs_le]
        refine ⟨?_, by linarith [h2.2]⟩
        rw [hsq, squash]
        have h3 : 2 / π * (π / 2 * (1 - 2 * e)) ≤ 2 / π * arctan (l * x j) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        rw [show 2 / π * (π / 2 * (1 - 2 * e)) = 1 - 2 * e by field_simp] at h3
        linarith
      · refine ⟨c i₀, .inl rfl, ?_⟩
        rw [abs_of_neg h] at hxj
        have h1 : arctan (l * x j) ≤ arctan (-l) := arctan_mono (by nlinarith)
        rw [arctan_neg, harc] at h1
        have h2 := hbox x hi₀
        rw [abs_le]
        refine ⟨by linarith [h2.1], ?_⟩
        rw [hsq, squash]
        have h3 : 2 / π * arctan (l * x j) ≤ 2 / π * -(π / 2 * (1 - 2 * e)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        rw [show 2 / π * -(π / 2 * (1 - 2 * e)) = -(1 - 2 * e) by field_simp] at h3
        linarith
    refine hδΩ (Metric.mem_thickening_iff.2
      ⟨WithLp.toLp 2 fun i => if i = i₀ then v else if i ∈ S then φ x i else c i, ⟨?_, ?_⟩,
        (hclose fun i => ?_).trans_lt heδ⟩)
    · intro i
      rcases eq_or_ne i i₀ with rfl | hii
      · refine ⟨fun _ => ?_, fun h => absurd hi₀ h⟩
        rcases hv with rfl | rfl <;> simp
      · refine ⟨fun hi => ?_, fun hi => by simp [hii, hi]⟩
        simpa [hii, hi] using Ioo_subset_Icc_self (hbox x hi)
    · intro hmem
      have := (hmem i₀).1 hi₀
      simp only [if_pos] at this
      rcases hv with rfl | rfl
      · exact this.1.false
      · exact this.2.false
    · rcases eq_or_ne i i₀ with rfl | hii
      · simpa using hvd
      · by_cases hi : i ∈ S
        · simp [hii, hi, he.le]
        · have := hφT x i
          simp only [m, r, if_neg hi] at this
          simpa [hii, hi] using this.le
  · rintro y ⟨hy, hyb⟩
    have hyT : ∀ i, |y i - m i| < r i := fun i => by
      by_cases hi : i ∈ S
      · obtain ⟨h1, h2⟩ := (hyb i).1 hi
        simp only [m, r, if_pos hi, abs_lt]
        constructor <;> linarith
      · simp [m, r, hi, (hy i).2 hi, he]
    refine ⟨handleChartInv σ m r l y, fun j hj => ?_, handleChart_handleChartInv hr hl hyT⟩
    have hi : σ.symm j ∉ S := fun h => by
      have := (hσ _).2 h
      rw [σ.apply_symm_apply] at this
      omega
    simp [handleChartInv, unsquash, m, r, hi, (hy _).2 hi]

end Canon.Smoothing

end
