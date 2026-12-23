import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Examples.Plane
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Grids of straight lines in the plane

`grid n b` has as alpha curves the horizontal and as beta curves the vertical lines at the
integers `0, …, n - 1`, and a base point in the middle of each of the boxes `b i`.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology

namespace Canon.Floer.Heegaard.Examples

variable {n k : ℕ}

/-- The `i`-th line is at the integer `i`. -/
abbrev line (i : Fin n) : ℝ := ((i : ℕ) : ℝ)

/-- The increasing homeomorphism of `(i - 1, i + 1)` onto the line, zero at `i`. -/
noncomputable def lineChart (i : ℕ) : OpenPartialHomeomorph ℝ ℝ where
  toFun t := Real.tan (Real.pi / 2 * (t - i))
  invFun s := i + 2 / Real.pi * Real.arctan s
  source := Ioo ((i : ℝ) - 1) (i + 1)
  target := univ
  map_source' _ _ := trivial
  map_target' s _ := by
    have h1 := Real.neg_pi_div_two_lt_arctan s
    have h2 := Real.arctan_lt_pi_div_two s
    have hp := Real.pi_pos
    have e : ∀ x : ℝ, 2 / Real.pi * (Real.pi / 2 * x) = x := fun x => by field_simp
    constructor
    · have := mul_lt_mul_of_pos_left h1 (show (0 : ℝ) < 2 / Real.pi by positivity)
      rw [show -(Real.pi / 2) = Real.pi / 2 * -1 by ring, e] at this
      linarith
    · have := mul_lt_mul_of_pos_left h2 (show (0 : ℝ) < 2 / Real.pi by positivity)
      rw [show Real.pi / 2 = Real.pi / 2 * 1 by ring, e] at this
      linarith
  left_inv' t ht := by
    have hp := Real.pi_pos
    rw [Real.arctan_tan (by nlinarith [ht.1]) (by nlinarith [ht.2])]
    field_simp
    ring
  right_inv' s _ := by
    have : Real.pi / 2 * ((i : ℝ) + 2 / Real.pi * Real.arctan s - i) = Real.arctan s := by
      field_simp
      ring
    rw [this, Real.tan_arctan]
  open_source := isOpen_Ioo
  open_target := isOpen_univ
  continuousOn_toFun := Real.continuousOn_tan_Ioo.comp (by fun_prop) fun t ht => by
    have hp := Real.pi_pos
    constructor <;> nlinarith [ht.1, ht.2]
  continuousOn_invFun :=
    (continuous_const.add (continuous_const.mul Real.continuous_arctan)).continuousOn

theorem lineChart_apply (i : ℕ) (t : ℝ) :
    lineChart i t = Real.tan (Real.pi / 2 * (t - i)) := rfl

theorem lineChart_symm_apply (i : ℕ) (s : ℝ) :
    (lineChart i).symm s = i + 2 / Real.pi * Real.arctan s := rfl

theorem mem_source_lineChart {i : ℕ} {t : ℝ} :
    t ∈ (lineChart i).source ↔ (i : ℝ) - 1 < t ∧ t < i + 1 := Iff.rfl

theorem cos_ne_zero_of_mem {i : ℕ} {t : ℝ} (ht : t ∈ (lineChart i).source) :
    0 < Real.cos (Real.pi / 2 * (t - i)) := by
  have hp := Real.pi_pos
  rw [mem_source_lineChart] at ht
  exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩

theorem hasDerivAt_lineChart {i : ℕ} {t : ℝ} (ht : t ∈ (lineChart i).source) :
    ∃ a, 0 < a ∧ HasDerivAt (lineChart i) a t := by
  refine ⟨1 / Real.cos (Real.pi / 2 * (t - i)) ^ 2 * (Real.pi / 2 * 1),
    by have := cos_ne_zero_of_mem ht; have := Real.pi_pos; positivity, ?_⟩
  have h : HasDerivAt (fun x : ℝ => Real.pi / 2 * (x - i)) (Real.pi / 2 * 1) t :=
    ((hasDerivAt_id t).sub_const _).const_mul _
  exact ((Real.hasDerivAt_tan (cos_ne_zero_of_mem ht).ne').comp t h :)

theorem contDiffOn_lineChart (i : ℕ) : ContDiffOn ℝ ∞ (lineChart i) (lineChart i).source :=
  fun t ht => by
    have h : ContDiffAt ℝ ∞ (fun x : ℝ => Real.pi / 2 * (x - i)) t := by fun_prop
    exact (((Real.contDiffAt_tan.2 (cos_ne_zero_of_mem ht).ne').comp t h).contDiffWithinAt :)

theorem contDiffOn_lineChart_symm (i : ℕ) :
    ContDiffOn ℝ ∞ (lineChart i).symm (lineChart i).target :=
  (contDiff_const.add (contDiff_const.mul Real.contDiff_arctan)).contDiffOn

theorem lineChart_eq_zero_iff {i : ℕ} {t : ℝ} (ht : t ∈ (lineChart i).source) :
    lineChart i t = 0 ↔ t = i := by
  constructor
  · intro h
    rw [← (lineChart i).left_inv ht, h]
    simp [lineChart_symm_apply]
  · rintro rfl
    simp [lineChart_apply]

theorem eq_of_line_mem_source {i : ℕ} {j : Fin n} (h : line j ∈ (lineChart i).source) :
    (j : ℕ) = i := by
  rw [mem_source_lineChart] at h
  have h1 : (i : ℝ) < (j : ℕ) + 1 := by linarith [h.1]
  have h2 : ((j : ℕ) : ℝ) < (i : ℝ) + 1 := h.2
  norm_cast at h1 h2
  omega

/-- The interval between lines in which `t` lies: the number of lines before it. -/
noncomputable def interval (n : ℕ) (t : ℝ) : Fin (n + 1) :=
  ⟨(Finset.univ.filter fun i : Fin n => line i < t).card,
    Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp))⟩

theorem interval_eq_of_iff {t t' : ℝ} (h : ∀ i : Fin n, line i < t ↔ line i < t') :
    interval n t = interval n t' :=
  Fin.ext (congrArg Finset.card (Finset.filter_congr (s := Finset.univ) fun i _ => h i) :)

theorem interval_eq {t : ℝ} {a : Fin (n + 1)}
    (h : ∀ i : Fin n, line i < t ↔ (i : ℕ) < (a : ℕ)) : interval n t = a := by
  refine Fin.ext ?_
  have he : (Finset.univ.filter fun i : Fin n => line i < t) =
      Finset.univ.filter fun i : Fin n => (i : ℕ) < (a : ℕ) :=
    Finset.filter_congr fun i _ => h i
  simp only [interval, he]
  rw [Fin.card_filter_val_lt]
  have := a.isLt
  omega

theorem line_lt_iff {t : ℝ} (i : Fin n) : line i < t ↔ (i : ℕ) < (interval n t : ℕ) := by
  constructor
  · intro h
    have : (Finset.univ.filter fun j : Fin n => (j : ℕ) < i + 1).card ≤
        (Finset.univ.filter fun j : Fin n => line j < t).card :=
      Finset.card_le_card fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact lt_of_le_of_lt (Nat.cast_le.2 (Nat.lt_succ_iff.1 hj)) h
    rw [Fin.card_filter_val_lt] at this
    have := i.isLt
    simp only [interval]
    omega
  · intro h
    by_contra hni
    have : (Finset.univ.filter fun j : Fin n => line j < t).card ≤
        (Finset.univ.filter fun j : Fin n => (j : ℕ) < i).card :=
      Finset.card_le_card fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        by_contra hji
        exact hni (lt_of_le_of_lt (Nat.cast_le.2 (not_lt.1 hji)) hj)
    rw [Fin.card_filter_val_lt] at this
    simp only [interval] at h
    omega

/-- A real number in each interval between lines. -/
noncomputable def middle (a : Fin (n + 1)) : ℝ := ((a : ℕ) : ℝ) - 1 / 2

theorem middle_ne_line (a : Fin (n + 1)) (i : Fin n) : middle a ≠ line i := by
  intro h
  rw [middle, sub_eq_iff_eq_add] at h
  have : (2 * (a : ℕ) : ℝ) = (2 * (i : ℕ) + 1 : ℕ) := by push_cast; linarith
  norm_cast at this
  omega

theorem line_lt_middle_iff (a : Fin (n + 1)) (i : Fin n) : line i < middle a ↔ (i : ℕ) < a := by
  rw [middle]
  constructor
  · intro h
    have : ((i : ℕ) : ℝ) < (a : ℕ) := by linarith
    exact_mod_cast this
  · intro h
    have : ((i : ℕ) : ℝ) + 1 ≤ (a : ℕ) := by exact_mod_cast h
    linarith

theorem interval_middle (a : Fin (n + 1)) : interval n (middle a) = a :=
  interval_eq fun i => line_lt_middle_iff a i

/-- The centre of a box. -/
noncomputable def centre (a : Fin (n + 1) × Fin (n + 1)) : E2 := !₂[middle a.1, middle a.2]

/-- Horizontal and vertical lines at `0, …, n - 1`, with base points in the boxes `b i`. -/
noncomputable def grid (n : ℕ) (b : Fin k → Fin (n + 1) × Fin (n + 1)) : CurveSystem E2 n k :=
  ⟨fun i => {v | v 1 = line i}, fun i => {v | v 0 = line i}, fun i => centre (b i)⟩

variable {b : Fin k → Fin (n + 1) × Fin (n + 1)}

theorem mem_alphaUnion {v : E2} : v ∈ (grid n b).alphaUnion ↔ ∃ i : Fin n, v 1 = line i := by
  simp [CurveSystem.alphaUnion, grid]

theorem mem_betaUnion {v : E2} : v ∈ (grid n b).betaUnion ↔ ∃ i : Fin n, v 0 = line i := by
  simp [CurveSystem.betaUnion, grid]

theorem mem_complement {v : E2} :
    v ∈ (grid n b).complement ↔ (∀ i : Fin n, v 0 ≠ line i) ∧ ∀ i : Fin n, v 1 ≠ line i := by
  simp only [CurveSystem.complement, mem_compl_iff, mem_union, mem_alphaUnion, mem_betaUnion,
    not_or, not_exists]
  exact and_comm

theorem centre_mem_complement (a : Fin (n + 1) × Fin (n + 1)) :
    centre a ∈ (grid n b).complement :=
  mem_complement.2 ⟨fun i => by simpa [centre] using middle_ne_line a.1 i,
    fun i => by simpa [centre] using middle_ne_line a.2 i⟩

/-- The region of a box. -/
noncomputable def box (a : Fin (n + 1) × Fin (n + 1)) : (grid n b).Region :=
  ConnectedComponents.mk ⟨centre a, centre_mem_complement a⟩

/-- The box of a point. -/
noncomputable def boxOf (v : E2) : Fin (n + 1) × Fin (n + 1) :=
  (interval n (v 0), interval n (v 1))

theorem boxOf_centre (a : Fin (n + 1) × Fin (n + 1)) : boxOf (centre a) = a := by
  simp [boxOf, centre, interval_middle]

theorem mk_eq_box (u : (grid n b).complement) :
    ConnectedComponents.mk u = box (boxOf (u : E2)) := by
  rw [box, ConnectedComponents.coe_eq_coe']
  change u ∈ connectedComponent (⟨centre (boxOf (n := n) (u : E2)), _⟩ : (grid n b).complement)
  obtain ⟨h0, h1⟩ := mem_complement.1 u.2
  have hseg : segment ℝ (u : E2) (centre (boxOf (n := n) (u : E2))) ⊆ (grid n b).complement := by
    intro v hv
    obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hv
    have hne : ∀ (t : ℝ) (i : Fin n), t ≠ line i →
        p * t + q * middle (interval n t) ≠ line i := by
      intro t i ht
      rcases lt_or_gt_of_ne ht with hti | hti
      · have : middle (interval n t) < line i := by
          refine lt_of_le_of_ne (not_lt.1 fun h => ?_) (middle_ne_line _ i)
          exact absurd ((line_lt_iff i).2 ((line_lt_middle_iff _ i).1 h)) hti.not_gt
        have hlt : max t (middle (interval n t)) < line i := max_lt hti this
        have := mul_le_mul_of_nonneg_left (le_max_left t (middle (interval n t))) hp
        have := mul_le_mul_of_nonneg_left (le_max_right t (middle (interval n t))) hq
        refine ne_of_lt ?_
        calc p * t + q * middle (interval n t)
            ≤ (p + q) * max t (middle (interval n t)) := by nlinarith
          _ < line i := by rw [hpq, one_mul]; exact hlt
      · have : line i < middle (interval n t) :=
          (line_lt_middle_iff _ i).2 ((line_lt_iff i).1 hti)
        have hlt : line i < min t (middle (interval n t)) := lt_min hti this
        have := mul_le_mul_of_nonneg_left (min_le_left t (middle (interval n t))) hp
        have := mul_le_mul_of_nonneg_left (min_le_right t (middle (interval n t))) hq
        refine ne_of_gt ?_
        calc line i < min t (middle (interval n t)) := hlt
          _ = (p + q) * min t (middle (interval n t)) := by rw [hpq, one_mul]
          _ ≤ _ := by nlinarith
    refine mem_complement.2 ⟨fun i => ?_, fun i => ?_⟩
    · simpa [centre, boxOf] using hne _ i (h0 i)
    · simpa [centre, boxOf] using hne _ i (h1 i)
  have hs : IsPreconnected (Subtype.val ⁻¹' segment ℝ (u : E2) (centre (boxOf (n := n) (u : E2))) :
      Set (grid n b).complement) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_self_of_subset_right hseg]
    exact (convex_segment _ _).isPreconnected
  exact hs.subset_connectedComponent (right_mem_segment ℝ (u : E2) _)
    (left_mem_segment ℝ (u : E2) _)

theorem continuous_boxOf : Continuous fun u : (grid n b).complement => boxOf (n := n) (u : E2) := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun u => ?_)
  obtain ⟨h0, h1⟩ := mem_complement.1 u.2
  have hev : ∀ (j : Fin 2) (i : Fin n), (u : E2) j ≠ line i → ∀ᶠ v : (grid n b).complement in 𝓝 u,
      (line i < (v : E2) j ↔ line i < (u : E2) j) := by
    intro j i h
    have hc : Continuous fun v : (grid n b).complement => (v : E2) j :=
      (PiLp.continuous_apply 2 _ j).comp continuous_subtype_val
    rcases lt_or_gt_of_ne h with h | h
    · filter_upwards [(hc.tendsto u).eventually (eventually_lt_nhds h)] with v hv
      exact iff_of_false hv.not_gt h.not_gt
    · filter_upwards [(hc.tendsto u).eventually (eventually_gt_nhds h)] with v hv
      exact iff_of_true hv h
  filter_upwards [eventually_all.2 fun i => hev 0 i (h0 i),
    eventually_all.2 fun i => hev 1 i (h1 i)] with v hv0 hv1
  exact Prod.ext (interval_eq_of_iff hv0) (interval_eq_of_iff hv1)

theorem box_injective : Injective (box (b := b) (n := n)) := by
  intro a a' h
  have h' := congrArg (continuous_boxOf (b := b)).connectedComponentsLift h
  simpa [box, boxOf_centre] using h'

theorem box_surjective : Surjective (box (b := b) (n := n)) := fun R => by
  obtain ⟨u, rfl⟩ := ConnectedComponents.surjective_coe R
  exact ⟨_, (mk_eq_box u).symm⟩

theorem mult_eq (φ : (grid n b).Chain) {v : E2} (hv : v ∈ (grid n b).complement) :
    (grid n b).mult φ v = φ (box (boxOf v)) := by
  rw [CurveSystem.mult, dif_pos hv]
  exact congrArg φ (mk_eq_box ⟨v, hv⟩)

/-- The crossing of the `j`-th vertical and the `i`-th horizontal line. -/
abbrev corner (j i : Fin n) : E2 := !₂[line j, line i]

theorem mem_crossings {v : E2} : v ∈ (grid n b).crossings ↔ ∃ j i : Fin n, v = corner j i := by
  simp only [CurveSystem.crossings, mem_inter_iff, mem_alphaUnion, mem_betaUnion]
  constructor
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    exact ⟨j, i, by ext t; fin_cases t <;> simp [hi, hj]⟩
  · rintro ⟨j, i, rfl⟩
    exact ⟨⟨i, by simp⟩, ⟨j, by simp⟩⟩

/-- The crossing chart at a corner. -/
noncomputable def cornerChart (j i : Fin n) : (grid n b).CrossingChart plane (corner j i) :=
  ⟨boxChart (lineChart (j : ℕ)) (lineChart (i : ℕ)),
    isPositiveChart_boxChart (contDiffOn_lineChart _) (contDiffOn_lineChart _)
      (contDiffOn_lineChart_symm _) (contDiffOn_lineChart_symm _)
      (fun _ h => hasDerivAt_lineChart h) (fun _ h => hasDerivAt_lineChart h),
    ⟨by simp [mem_source_lineChart, line], by simp [mem_source_lineChart, line]⟩,
    by ext t; fin_cases t <;> simp [boxChart_apply, lineChart_apply, line],
    Set.eq_univ_of_forall fun v => ⟨trivial, trivial⟩,
    fun z hz => by
      simp only [mem_alphaUnion, boxChart_apply]
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [lineChart_eq_zero_iff hz.2]
      refine ⟨fun ⟨l, hl⟩ => ?_, fun h => ⟨i, h⟩⟩
      have := eq_of_line_mem_source (show line l ∈ _ from hl ▸ hz.2)
      rw [hl, line, this],
    fun z hz => by
      simp only [mem_betaUnion, boxChart_apply]
      simp only [Matrix.cons_val_zero]
      rw [lineChart_eq_zero_iff hz.1]
      refine ⟨fun ⟨l, hl⟩ => ?_, fun h => ⟨j, h⟩⟩
      have := eq_of_line_mem_source (show line l ∈ _ from hl ▸ hz.1)
      rw [hl, line, this]⟩

theorem interval_symm_pos (i : Fin n) {s : ℝ} (hs : 0 < s) :
    interval n ((lineChart (i : ℕ)).symm s) = i.succ := by
  refine interval_eq fun l => ?_
  have hm := (lineChart (i : ℕ)).map_target (mem_univ s)
  rw [mem_source_lineChart] at hm
  have hgt : ((i : ℕ) : ℝ) < (lineChart (i : ℕ)).symm s := by
    have : 0 < Real.arctan s := Real.arctan_pos.2 hs
    have hp := Real.pi_pos
    rw [lineChart_symm_apply, lt_add_iff_pos_right]
    positivity
  rw [Fin.val_succ]
  constructor
  · intro h
    have : ((l : ℕ) : ℝ) < ((i : ℕ) + 1 : ℕ) := by push_cast; exact h.trans hm.2
    exact_mod_cast this
  · intro h
    exact lt_of_le_of_lt (Nat.cast_le.2 (Nat.lt_succ_iff.1 h)) hgt

theorem interval_symm_neg (i : Fin n) {s : ℝ} (hs : s < 0) :
    interval n ((lineChart (i : ℕ)).symm s) = i.castSucc := by
  refine interval_eq fun l => ?_
  have hm := (lineChart (i : ℕ)).map_target (mem_univ s)
  rw [mem_source_lineChart] at hm
  have hlt : (lineChart (i : ℕ)).symm s < ((i : ℕ) : ℝ) := by
    have : Real.arctan s < 0 := Real.arctan_lt_zero.2 hs
    have hp := Real.pi_pos
    rw [lineChart_symm_apply, add_lt_iff_neg_left]
    exact mul_neg_of_pos_of_neg (by positivity) this
  rw [Fin.val_castSucc]
  constructor
  · intro h
    exact_mod_cast h.trans hlt
  · intro h
    have : ((l : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
    linarith [hm.1]

theorem quadrantMult_cornerChart (j i : Fin n) (φ : (grid n b).Chain) :
    ∀ q, (grid n b).quadrantMult plane (cornerChart j i) φ q =
      φ (box ((![j.succ, j.castSucc, j.castSucc, j.succ] q),
        (![i.succ, i.succ, i.castSucc, i.castSucc] q))) := by
  intro q
  have hne := CurveSystem.CrossingChart.symm_mem_complement (cornerChart (b := b) j i)
    (v := CurveSystem.quadrant q) (by fin_cases q <;> simp [CurveSystem.quadrant])
    (by fin_cases q <;> simp [CurveSystem.quadrant])
  rw [CurveSystem.quadrantMult, mult_eq φ hne]
  congr 2
  fin_cases q <;>
    simp [boxOf, cornerChart, boxChart_symm_apply, CurveSystem.CrossingChart.chart,
      CurveSystem.quadrant,
      interval_symm_pos, interval_symm_neg]

theorem alphaVertexBoundary_corner (j i : Fin n) (φ : (grid n b).Chain) :
    (grid n b).alphaVertexBoundary plane φ (corner j i) =
      -φ (box (j.succ, i.succ)) + φ (box (j.castSucc, i.succ)) -
        φ (box (j.castSucc, i.castSucc)) + φ (box (j.succ, i.castSucc)) := by
  rw [CurveSystem.alphaVertexBoundary_eq (cornerChart j i)]
  simp [quadrantMult_cornerChart]

theorem cornerSum_corner (j i : Fin n) (φ : (grid n b).Chain) :
    (grid n b).cornerSum plane φ (corner j i) =
      φ (box (j.succ, i.succ)) + φ (box (j.castSucc, i.succ)) +
        φ (box (j.castSucc, i.castSucc)) + φ (box (j.succ, i.castSucc)) := by
  rw [CurveSystem.cornerSum_eq (cornerChart j i)]
  simp [quadrantMult_cornerChart, Fin.sum_univ_four]

theorem corner_injective {j i j' i' : Fin n} (h : corner j i = corner j' i') : j = j' ∧ i = i' :=
  ⟨Fin.ext (by simpa [line] using congrArg (fun v : E2 => v 0) h),
    Fin.ext (by simpa [line] using congrArg (fun v : E2 => v 1) h)⟩

/-- The horizontal and vertical lines are transverse. -/
theorem isTransverse : (grid n b).IsTransverse plane := fun p hp => by
  obtain ⟨j, i, rfl⟩ := mem_crossings.1 hp
  exact ⟨cornerChart j i⟩

theorem mem_regionSet {v : E2} {a : Fin (n + 1) × Fin (n + 1)} :
    v ∈ (grid n b).regionSet (box a) ↔ v ∈ (grid n b).complement ∧ boxOf v = a := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u.2, box_injective ((mk_eq_box u).symm.trans hu)⟩
  · rintro ⟨hv, rfl⟩
    exact ⟨⟨v, hv⟩, mk_eq_box _, rfl⟩

theorem base_mem_regionSet_iff {i : Fin k} {a : Fin (n + 1) × Fin (n + 1)} :
    (grid n b).base i ∈ (grid n b).regionSet (box a) ↔ b i = a := by
  show centre (b i) ∈ _ ↔ _
  simp [mem_regionSet, centre_mem_complement, boxOf_centre]

/-- The closed rectangle with the given ends. -/
def rectangle (p q r s : ℝ) : Set E2 := {v | v 0 ∈ Icc p q ∧ v 1 ∈ Icc r s}

theorem convex_rectangle (p q r s : ℝ) : Convex ℝ (rectangle p q r s) :=
  ((convex_Icc p q).linear_preimage (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0).toLinearMap).inter
    ((convex_Icc r s).linear_preimage (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).toLinearMap)

theorem interior_rectangle (p q r s : ℝ) :
    interior (rectangle p q r s) = {v | v 0 ∈ Ioo p q ∧ v 1 ∈ Ioo r s} := by
  have hpi : rectangle p q r s = PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ) ⁻¹'
      univ.pi ![Icc p q, Icc r s] := by
    ext v
    simp [rectangle, Fin.forall_fin_two]
    rfl
  rw [hpi, ← Homeomorph.preimage_interior, interior_pi_set finite_univ]
  ext v
  simp [Fin.forall_fin_two]
  rfl

theorem exists_homeomorph_rectangle {p q r s : ℝ} (hpq : p < q) (hrs : r < s) :
    closure (interior (rectangle p q r s)) = rectangle p q r s ∧
      ∃ h : E2 ≃ₜ E2, h '' interior (rectangle p q r s) = Metric.ball 0 1 ∧
        h '' rectangle p q r s = Metric.closedBall 0 1 := by
  have hc := convex_rectangle p q r s
  have hne : (interior (rectangle p q r s)).Nonempty := by
    refine ⟨!₂[(p + q) / 2, (r + s) / 2], ?_⟩
    rw [interior_rectangle]
    simp [add_div]
    constructor <;> constructor <;> linarith
  have hcl : IsClosed (rectangle p q r s) :=
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1))
  have hb : Bornology.IsBounded (rectangle p q r s) := by
    refine Metric.isBounded_closedBall (x := (0 : E2))
      (r := |p| + |q| + |r| + |s|).subset fun v hv => ?_
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_iff]
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hv
    refine ⟨by positivity, ?_⟩
    simp only [Real.norm_eq_abs, sq_abs]
    have e0 : |v 0| ≤ |p| + |q| := abs_le.2
      ⟨by linarith [neg_abs_le p, abs_nonneg q], by linarith [le_abs_self q, abs_nonneg p]⟩
    have e1 : |v 1| ≤ |r| + |s| := abs_le.2
      ⟨by linarith [neg_abs_le r, abs_nonneg s], by linarith [le_abs_self s, abs_nonneg r]⟩
    nlinarith [sq_abs (v 0), sq_abs (v 1), abs_nonneg (v 0), abs_nonneg (v 1), abs_nonneg p,
      abs_nonneg q, abs_nonneg r, abs_nonneg s]
  refine ⟨by rw [hc.closure_interior_eq_closure_of_nonempty_interior hne, hcl.closure_eq], ?_⟩
  obtain ⟨h, h1, h2, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hne hb
  exact ⟨h, h1, by rwa [hcl.closure_eq] at h2⟩

theorem mult_base (φ : (grid n b).Chain) (i : Fin k) :
    (grid n b).mult φ ((grid n b).base i) = φ (box (b i)) := by
  show (grid n b).mult φ (centre (b i)) = _
  rw [mult_eq φ (centre_mem_complement _), boxOf_centre]

end Canon.Floer.Heegaard.Examples
