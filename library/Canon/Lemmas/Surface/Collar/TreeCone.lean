/-
The cone over a circle folded along the plane tree of a height.
-/
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue

/-!
# The cone of a plane tree

A height on the circle of length `W` is a continuous periodic nonnegative function with a zero.
It folds the circle into a plane tree with the root at the zeros, by joining two points of one
height with nothing lower between them.  The part of the half plane above the graph is mapped onto
the cone by `(u, s) ↦ (coneX δ u s, s)`, where `coneX δ u s` integrates over the levels below `s`
the middle of the interval round `u` on which the height is larger.  The image meets every level
in the whole line, the translation by the period becomes the shear by `(W * s, 0)`, and two
points go to one exactly when the tree makes them one.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

## Main definitions

* `Surface.Collar.IsHeight`: heights.
* `Surface.Collar.coneX`: the map to the cone.

## Main results

* `Surface.Collar.IsHeight.continuous_coneX`, `Surface.Collar.IsHeight.coneX_eq_iff`,
  `Surface.Collar.IsHeight.exists_coneX_eq`.
-/

noncomputable section

open Set Function MeasureTheory Filter
open scoped Topology Interval

namespace Surface.Collar

/-- A continuous periodic nonnegative function with a zero. -/
structure IsHeight (W : ℝ) (δ : ℝ → ℝ) : Prop where
  /-- The period is positive. -/
  pos : 0 < W
  /-- The function is continuous. -/
  continuous : Continuous δ
  /-- It is periodic. -/
  periodic : Periodic δ W
  /-- It is not negative. -/
  nonneg : ∀ u, 0 ≤ δ u
  /-- It has a zero. -/
  exists_zero : ∃ z, δ z = 0

/-- The first point from `u` to the right which is at most `σ` high. -/
def rightEnd (δ : ℝ → ℝ) (u σ : ℝ) : ℝ :=
  sInf {v | u ≤ v ∧ δ v ≤ σ}

/-- The first point from `u` to the left which is at most `σ` high. -/
def leftEnd (δ : ℝ → ℝ) (u σ : ℝ) : ℝ :=
  -rightEnd (fun v => δ (-v)) (-u) σ

/-- The middle of the interval round `u` which is higher than `σ`; the point itself if that is
empty. -/
def levelMid (δ : ℝ → ℝ) (u σ : ℝ) : ℝ :=
  (leftEnd δ u σ + rightEnd δ u σ) / 2

/-- The first coordinate in the cone of the point `u` at the level `s`. -/
def coneX (δ : ℝ → ℝ) (u s : ℝ) : ℝ :=
  ∫ σ in 0..max s 0, levelMid δ u σ

variable {W : ℝ} {δ : ℝ → ℝ}

theorem rightEnd_le {u v σ : ℝ} (huv : u ≤ v) (hv : δ v ≤ σ) : rightEnd δ u σ ≤ v :=
  csInf_le ⟨u, fun _ hw => hw.1⟩ ⟨huv, hv⟩

theorem le_leftEnd {u v σ : ℝ} (hvu : v ≤ u) (hv : δ v ≤ σ) : v ≤ leftEnd δ u σ :=
  le_neg.1 (rightEnd_le (δ := fun v => δ (-v)) (neg_le_neg hvu) (by rwa [neg_neg]))

namespace IsHeight

theorem reflect (h : IsHeight W δ) : IsHeight W fun v => δ (-v) where
  pos := h.pos
  continuous := h.continuous.comp continuous_neg
  periodic v := by
    show δ (-(v + W)) = δ (-v)
    rw [← h.periodic (-(v + W))]; ring_nf
  nonneg _ := h.nonneg _
  exists_zero := by
    obtain ⟨z, hz⟩ := h.exists_zero
    exact ⟨-z, by rwa [neg_neg]⟩

theorem exists_zero_mem (h : IsHeight W δ) (u : ℝ) : ∃ v ∈ Icc u (u + W), δ v = 0 := by
  obtain ⟨z, hz⟩ := h.exists_zero
  obtain ⟨v, hv, e⟩ := h.periodic.exists_mem_Ico h.pos z u
  exact ⟨v, Ico_subset_Icc_self hv, e ▸ hz⟩

theorem rightEnd_mem (h : IsHeight W δ) (u : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    u ≤ rightEnd δ u σ ∧ δ (rightEnd δ u σ) ≤ σ ∧ rightEnd δ u σ ≤ u + W := by
  obtain ⟨z, hz, hz0⟩ := h.exists_zero_mem u
  have hne : {v | u ≤ v ∧ δ v ≤ σ}.Nonempty := ⟨z, hz.1, hz0.le.trans hσ⟩
  have hcl : IsClosed {v | u ≤ v ∧ δ v ≤ σ} :=
    (isClosed_le continuous_const continuous_id).inter (isClosed_le h.continuous continuous_const)
  obtain ⟨h1, h2⟩ := hcl.csInf_mem hne ⟨u, fun _ hw => hw.1⟩
  exact ⟨h1, h2, (rightEnd_le hz.1 (hz0.le.trans hσ)).trans hz.2⟩

theorem leftEnd_mem (h : IsHeight W δ) (u : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    leftEnd δ u σ ≤ u ∧ δ (leftEnd δ u σ) ≤ σ ∧ u - W ≤ leftEnd δ u σ := by
  obtain ⟨h1, h2, h3⟩ := h.reflect.rightEnd_mem (-u) hσ
  exact ⟨neg_le.1 h1, h2, by rw [leftEnd]; linarith⟩

theorem rightEnd_of_le (h : IsHeight W δ) {u σ : ℝ} (hu : δ u ≤ σ) : rightEnd δ u σ = u :=
  le_antisymm (rightEnd_le le_rfl hu) (h.rightEnd_mem u ((h.nonneg u).trans hu)).1

theorem levelMid_of_le (h : IsHeight W δ) {u σ : ℝ} (hu : δ u ≤ σ) : levelMid δ u σ = u := by
  rw [levelMid, leftEnd, h.reflect.rightEnd_of_le (by rwa [neg_neg]), h.rightEnd_of_le hu]
  ring

theorem rightEnd_mono (h : IsHeight W δ) {u v σ : ℝ} (huv : u ≤ v) (hσ : 0 ≤ σ) :
    rightEnd δ u σ ≤ rightEnd δ v σ :=
  rightEnd_le (huv.trans (h.rightEnd_mem v hσ).1) (h.rightEnd_mem v hσ).2.1

theorem levelMid_mono (h : IsHeight W δ) {u v σ : ℝ} (huv : u ≤ v) (hσ : 0 ≤ σ) :
    levelMid δ u σ ≤ levelMid δ v σ := by
  have := h.reflect.rightEnd_mono (neg_le_neg huv) hσ
  simp only [levelMid, leftEnd]
  linarith [h.rightEnd_mono huv hσ]

theorem rightEnd_congr (h : IsHeight W δ) {u v σ : ℝ} (huv : u ≤ v) (hσ : 0 ≤ σ)
    (hb : ∀ w ∈ Icc u v, σ < δ w) : rightEnd δ u σ = rightEnd δ v σ := by
  refine le_antisymm (h.rightEnd_mono huv hσ) (rightEnd_le ?_ (h.rightEnd_mem u hσ).2.1)
  exact not_lt.1 fun hlt => (h.rightEnd_mem u hσ).2.1.not_gt
    (hb _ ⟨(h.rightEnd_mem u hσ).1, hlt.le⟩)

theorem levelMid_congr (h : IsHeight W δ) {u v σ : ℝ} (hσ : 0 ≤ σ)
    (hb : ∀ w ∈ uIcc u v, σ < δ w) : levelMid δ u σ = levelMid δ v σ := by
  wlog huv : u ≤ v generalizing u v
  · exact (this (by rwa [uIcc_comm]) (le_of_not_ge huv)).symm
  rw [uIcc_of_le huv] at hb
  have := h.reflect.rightEnd_congr (neg_le_neg huv) hσ fun w hw => hb (-w)
    ⟨le_neg.1 hw.2, neg_le.1 hw.1⟩
  simp only [levelMid, leftEnd, this, h.rightEnd_congr huv hσ hb]

theorem rightEnd_add (h : IsHeight W δ) (u : ℝ) (k : ℤ) {σ : ℝ} (hσ : 0 ≤ σ) :
    rightEnd δ (u + k * W) σ = rightEnd δ u σ + k * W := by
  obtain ⟨h1, h2, -⟩ := h.rightEnd_mem u hσ
  obtain ⟨g1, g2, -⟩ := h.rightEnd_mem (u + k * W) hσ
  refine le_antisymm (rightEnd_le (by linarith) ?_) ?_
  · exact (h.periodic.int_mul k _).le.trans h2
  · have : rightEnd δ u σ ≤ rightEnd δ (u + k * W) σ - k * W :=
      rightEnd_le (by linarith) ((h.periodic.sub_int_mul_eq k).le.trans g2)
    linarith

theorem levelMid_add (h : IsHeight W δ) (u : ℝ) (k : ℤ) {σ : ℝ} (hσ : 0 ≤ σ) :
    levelMid δ (u + k * W) σ = levelMid δ u σ + k * W := by
  have := h.reflect.rightEnd_add (-u) (-k) hσ
  push_cast at this
  rw [levelMid, levelMid, leftEnd, leftEnd, h.rightEnd_add u k hσ,
    show -(u + k * W) = -u + -(k : ℝ) * W by ring, this]
  ring

theorem abs_levelMid_sub_le (h : IsHeight W δ) (u : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    |levelMid δ u σ - u| ≤ W := by
  obtain ⟨h1, -, h3⟩ := h.rightEnd_mem u hσ
  obtain ⟨g1, -, g3⟩ := h.leftEnd_mem u hσ
  rw [abs_le, levelMid]
  constructor <;> linarith [h.pos]

theorem intervalIntegrable_levelMid (h : IsHeight W δ) (u : ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : IntervalIntegrable (levelMid δ u) volume a b := by
  have key : ∀ {δ' : ℝ → ℝ}, IsHeight W δ' → ∀ u',
      IntervalIntegrable (rightEnd δ' u') volume a b := fun h' u' =>
    AntitoneOn.intervalIntegrable fun σ hσ τ _ hle =>
      rightEnd_le (h'.rightEnd_mem u' ((le_min ha hb).trans hσ.1)).1
        ((h'.rightEnd_mem u' ((le_min ha hb).trans hσ.1)).2.1.trans hle)
  exact (((key h.reflect (-u)).neg).add (key h u)).div_const 2

/-- Neighbours share the middle at almost every level. -/
theorem tendsto_levelMid (h : IsHeight W δ) {u σ : ℝ} (hσ : 0 ≤ σ) (hne : σ ≠ δ u) :
    Tendsto (fun v => levelMid δ v σ) (𝓝 u) (𝓝 (levelMid δ u σ)) := by
  rcases hne.lt_or_gt with hlt | hlt
  · obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff.1
      (h.continuous.continuousAt.eventually (lt_mem_nhds hlt))
    refine tendsto_nhds_of_eventually_eq (Metric.eventually_nhds_iff.2 ⟨e, he, fun {v} hv => ?_⟩)
    refine h.levelMid_congr hσ fun w hw => hball (lt_of_le_of_lt ?_ hv)
    rw [Real.dist_eq, Real.dist_eq]
    rw [abs_sub_comm w, abs_sub_comm v]
    exact abs_sub_right_of_mem_uIcc hw
  · refine Tendsto.congr' (EventuallyEq.symm ?_) (by rw [h.levelMid_of_le hlt.le]; exact tendsto_id)
    exact (h.continuous.continuousAt.eventually (gt_mem_nhds hlt)).mono fun v hv =>
      h.levelMid_of_le (le_of_lt hv)

theorem continuous_coneX_left (h : IsHeight W δ) (s : ℝ) :
    Continuous fun u => coneX δ u s := by
  refine continuous_iff_continuousAt.2 fun u => ?_
  have hpos : ∀ {σ}, σ ∈ Ι 0 (max s 0) → 0 ≤ σ := fun hσ => by
    rw [uIoc_of_le (le_max_right s 0)] at hσ; exact hσ.1.le
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => |u| + 1 + W) (.of_forall fun v => ?_) ?_ intervalIntegrable_const ?_
  · exact (h.intervalIntegrable_levelMid v le_rfl (le_max_right s 0)).def'.aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds u one_pos] with v hv
    refine .of_forall fun σ hσ => ?_
    rw [Metric.mem_ball, Real.dist_eq] at hv
    rw [Real.norm_eq_abs]
    have := h.abs_levelMid_sub_le v (hpos hσ)
    calc |levelMid δ v σ| = |levelMid δ v σ - v + (v - u) + u| := by ring_nf
      _ ≤ |levelMid δ v σ - v| + |v - u| + |u| := abs_add_three _ _ _
      _ ≤ |u| + 1 + W := by linarith
  · filter_upwards [compl_mem_ae_iff.2 (measure_singleton (δ u))] with σ hne hσ
    exact h.tendsto_levelMid (hpos hσ) hne

theorem continuous_coneX (h : IsHeight W δ) : Continuous fun p : ℝ × ℝ => coneX δ p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨u, s⟩ => ?_
  have hd : Tendsto (fun p : ℝ × ℝ => coneX δ p.1 p.2 - coneX δ p.1 s) (𝓝 (u, s)) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun p : ℝ × ℝ => (|p.1| + W) * |max p.2 0 - max s 0|)
      (.of_forall fun p => ?_) ?_
    · rw [coneX, coneX, intervalIntegral.integral_interval_sub_left
        (h.intervalIntegrable_levelMid _ le_rfl (le_max_right _ _))
        (h.intervalIntegrable_levelMid _ le_rfl (le_max_right _ _))]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ => ?_
      have hσ0 : 0 ≤ σ := (le_min (le_max_right _ _) (le_max_right _ _)).trans hσ.1.le
      rw [Real.norm_eq_abs]
      have := abs_sub_abs_le_abs_sub (levelMid δ p.1 σ) p.1
      linarith [h.abs_levelMid_sub_le p.1 hσ0]
    · exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
  simpa [ContinuousAt] using
    hd.add (((h.continuous_coneX_left s).comp continuous_fst).tendsto (u, s))

theorem coneX_zero (u : ℝ) : coneX δ u 0 = 0 := by
  simp [coneX]

theorem coneX_add (h : IsHeight W δ) (u : ℝ) (k : ℤ) {s : ℝ} (hs : 0 ≤ s) :
    coneX δ (u + k * W) s = coneX δ u s + k * W * s := by
  rw [coneX, coneX, max_eq_left hs, intervalIntegral.integral_congr
    (g := fun σ => levelMid δ u σ + k * W) fun σ hσ => h.levelMid_add u k
      (by rw [uIcc_of_le hs] at hσ; exact hσ.1),
    intervalIntegral.integral_add (h.intervalIntegrable_levelMid u le_rfl hs)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem coneX_mono (h : IsHeight W δ) {u v : ℝ} (huv : u ≤ v) {s : ℝ} (hs : 0 ≤ s) :
    coneX δ u s ≤ coneX δ v s := by
  rw [coneX, coneX, max_eq_left hs]
  exact intervalIntegral.integral_mono_on hs (h.intervalIntegrable_levelMid u le_rfl hs)
    (h.intervalIntegrable_levelMid v le_rfl hs) fun σ hσ => h.levelMid_mono huv hσ.1

theorem coneX_congr (h : IsHeight W δ) {u v s : ℝ} (hb : ∀ w ∈ uIcc u v, s ≤ δ w) :
    coneX δ u s = coneX δ v s := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (max s 0))] with σ hne hσ
  rw [uIoc_of_le (le_max_right s 0)] at hσ
  have hlt : σ < max s 0 := lt_of_le_of_ne hσ.2 hne
  rcases lt_max_iff.1 hlt with hlt | hlt
  · exact h.levelMid_congr hσ.1.le fun w hw => hlt.trans_le (hb w hw)
  · exact absurd hσ.1 hlt.not_gt

theorem coneX_lt (h : IsHeight W δ) {u v w s : ℝ} (huv : u < v) (hw : w ∈ Icc u v)
    (hws : δ w < s) : coneX δ u s < coneX δ v s := by
  have hw0 := h.nonneg w
  have hs : 0 ≤ s := hw0.trans hws.le
  have iu := fun a b ha hb => h.intervalIntegrable_levelMid u (a := a) (b := b) ha hb
  have iv := fun a b ha hb => h.intervalIntegrable_levelMid v (a := a) (b := b) ha hb
  rw [coneX, coneX, max_eq_left hs, ← intervalIntegral.integral_add_adjacent_intervals
    (iu 0 (δ w) le_rfl hw0) (iu (δ w) s hw0 hs),
    ← intervalIntegral.integral_add_adjacent_intervals
    (iv 0 (δ w) le_rfl hw0) (iv (δ w) s hw0 hs)]
  refine add_lt_add_of_le_of_lt (intervalIntegral.integral_mono_on hw0 (iu _ _ le_rfl hw0)
    (iv _ _ le_rfl hw0) fun σ hσ => h.levelMid_mono huv.le hσ.1) ?_
  have := intervalIntegral.intervalIntegral_pos_of_pos_on
    ((iv (δ w) s hw0 hs).sub (iu (δ w) s hw0 hs)) (fun σ hσ => ?_) hws
  · rw [intervalIntegral.integral_sub (iv _ _ hw0 hs) (iu _ _ hw0 hs)] at this
    linarith
  have hσ0 : 0 ≤ σ := hw0.trans hσ.1.le
  have r1 := rightEnd_le hw.1 hσ.1.le
  have l1 := le_leftEnd hw.2 hσ.1.le
  obtain ⟨r2, -, -⟩ := h.rightEnd_mem u hσ0
  obtain ⟨l2, -, -⟩ := h.leftEnd_mem u hσ0
  obtain ⟨r3, -, -⟩ := h.rightEnd_mem v hσ0
  simp only [levelMid]
  linarith

/-- Two points above the graph at one level go to one point of the cone exactly when no lower
point lies between them. -/
theorem coneX_eq_iff (h : IsHeight W δ) {u v s : ℝ} (hu : δ u ≤ s) (hv : δ v ≤ s) :
    coneX δ u s = coneX δ v s ↔
      u = v ∨ δ u = s ∧ δ v = s ∧ ∀ w ∈ uIcc u v, s ≤ δ w := by
  constructor
  · intro he
    rcases eq_or_ne u v with huv | huv
    · exact .inl huv
    have hb : ∀ w ∈ uIcc u v, s ≤ δ w := fun w hw => by
      by_contra hws
      rw [not_le] at hws
      rcases huv.lt_or_gt with hlt | hlt
      · rw [uIcc_of_le hlt.le] at hw
        exact (h.coneX_lt hlt hw hws).ne he
      · rw [uIcc_of_ge hlt.le] at hw
        exact (h.coneX_lt hlt hw hws).ne' he
    exact .inr ⟨le_antisymm hu (hb u left_mem_uIcc), le_antisymm hv (hb v right_mem_uIcc), hb⟩
  · rintro (rfl | ⟨-, -, hb⟩)
    · rfl
    · exact h.coneX_congr hb

/-- The cone map is onto each level, already from the points above the graph. -/
theorem exists_coneX_eq (h : IsHeight W δ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    ∃ u, δ u ≤ s ∧ coneX δ u s = x := by
  set c := coneX δ 0 s
  set k := ⌊(x - c) / (W * s)⌋
  have hWs : 0 < W * s := mul_pos h.pos hs
  have hk1 := (le_div_iff₀ hWs).1 (Int.floor_le ((x - c) / (W * s)))
  have hk2 := (div_lt_iff₀ hWs).1 (Int.lt_floor_add_one ((x - c) / (W * s)))
  have e : ∀ n : ℤ, coneX δ (n * W) s = c + n * W * s := fun n => by
    simpa using h.coneX_add 0 n hs.le
  obtain ⟨u, -, hu⟩ := intermediate_value_Icc (a := (k : ℝ) * W) (b := ((k + 1 : ℤ) : ℝ) * W)
    (f := fun u => coneX δ u s) (by push_cast; linarith [h.pos])
    (h.continuous_coneX_left s).continuousOn
    (show x ∈ Icc _ _ by rw [e, e]; push_cast; constructor <;> linarith)
  obtain ⟨h1, h2, -⟩ := h.rightEnd_mem u hs.le
  rcases le_or_gt (δ u) s with hus | hus
  · exact ⟨u, hus, hu⟩
  refine ⟨rightEnd δ u s, h2, (h.coneX_congr fun w hw => ?_).symm.trans hu⟩
  rw [uIcc_of_le h1] at hw
  by_contra hws
  rw [not_le] at hws
  obtain ⟨v, hv, hvs⟩ := intermediate_value_Icc' hw.1 h.continuous.continuousOn
    ⟨hws.le, hus.le⟩
  have := rightEnd_le hv.1 hvs.le
  have hwv : v = w := le_antisymm hv.2 (hw.2.trans this)
  subst hwv
  exact hws.ne hvs

/-- Above two mirror halves of an excursion the cone map is a straight line. -/
theorem coneX_of_symmetric (h : IsHeight W δ) {c r a s : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hsym : ∀ t ∈ Icc 0 r, δ (c - t) = δ (c + t)) (hra : δ (c + r) ≤ a) (has : a ≤ s) :
    coneX δ c s = coneX δ c a + (s - a) * c := by
  have hs := ha.trans has
  rw [coneX, coneX, max_eq_left hs, max_eq_left ha,
    ← intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable_levelMid c le_rfl ha)
      (h.intervalIntegrable_levelMid c ha hs),
    intervalIntegral.integral_congr (g := fun _ => c) (a := a) (b := s) fun σ hσ => ?_,
    intervalIntegral.integral_const, smul_eq_mul]
  rw [uIcc_of_le has] at hσ
  have hσ0 : 0 ≤ σ := ha.trans hσ.1
  obtain ⟨r1, r2, -⟩ := h.rightEnd_mem c hσ0
  obtain ⟨l1, l2, -⟩ := h.leftEnd_mem c hσ0
  have hR : rightEnd δ c σ ≤ c + r := rightEnd_le (by linarith) (hra.trans hσ.1)
  have hL : c - r ≤ leftEnd δ c σ :=
    le_leftEnd (by linarith) ((hsym r ⟨hr, le_rfl⟩).trans_le (hra.trans hσ.1))
  set x := rightEnd δ c σ - c with hx
  set y := c - leftEnd δ c σ with hy
  have h1 : c - x ≤ leftEnd δ c σ := le_leftEnd (by linarith) <| by
    rw [hsym x ⟨by linarith, by linarith⟩, show c + x = rightEnd δ c σ by linarith]
    exact r2
  have h2 : rightEnd δ c σ ≤ c + y := rightEnd_le (by linarith) <| by
    rw [← hsym y ⟨by linarith, by linarith⟩, show c - y = leftEnd δ c σ by linarith]
    exact l2
  simp only [levelMid]
  linarith

end IsHeight

end Surface.Collar

end
