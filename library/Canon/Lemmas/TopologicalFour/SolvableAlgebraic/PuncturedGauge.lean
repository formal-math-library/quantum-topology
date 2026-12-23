/-
The gauge of a punctured closed surface times a line.
-/
import Canon.Lemmas.TopologicalFour.SolvableAlgebraic.GaugeFold
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# A punctured compact space times a line, with a radial gauge

Let `δ` be an open embedding of the plane into a compact Hausdorff space `X` and remove its
centre.  The depth of a point is `max 0 (2 / |w| - 1)` at `δ w` and zero outside the plane: it is
at most one exactly off the open unit disc, so that for a surface the points of depth at most one
form the surface less that disc.  Moving radially multiplies the depth.  On the product with a
line the gauge is the larger of depth and height, so its region is the bordered surface times
`[-1, 1]`.

## Main definitions and results

* `TopologicalFour.SolvableAlgebraic.Puncture`: the punctured space.
* `TopologicalFour.SolvableAlgebraic.puncturedGauge`: the gauge of its product with the line.
* `TopologicalFour.SolvableAlgebraic.isCompact_region_puncturedGauge`: its region is compact.
-/

open Set Function Topology Metric Filter

noncomputable section

namespace TopologicalFour.SolvableAlgebraic

variable {X : Type*} [TopologicalSpace X] {δ : ℂ → X}

/-- The space `X` without the centre of the plane `δ`. -/
abbrev Puncture (δ : ℂ → X) : Type _ := {x : X // x ≠ δ 0}

/-- The depth at a point of the plane. -/
def planeDepth (w : ℂ) : ℝ := max 0 (2 / ‖w‖ - 1)

/-- The radial move of the plane that multiplies the depth by `r`. -/
def planeRadial (r : ℝ) (w : ℂ) : ℂ := (2 / (2 + (r - 1) * max 0 (2 - ‖w‖))) • w

/-- The denominator of the radial move is positive. -/
theorem planeRadial_den_pos {r : ℝ} (hr : 0 < r) (w : ℂ) :
    0 < 2 + (r - 1) * max 0 (2 - ‖w‖) := by
  have h0 : (0 : ℝ) ≤ max 0 (2 - ‖w‖) := le_max_left _ _
  have h2 : max 0 (2 - ‖w‖) ≤ 2 := max_le zero_le_two (by linarith [norm_nonneg w])
  rcases h2.eq_or_lt with h | h
  · rw [h]
    linarith
  · nlinarith [mul_nonneg hr.le h0]

/-- Outside the disc of radius two nothing moves. -/
theorem planeRadial_of_two_le (r : ℝ) {w : ℂ} (hw : 2 ≤ ‖w‖) : planeRadial r w = w := by
  simp [planeRadial, max_eq_left (sub_nonpos.2 hw)]

/-- A point off the centre stays off it. -/
theorem planeRadial_ne_zero {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : w ≠ 0) : planeRadial r w ≠ 0 :=
  smul_ne_zero (div_ne_zero two_ne_zero (planeRadial_den_pos hr w).ne') hw

/-- The unit does not move anything. -/
theorem planeRadial_one (w : ℂ) : planeRadial 1 w = w := by simp [planeRadial]

/-- The norm of a moved point of the disc of radius two. -/
theorem norm_planeRadial {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    ‖planeRadial r w‖ = 2 * ‖w‖ / (2 + (r - 1) * (2 - ‖w‖)) := by
  have hpos := planeRadial_den_pos hr w
  rw [max_eq_right (sub_nonneg.2 hw)] at hpos
  rw [planeRadial, max_eq_right (sub_nonneg.2 hw), norm_smul,
    Real.norm_of_nonneg (div_nonneg zero_le_two hpos.le)]
  ring

/-- The disc of radius two is kept. -/
theorem norm_planeRadial_le_two {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    ‖planeRadial r w‖ ≤ 2 := by
  have hpos := planeRadial_den_pos hr w
  rw [max_eq_right (sub_nonneg.2 hw)] at hpos
  rw [norm_planeRadial hr hw, div_le_iff₀ hpos]
  nlinarith

/-- The radial moves are an action. -/
theorem planeRadial_planeRadial {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (w : ℂ) :
    planeRadial r (planeRadial s w) = planeRadial (r * s) w := by
  rcases le_or_gt ‖w‖ 2 with hw | hw
  swap
  · rw [planeRadial_of_two_le s hw.le, planeRadial_of_two_le r hw.le,
      planeRadial_of_two_le (r * s) hw.le]
  have hd : (0 : ℝ) < 2 + (s - 1) * (2 - ‖w‖) := by
    simpa [max_eq_right (sub_nonneg.2 hw)] using planeRadial_den_pos hs w
  have hd' : (0 : ℝ) < 2 + (r * s - 1) * (2 - ‖w‖) := by
    simpa [max_eq_right (sub_nonneg.2 hw)] using planeRadial_den_pos (mul_pos hr hs) w
  have hn := norm_planeRadial hs hw
  have hle := norm_planeRadial_le_two hs hw
  rw [show planeRadial r (planeRadial s w) = (2 / (2 + (r - 1) * max 0 (2 - ‖planeRadial s w‖))) •
    planeRadial s w from rfl, max_eq_right (sub_nonneg.2 hle), hn, planeRadial, planeRadial,
    max_eq_right (sub_nonneg.2 hw), smul_smul]
  congr 1
  have hkey : (r - 1) * (2 - 2 * ‖w‖ / (2 + (s - 1) * (2 - ‖w‖))) + 2 =
      2 * (2 + (r * s - 1) * (2 - ‖w‖)) / (2 + (s - 1) * (2 - ‖w‖)) := by
    field_simp
    ring
  rw [add_comm (2 : ℝ) ((r - 1) * _), hkey]
  generalize 2 + (s - 1) * (2 - ‖w‖) = A at hd ⊢
  generalize 2 + (r * s - 1) * (2 - ‖w‖) = B at hd' ⊢
  field_simp

/-- The radial move multiplies the depth. -/
theorem planeDepth_planeRadial {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : w ≠ 0) :
    planeDepth (planeRadial r w) = r * planeDepth w := by
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  rcases le_or_gt ‖w‖ 2 with h | h
  · have hd : (0 : ℝ) < 2 + (r - 1) * (2 - ‖w‖) := by
      simpa [max_eq_right (sub_nonneg.2 h)] using planeRadial_den_pos hr w
    have h1 : (0 : ℝ) ≤ 2 / ‖w‖ - 1 := by
      rw [sub_nonneg, le_div_iff₀ hn, one_mul]
      exact h
    have e : 2 / (2 * ‖w‖ / (2 + (r - 1) * (2 - ‖w‖))) - 1 = r * (2 / ‖w‖ - 1) := by
      field_simp
      ring
    rw [planeDepth, norm_planeRadial hr h, e, planeDepth, max_eq_right h1,
      max_eq_right (mul_nonneg hr.le h1)]
  · rw [planeRadial_of_two_le r h.le, planeDepth, max_eq_left, mul_zero]
    rw [sub_nonpos, div_le_iff₀ hn, one_mul]
    exact h.le

/-- The depth of a point of the space. -/
def puncturedDepth (δ : ℂ → X) : X → ℝ := extend δ planeDepth fun _ => 0

/-- The radial move of the space. -/
def puncturedRadial (δ : ℂ → X) (r : ℝ) : X → X :=
  extend δ (fun w => δ (planeRadial r w)) id

omit [TopologicalSpace X] in
/-- The depth in the plane. -/
theorem puncturedDepth_apply (hδ : Injective δ) (w : ℂ) :
    puncturedDepth δ (δ w) = planeDepth w := hδ.extend_apply _ _ w

omit [TopologicalSpace X] in
/-- The radial move in the plane. -/
theorem puncturedRadial_apply (hδ : Injective δ) (r : ℝ) (w : ℂ) :
    puncturedRadial δ r (δ w) = δ (planeRadial r w) := hδ.extend_apply _ _ w

omit [TopologicalSpace X] in
/-- The depth is zero off the disc of radius two. -/
theorem puncturedDepth_of_notMem (hδ : Injective δ) {x : X} (hx : x ∉ δ '' ball 0 2) :
    puncturedDepth δ x = 0 := by
  by_cases h : x ∈ range δ
  · obtain ⟨w, rfl⟩ := h
    rw [puncturedDepth_apply hδ, planeDepth, max_eq_left]
    have hw : (2 : ℝ) ≤ ‖w‖ := not_lt.1 fun hlt => hx ⟨w, mem_ball_zero_iff.2 hlt, rfl⟩
    rw [sub_nonpos, div_le_iff₀ (by linarith), one_mul]
    exact hw
  · exact extend_apply' _ _ _ h

omit [TopologicalSpace X] in
/-- Nothing moves off the disc of radius two. -/
theorem puncturedRadial_of_notMem (hδ : Injective δ) (r : ℝ) {x : X} (hx : x ∉ δ '' ball 0 2) :
    puncturedRadial δ r x = x := by
  by_cases h : x ∈ range δ
  · obtain ⟨w, rfl⟩ := h
    rw [puncturedRadial_apply hδ,
      planeRadial_of_two_le r (not_lt.1 fun hlt => hx ⟨w, mem_ball_zero_iff.2 hlt, rfl⟩)]
  · exact extend_apply' _ _ _ h

omit [TopologicalSpace X] in
/-- The radial move does not reach the centre. -/
theorem puncturedRadial_ne (hδ : Injective δ) {r : ℝ} (hr : 0 < r) {x : X} (hx : x ≠ δ 0) :
    puncturedRadial δ r x ≠ δ 0 := by
  by_cases h : x ∈ range δ
  · obtain ⟨w, rfl⟩ := h
    rw [puncturedRadial_apply hδ, hδ.ne_iff]
    exact planeRadial_ne_zero hr fun h0 => hx (h0 ▸ rfl)
  · rw [show puncturedRadial δ r x = x from extend_apply' _ _ _ h]
    exact hx

variable [T2Space X]

/-- The complement of the closed disc of radius two is open. -/
theorem isOpen_compl_image_closedBall (hδ : Continuous δ) : IsOpen (δ '' closedBall 0 2)ᶜ :=
  ((isCompact_closedBall 0 2).image hδ).isClosed.isOpen_compl

/-- The depth is continuous off the centre. -/
theorem continuousOn_puncturedDepth (hδ : IsOpenEmbedding δ) :
    ContinuousOn (puncturedDepth δ) {δ 0}ᶜ := by
  intro x (hx : x ≠ δ 0)
  by_cases h : x ∈ range δ
  · obtain ⟨w, rfl⟩ := h
    have hw : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 fun h0 => hx (h0 ▸ rfl)
    refine (hδ.continuousAt_iff.1 ?_).continuousWithinAt
    have : ContinuousAt planeDepth w :=
      continuousAt_const.max ((continuousAt_const.div continuous_norm.continuousAt hw).sub
        continuousAt_const)
    exact this.congr (Eventually.of_forall fun v => (puncturedDepth_apply hδ.injective v).symm)
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_ |>.continuousWithinAt
    filter_upwards [(isOpen_compl_image_closedBall hδ.continuous).mem_nhds
      fun ⟨w, _, e⟩ => h ⟨w, e⟩] with y hy
    exact (puncturedDepth_of_notMem hδ.injective fun hy' =>
      hy (image_mono ball_subset_closedBall hy')).symm

/-- The radial move is jointly continuous for positive parameters. -/
theorem continuousOn_puncturedRadial (hδ : IsOpenEmbedding δ) :
    ContinuousOn (fun p : ℝ × X => puncturedRadial δ p.1 p.2) (Ioi 0 ×ˢ univ) := by
  rintro ⟨r, x⟩ ⟨hr : 0 < r, -⟩
  by_cases h : x ∈ range δ
  · obtain ⟨w, rfl⟩ := h
    have hd : IsOpenEmbedding (Prod.map (id : ℝ → ℝ) δ) := IsOpenEmbedding.id.prodMap hδ
    refine ((hd.continuousAt_iff (x := (r, w))).1 ?_).continuousWithinAt
    have : ContinuousAt (fun p : ℝ × ℂ => δ (planeRadial p.1 p.2)) (r, w) := by
      refine hδ.continuous.continuousAt.comp ?_
      have h1 : ContinuousAt (fun p : ℝ × ℂ => 2 + (p.1 - 1) * max 0 (2 - ‖p.2‖)) (r, w) := by
        fun_prop
      exact ((continuousAt_const (y := (2 : ℝ))).div h1 (planeRadial_den_pos hr w).ne').smul
        continuousAt_snd
    exact this.congr (Eventually.of_forall fun v => (puncturedRadial_apply hδ.injective v.1 v.2).symm)
  · refine (continuousAt_snd (p := (r, x))).congr ?_ |>.continuousWithinAt
    filter_upwards [((isOpen_compl_image_closedBall hδ.continuous).preimage continuous_snd).mem_nhds
      (fun ⟨w, _, e⟩ => h ⟨w, e⟩ : (r, x) ∈ Prod.snd ⁻¹' (δ '' closedBall 0 2)ᶜ)] with y hy
    exact (puncturedRadial_of_notMem hδ.injective y.1 fun hy' =>
      hy (image_mono ball_subset_closedBall hy')).symm

/-- The depth as a map of the punctured space. -/
def depthMap (hδ : IsOpenEmbedding δ) : C(Puncture δ, ℝ) :=
  ⟨fun x => puncturedDepth δ x, (continuousOn_puncturedDepth hδ).comp_continuous
    continuous_subtype_val fun x => x.2⟩

/-- The gauge of the punctured space times the line: the larger of depth and height. -/
def puncturedGauge (hδ : IsOpenEmbedding δ) : GaugeScale (Puncture δ × ℝ) where
  gauge := ⟨fun p => max (depthMap hδ p.1) |p.2|,
    ((depthMap hδ).continuous.comp continuous_fst).max continuous_snd.abs⟩
  scale r p :=
    (if hr : 0 < r then ⟨puncturedRadial δ r p.1, puncturedRadial_ne hδ.injective hr p.1.2⟩
      else p.1, r * p.2)
  gauge_nonneg p := le_max_of_le_right (abs_nonneg _)
  continuousOn_scale := by
    refine ContinuousOn.prodMk ?_
      (continuous_fst.mul (continuous_snd.comp continuous_snd)).continuousOn
    refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
    refine ((continuousOn_puncturedRadial hδ).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp (continuous_fst.comp
        continuous_snd))).continuousOn fun p hp => ⟨hp.1, trivial⟩).congr fun p hp => ?_
    simp [(show 0 < p.1 from hp.1)]
  scale_one p := by
    refine Prod.ext (Subtype.ext ?_) (one_mul _)
    simp only [zero_lt_one, dif_pos]
    by_cases h : (p.1 : X) ∈ range δ
    · obtain ⟨w, hw⟩ := h
      rw [← hw, puncturedRadial_apply hδ.injective, planeRadial_one]
    · exact extend_apply' _ _ _ h
  scale_scale r s hr hs p := by
    refine Prod.ext (Subtype.ext ?_) (mul_assoc _ _ _).symm
    simp only [hr, hs, mul_pos hr hs, dif_pos]
    by_cases h : (p.1 : X) ∈ range δ
    · obtain ⟨w, hw⟩ := h
      rw [← hw, puncturedRadial_apply hδ.injective, puncturedRadial_apply hδ.injective,
        puncturedRadial_apply hδ.injective, planeRadial_planeRadial hr hs]
    · have e : ∀ t, puncturedRadial δ t (p.1 : X) = p.1 := fun t => extend_apply' _ _ _ h
      rw [e, e, e]
  gauge_scale r hr p := by
    show max (puncturedDepth δ _) |r * p.2| = r * max (puncturedDepth δ p.1) |p.2|
    rw [abs_mul, abs_of_pos hr, mul_max_of_nonneg _ _ hr.le]
    congr 1
    simp only [hr, dif_pos]
    by_cases h : (p.1 : X) ∈ range δ
    · obtain ⟨w, hw⟩ := h
      rw [← hw, puncturedRadial_apply hδ.injective, puncturedDepth_apply hδ.injective,
        puncturedDepth_apply hδ.injective,
        planeDepth_planeRadial hr fun h0 => p.1.2 (hw.symm.trans (congrArg δ h0))]
    · have e : puncturedRadial δ r (p.1 : X) = p.1 := extend_apply' _ _ _ h
      rw [e, show puncturedDepth δ (p.1 : X) = 0 from extend_apply' _ _ _ h, mul_zero]

/-- The value of the gauge. -/
theorem puncturedGauge_apply (hδ : IsOpenEmbedding δ) (p : Puncture δ × ℝ) :
    (puncturedGauge hδ).gauge p = max (puncturedDepth δ p.1) |p.2| := rfl

omit [TopologicalSpace X] [T2Space X] in
/-- The depth is at most one exactly off the open unit disc. -/
theorem puncturedDepth_le_one_iff (hδ : Injective δ) {x : X} (hx : x ≠ δ 0) :
    puncturedDepth δ x ≤ 1 ↔ x ∉ δ '' ball 0 1 := by
  by_cases h : x ∈ range δ
  · obtain ⟨w, rfl⟩ := h
    have hw : 0 < ‖w‖ := norm_pos_iff.2 fun h0 => hx (h0 ▸ rfl)
    rw [puncturedDepth_apply hδ, hδ.mem_set_image, mem_ball_zero_iff, not_lt, planeDepth,
      max_le_iff, and_iff_right zero_le_one, sub_le_iff_le_add, div_le_iff₀ hw]
    constructor <;> intro h <;> linarith
  · simp only [show puncturedDepth δ x = 0 from extend_apply' _ _ _ h, zero_le_one, true_iff]
    exact fun ⟨w, _, e⟩ => h ⟨w, e⟩

omit [TopologicalSpace X] [T2Space X] in
/-- The depth is less than one exactly off the closed unit disc. -/
theorem puncturedDepth_lt_one_iff (hδ : Injective δ) {x : X} (hx : x ≠ δ 0) :
    puncturedDepth δ x < 1 ↔ x ∉ δ '' closedBall 0 1 := by
  by_cases h : x ∈ range δ
  · obtain ⟨w, rfl⟩ := h
    have hw : 0 < ‖w‖ := norm_pos_iff.2 fun h0 => hx (h0 ▸ rfl)
    rw [puncturedDepth_apply hδ, hδ.mem_set_image, mem_closedBall_zero_iff, not_le, planeDepth,
      max_lt_iff, and_iff_right zero_lt_one, sub_lt_iff_lt_add, div_lt_iff₀ hw]
    constructor <;> intro h <;> linarith
  · simp only [show puncturedDepth δ x = 0 from extend_apply' _ _ _ h, zero_lt_one, true_iff]
    exact fun ⟨w, _, e⟩ => h ⟨w, e⟩

/-- The region is compact. -/
theorem isCompact_region_puncturedGauge [CompactSpace X] (hδ : IsOpenEmbedding δ) :
    IsCompact (puncturedGauge hδ).region := by
  have hA : IsCompact {x : Puncture δ | puncturedDepth δ x ≤ 1} := by
    rw [IsEmbedding.subtypeVal.isCompact_iff]
    have e : Subtype.val '' {x : Puncture δ | puncturedDepth δ x ≤ 1} = (δ '' ball 0 1)ᶜ := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact (puncturedDepth_le_one_iff hδ.injective y.2).1 hy
      · intro hx
        have hx0 : x ≠ δ 0 := fun h => hx ⟨0, mem_ball_self one_pos, h.symm⟩
        exact ⟨⟨x, hx0⟩, (puncturedDepth_le_one_iff hδ.injective hx0).2 hx, rfl⟩
    rw [e]
    exact (hδ.isOpenMap _ isOpen_ball).isClosed_compl.isCompact
  refine (hA.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).of_isClosed_subset
    (puncturedGauge hδ).isClosed_region fun p hp => ?_
  obtain ⟨h1, h2⟩ := max_le_iff.1 (show max (puncturedDepth δ p.1) |p.2| ≤ 1 from hp)
  exact ⟨h1, abs_le.1 h2⟩

end TopologicalFour.SolvableAlgebraic
