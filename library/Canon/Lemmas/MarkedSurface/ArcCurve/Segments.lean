/-
The segments of the disc cut off by chords over arcs of a side.
-/
import Canon.Lemmas.MarkedSurface.ArcCurve.Chords
import Canon.Lemmas.Jordan.Theta

/-!
# Segments of the disc over arcs of a side

The part of the closed disc cut off by the chord between two points of one side is a compact
convex set, bounded by the arc of the side and by the chord.

## Main definitions

* `Surface.TriangleDisc.CapData`: a side, an interval of its parameters and the sign of the chord.
* `Surface.TriangleDisc.CapData.region`: the segment of the disc.

## Main results

* `Surface.TriangleDisc.CapData.cell_boundary`: its boundary is a Jordan curve, and it is the
  closed cell of that curve.
* `Surface.TriangleDisc.CapData.nonpos_of_forall_arc`: an affine form which is nonpositive on the
  arc is nonpositive on the segment of the disc.
* `Surface.TriangleDisc.CapData.exists_param`: the segment as a closed half disc.
-/

open Set Metric Topology

namespace Surface.TriangleDisc

/-- A chord between two points of one side, with the sign of its affine form on the arc between
them. -/
structure CapData where
  /-- The side. -/
  k : Fin 3
  /-- The parameter of the first end. -/
  a : ℝ
  /-- The parameter of the second end. -/
  b : ℝ
  /-- The sign. -/
  σ : ℝ
  nonneg : 0 ≤ a
  lt : a < b
  le_one : b ≤ 1
  pos : ∀ t ∈ Ioo a b, 0 < σ * chordForm (sideArc k a) (sideArc k b) (sideArc k t)
  neg : ∀ z, ‖z‖ = 1 → z ∉ sideArc k '' Icc a b →
    σ * chordForm (sideArc k a) (sideArc k b) z < 0

/-- Every interval of parameters of a side gives such data. -/
theorem exists_capData (k : Fin 3) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ D : CapData, D.k = k ∧ D.a = a ∧ D.b = b := by
  obtain ⟨σ, h1, h2⟩ := exists_sign_sideArc k ha hab hb
  exact ⟨⟨k, a, b, σ, ha, hab, hb, h1, h2⟩, rfl, rfl, rfl⟩

namespace CapData

variable (D : CapData)

/-- The first end. -/
noncomputable def left : ℂ :=
  sideArc D.k D.a

/-- The second end. -/
noncomputable def right : ℂ :=
  sideArc D.k D.b

/-- The arc of the side between the ends. -/
noncomputable def arc : Set ℂ :=
  sideArc D.k '' Icc D.a D.b

/-- The signed affine form of the chord. -/
noncomputable def form (z : ℂ) : ℝ :=
  D.σ * chordForm D.left D.right z

/-- The segment of the disc beyond the chord. -/
noncomputable def region : Set ℂ :=
  {z | ‖z‖ ≤ 1 ∧ 0 ≤ D.form z}

/-- The arc is an arc between the ends. -/
theorem isArc_arc : Jordan.IsArc D.arc D.left D.right :=
  Jordan.IsArc.of_Icc D.lt (continuous_sideArc D.k).continuousOn (sideArc_injective D.k).injOn

/-- The ends are different. -/
theorem left_ne_right : D.left ≠ D.right :=
  D.isArc_arc.ne

/-- The points of the arc lie on the circle. -/
theorem norm_of_mem_arc {z : ℂ} (hz : z ∈ D.arc) : ‖z‖ = 1 := by
  obtain ⟨t, ht, rfl⟩ := hz
  exact mem_sphere_zero_iff_norm.1
    (sideArc_mem_sphere D.k ⟨D.nonneg.trans ht.1, ht.2.trans D.le_one⟩)

/-- The first end lies on the circle. -/
theorem norm_left : ‖D.left‖ = 1 :=
  D.norm_of_mem_arc D.isArc_arc.left_mem

/-- The second end lies on the circle. -/
theorem norm_right : ‖D.right‖ = 1 :=
  D.norm_of_mem_arc D.isArc_arc.right_mem

/-- The form is continuous. -/
theorem continuous_form : Continuous D.form :=
  continuous_const.mul (continuous_chordForm _ _)

/-- The form is affine. -/
theorem form_combo (z w : ℂ) {a b : ℝ} (hab : a + b = 1) :
    D.form (a • z + b • w) = a * D.form z + b * D.form w := by
  simp only [form, chordForm_combo _ _ _ _ hab]
  ring

/-- The form vanishes on the chord. -/
theorem form_eq_zero {z : ℂ} (hz : z ∈ segment ℝ D.left D.right) : D.form z = 0 := by
  rw [form, chordForm_eq_zero_of_mem_segment hz, mul_zero]

/-- The form is positive strictly between the ends. -/
theorem form_pos {t : ℝ} (ht : t ∈ Ioo D.a D.b) : 0 < D.form (sideArc D.k t) :=
  D.pos t ht

/-- The form is negative on the rest of the circle. -/
theorem form_neg {z : ℂ} (hz : ‖z‖ = 1) (h : z ∉ D.arc) : D.form z < 0 :=
  D.neg z hz h

/-- The form is nonnegative on the arc. -/
theorem form_nonneg_of_mem_arc {z : ℂ} (hz : z ∈ D.arc) : 0 ≤ D.form z := by
  obtain ⟨t, ht, rfl⟩ := hz
  rcases eq_or_lt_of_le ht.1 with h | h
  · rw [← h]
    exact (D.form_eq_zero (left_mem_segment ℝ _ _)).ge
  rcases eq_or_lt_of_le ht.2 with h' | h'
  · rw [h']
    exact (D.form_eq_zero (right_mem_segment ℝ _ _)).ge
  · exact (D.form_pos ⟨h, h'⟩).le

/-- The sign is not zero. -/
theorem σ_ne_zero : D.σ ≠ 0 := fun h => by
  have := D.form_pos (t := (D.a + D.b) / 2) ⟨by linarith [D.lt], by linarith [D.lt]⟩
  rw [form, h, zero_mul] at this
  exact lt_irrefl _ this

/-- The segment of the disc is compact. -/
theorem isCompact_region : IsCompact D.region := by
  refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ?_
    fun z hz => mem_closedBall_zero_iff.2 hz.1
  exact (isClosed_le continuous_norm continuous_const).inter
    (isClosed_le continuous_const D.continuous_form)

/-- The segment of the disc is convex. -/
theorem convex_region : Convex ℝ D.region := by
  rintro z ⟨hz, hz'⟩ w ⟨hw, hw'⟩ a b ha hb hab
  refine ⟨mem_closedBall_zero_iff.1 (convex_closedBall (0 : ℂ) 1
    (mem_closedBall_zero_iff.2 hz) (mem_closedBall_zero_iff.2 hw) ha hb hab), ?_⟩
  rw [D.form_combo _ _ hab]
  exact add_nonneg (mul_nonneg ha hz') (mul_nonneg hb hw')

/-- The inside of the segment of the disc. -/
theorem interior_region : interior D.region = {z | ‖z‖ < 1 ∧ 0 < D.form z} := by
  refine Subset.antisymm (fun z hz => ⟨?_, ?_⟩) (interior_maximal (fun z hz => ⟨hz.1.le, hz.2.le⟩)
    ((isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_const D.continuous_form)))
  · have h := interior_mono (fun w (hw : w ∈ D.region) => mem_closedBall_zero_iff.2 hw.1) hz
    rwa [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at h
  · refine lt_of_le_of_ne (interior_subset hz).2 fun h => ?_
    exact notMem_interior_of_chordForm_eq_zero D.left_ne_right D.σ_ne_zero
      ((mul_eq_zero.1 h.symm).resolve_left D.σ_ne_zero)
      (interior_mono (fun w (hw : w ∈ D.region) => hw.2) hz)

/-- The segment of the disc has an inside. -/
theorem interior_region_nonempty : (interior D.region).Nonempty := by
  have ht : (D.a + D.b) / 2 ∈ Ioo D.a D.b := ⟨by linarith [D.lt], by linarith [D.lt]⟩
  refine ⟨(1 / 2 : ℝ) • sideArc D.k ((D.a + D.b) / 2) + (1 / 2 : ℝ) • D.left, ?_⟩
  rw [interior_region]
  refine ⟨norm_combo_lt_of_ne (D.norm_of_mem_arc ⟨_, Ioo_subset_Icc_self ht, rfl⟩).le
    D.norm_left.le (fun e => ht.1.ne' (sideArc_injective D.k e)) one_half_pos one_half_pos
    (by norm_num), ?_⟩
  rw [D.form_combo _ _ (by norm_num), D.form_eq_zero (left_mem_segment ℝ _ _), mul_zero, add_zero]
  exact mul_pos one_half_pos (D.form_pos ht)

/-- A point of the segment of the disc on the circle lies on the arc. -/
theorem mem_arc_of_mem_region {z : ℂ} (hz : z ∈ D.region) (h1 : ‖z‖ = 1) : z ∈ D.arc :=
  by_contra fun h => not_le.2 (D.form_neg h1 h) hz.2

/-- A point of the segment of the disc is inside it, on the arc or on the chord. -/
theorem mem_boundary_of_notMem_interior {z : ℂ} (hz : z ∈ D.region) (h : z ∉ interior D.region) :
    z ∈ D.arc ∪ segment ℝ D.left D.right := by
  rw [interior_region] at h
  rcases eq_or_lt_of_le hz.1 with h1 | h1
  · exact Or.inl (D.mem_arc_of_mem_region hz h1)
  · have h0 : D.form z = 0 := le_antisymm (not_lt.1 fun h' => h ⟨h1, h'⟩) hz.2
    exact Or.inr (mem_segment_of_chordForm_eq_zero D.norm_left D.norm_right D.left_ne_right hz.1
      ((mul_eq_zero.1 h0).resolve_left D.σ_ne_zero))

/-- The boundary of the segment of the disc. -/
theorem frontier_region : frontier D.region = D.arc ∪ segment ℝ D.left D.right := by
  have hne : D.arc ∪ segment ℝ D.left D.right ⊆ D.region := by
    rintro z (hz | hz)
    · exact ⟨(D.norm_of_mem_arc hz).le, D.form_nonneg_of_mem_arc hz⟩
    · exact ⟨mem_closedBall_zero_iff.1 ((convex_closedBall (0 : ℂ) 1).segment_subset
        (mem_closedBall_zero_iff.2 D.norm_left.le) (mem_closedBall_zero_iff.2 D.norm_right.le) hz),
        (D.form_eq_zero hz).ge⟩
  rw [frontier, D.isCompact_region.isClosed.closure_eq]
  refine Subset.antisymm (fun z hz => D.mem_boundary_of_notMem_interior hz.1 hz.2)
    fun z hz => ⟨hne hz, fun h => ?_⟩
  rw [interior_region] at h
  rcases hz with hz | hz
  · exact h.1.ne (D.norm_of_mem_arc hz)
  · exact h.2.ne' (D.form_eq_zero hz)

/-- The arc and the chord meet at the two ends only. -/
theorem arc_inter_chord : D.arc ∩ segment ℝ D.left D.right = {D.left, D.right} := by
  refine Subset.antisymm (fun z hz => ?_) ?_
  · by_contra hne
    rw [mem_insert_iff, mem_singleton_iff, not_or] at hne
    have := norm_lt_one_of_mem_segment D.norm_left D.norm_right D.left_ne_right hz.2 hne.1 hne.2
    exact this.ne (D.norm_of_mem_arc hz.1)
  · rintro z (rfl | rfl)
    · exact ⟨D.isArc_arc.left_mem, left_mem_segment ℝ _ _⟩
    · exact ⟨D.isArc_arc.right_mem, right_mem_segment ℝ _ _⟩

/-- The boundary is a Jordan curve, and the segment of the disc is its closed cell. -/
theorem cell_boundary : Jordan.IsJordanCurve (D.arc ∪ segment ℝ D.left D.right) ∧
    Jordan.cell (D.arc ∪ segment ℝ D.left D.right) = D.region ∧
    Jordan.inside (D.arc ∪ segment ℝ D.left D.right) = interior D.region := by
  rw [← D.frontier_region]
  exact ⟨Jordan.isJordanCurve_frontier_of_convex D.convex_region D.isCompact_region
      D.interior_region_nonempty,
    Jordan.cell_frontier_of_convex D.convex_region D.isCompact_region D.interior_region_nonempty,
    Jordan.inside_frontier_of_convex D.convex_region D.isCompact_region
      D.interior_region_nonempty⟩

/-- An affine form of a chord which is nonpositive on the arc is nonpositive on the whole segment
of the disc, and negative inside it unless it vanishes there everywhere. -/
theorem nonpos_of_forall_arc {p q : ℂ} (hpq : p ≠ q) {τ : ℝ} (hτ : τ ≠ 0)
    (h : ∀ z ∈ D.arc, τ * chordForm p q z ≤ 0) :
    (∀ z ∈ D.region, τ * chordForm p q z ≤ 0) ∧
      ∀ z ∈ interior D.region, τ * chordForm p q z < 0 := by
  have hc : Continuous fun z => τ * chordForm p q z :=
    continuous_const.mul (continuous_chordForm p q)
  have hle : ∀ z ∈ D.region, τ * chordForm p q z ≤ 0 := by
    intro z hz
    obtain ⟨m, hm, hmax⟩ := D.isCompact_region.exists_isMaxOn ⟨z, hz⟩ hc.continuousOn
    refine le_trans (hmax hz) ?_
    show τ * chordForm p q m ≤ 0
    by_cases hmi : m ∈ interior D.region
    · exfalso
      have hd : 0 < Complex.normSq (q - p) := Complex.normSq_pos.2 (sub_ne_zero.2 hpq.symm)
      have hl : Continuous fun t : ℝ => m + (t : ℂ) * ((τ : ℂ) * (Complex.I * (q - p))) := by
        fun_prop
      have hev : ∀ᶠ t : ℝ in 𝓝 0, m + (t : ℂ) * ((τ : ℂ) * (Complex.I * (q - p))) ∈ D.region :=
        hl.continuousAt.preimage_mem_nhds (by simpa using mem_interior_iff_mem_nhds.1 hmi)
      obtain ⟨t, ht, ht0⟩ :=
        ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
      have h1 : τ * chordForm p q (m + (t : ℂ) * ((τ : ℂ) * (Complex.I * (q - p)))) ≤
          τ * chordForm p q m := hmax ht
      have e : τ * chordForm p q (m + (t : ℂ) * ((τ : ℂ) * (Complex.I * (q - p)))) =
          τ * chordForm p q m + t * (τ * τ) * Complex.normSq (q - p) := by
        simp only [chordForm, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_mul_re, Complex.I_mul_im,
          Complex.normSq_apply]
        ring
      have h2 : 0 < t * (τ * τ) * Complex.normSq (q - p) :=
        mul_pos (mul_pos ht0 (mul_self_pos.2 hτ)) hd
      linarith
    · rcases D.mem_boundary_of_notMem_interior hm hmi with hm' | hm'
      · exact h m hm'
      · obtain ⟨a, b, ha, hb, hab, rfl⟩ := hm'
        rw [chordForm_combo _ _ _ _ hab, mul_add, mul_left_comm, mul_left_comm τ b]
        exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (h _ D.isArc_arc.left_mem))
          (mul_nonpos_of_nonneg_of_nonpos hb (h _ D.isArc_arc.right_mem))
  refine ⟨hle, fun z hz => lt_of_le_of_ne (hle z (interior_subset hz)) fun h0 => ?_⟩
  refine notMem_interior_of_chordForm_eq_zero hpq (neg_ne_zero.2 hτ)
    ((mul_eq_zero.1 h0).resolve_left hτ) ?_
  refine interior_mono (fun w hw => ?_) hz
  show (0 : ℝ) ≤ -τ * chordForm p q w
  linarith [hle w hw]

/-- The form is nonpositive at a point of the circle off the open arc. -/
theorem form_nonpos {z : ℂ} (hz : ‖z‖ = 1) (h : z ∉ sideArc D.k '' Ioo D.a D.b) : D.form z ≤ 0 := by
  by_cases hza : z ∈ D.arc
  · obtain ⟨t, ht, rfl⟩ := hza
    rcases eq_or_lt_of_le ht.1 with e | e
    · rw [← e]
      exact (D.form_eq_zero (left_mem_segment ℝ _ _)).le
    rcases eq_or_lt_of_le ht.2 with e' | e'
    · rw [e']
      exact (D.form_eq_zero (right_mem_segment ℝ _ _)).le
    · exact absurd ⟨t, ⟨e, e'⟩, rfl⟩ h
  · exact (D.form_neg hz hza).le

/-- **The segment as a half disc.**  For `ε = 1` or `ε = -1` the segment of the disc is the image
of the closed half disc `0 ≤ ε * im` by a map which is injective there, takes the diameter to the
arc with parameters running affinely from one end to the other, the half circle to the chord and
the open half disc to the inside. -/
theorem exists_param {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {c d : ℝ}
    (hcd : c = D.a ∧ d = D.b ∨ c = D.b ∧ d = D.a) :
    ∃ h : ℂ → ℂ, ContinuousOn h {z | ‖z‖ ≤ 1 ∧ 0 ≤ ε * z.im} ∧
      InjOn h {z | ‖z‖ ≤ 1 ∧ 0 ≤ ε * z.im} ∧
      h '' {z | ‖z‖ ≤ 1 ∧ 0 ≤ ε * z.im} = D.region ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, h x = sideArc D.k ((c * (1 - x) + d * (1 + x)) / 2)) ∧
      (∀ z, ‖z‖ = 1 → 0 ≤ ε * z.im → h z ∈ segment ℝ D.left D.right) ∧
      ∀ z, ‖z‖ < 1 → 0 < ε * z.im → h z ∈ interior D.region := by
  classical
  set H : Set ℂ := {z | ‖z‖ ≤ 1 ∧ 0 ≤ ε * z.im} with hH
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hcd0 : c ≠ d := by rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith [D.lt]
  -- the closed half disc
  have hHc : IsCompact H := by
    refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ?_
      fun z hz => mem_closedBall_zero_iff.2 hz.1
    exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const (continuous_const.mul Complex.continuous_im))
  have hHconv : Convex ℝ H := by
    rintro z ⟨hz, hz'⟩ w ⟨hw, hw'⟩ s t hs ht hst
    refine ⟨mem_closedBall_zero_iff.1 (convex_closedBall (0 : ℂ) 1
      (mem_closedBall_zero_iff.2 hz) (mem_closedBall_zero_iff.2 hw) hs ht hst), ?_⟩
    simp only [Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul]
    nlinarith [mul_nonneg hs hz', mul_nonneg ht hw']
  have hHint : interior H = {z | ‖z‖ < 1 ∧ 0 < ε * z.im} := by
    refine Subset.antisymm (fun z hz => ⟨?_, ?_⟩)
      (interior_maximal (fun z hz => ⟨hz.1.le, hz.2.le⟩)
        ((isOpen_lt continuous_norm continuous_const).inter
          (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im))))
    · have h := interior_mono (fun w (hw : w ∈ H) => mem_closedBall_zero_iff.2 hw.1) hz
      rwa [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at h
    · refine lt_of_le_of_ne (interior_subset hz).2 fun h => ?_
      have hcont : Continuous fun t : ℝ => z - (t : ℂ) * ((ε : ℂ) * Complex.I) := by fun_prop
      have hev : ∀ᶠ t : ℝ in 𝓝 0, z - (t : ℂ) * ((ε : ℂ) * Complex.I) ∈ H :=
        hcont.continuousAt.preimage_mem_nhds (by simpa using mem_interior_iff_mem_nhds.1 hz)
      obtain ⟨t, ht, ht0⟩ :=
        ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
      have h1 := ht.2
      simp only [Complex.sub_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, mul_sub,
        ← h] at h1
      have h2 : 0 < t * (ε * ε) := mul_pos ht0 (mul_self_pos.2 hε0)
      linarith
  have hHne : (interior H).Nonempty := by
    rw [hHint]
    refine ⟨((ε / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
    · rcases hε with rfl | rfl <;> norm_num
    · rcases hε with rfl | rfl <;> norm_num
  -- its boundary
  set J := frontier H with hJ
  have hJmem : ∀ z, z ∈ J ↔ z ∈ H ∧ (z.im = 0 ∨ ‖z‖ = 1) := by
    intro z
    rw [hJ, frontier, hHc.isClosed.closure_eq, hHint]
    refine ⟨fun ⟨hz, hz'⟩ => ⟨hz, ?_⟩, fun ⟨hz, hz'⟩ => ⟨hz, fun h => ?_⟩⟩
    · by_contra hcon
      push Not at hcon
      exact hz' ⟨lt_of_le_of_ne hz.1 hcon.2,
        lt_of_le_of_ne hz.2 (mul_ne_zero hε0 hcon.1).symm⟩
    · rcases hz' with e | e
      · exact h.2.ne' (by rw [e, mul_zero])
      · exact h.1.ne e
  have hre : ∀ z ∈ H, z.re ∈ Icc (-1 : ℝ) 1 := fun z hz =>
    abs_le.1 ((Complex.abs_re_le_norm z).trans hz.1)
  -- the map of the boundary
  set w : ℝ → ℝ := fun x => (c * (1 - x) + d * (1 + x)) / 2 with hw
  have hwc : Continuous w := by fun_prop
  have hwinj : Function.Injective w := fun x y h => by
    have : (d - c) * (x - y) = 0 := by simp only [hw] at h; linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hcd0.symm))
  have hwIcc : ∀ x ∈ Icc (-1 : ℝ) 1, w x ∈ Icc D.a D.b := fun x hx => by
    have h1 : 0 ≤ 1 - x := by linarith [hx.2]
    have h2 : 0 ≤ 1 + x := by linarith [hx.1]
    have := mul_le_mul_of_nonneg_right D.lt.le h1
    have := mul_le_mul_of_nonneg_right D.lt.le h2
    rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [hw] <;> constructor <;> linarith
  have hwsurj : ∀ t ∈ Icc D.a D.b, ∃ x ∈ Icc (-1 : ℝ) 1, w x = t := by
    intro t ht
    have hdc : (0 : ℝ) < D.b - D.a := by linarith [D.lt]
    obtain ⟨r, hr⟩ : ∃ r, r * (D.b - D.a) = 2 * t - D.a - D.b := ⟨_, div_mul_cancel₀ _ hdc.ne'⟩
    have hr1 : r ∈ Icc (-1 : ℝ) 1 :=
      ⟨le_of_mul_le_mul_right (by linarith [ht.1]) hdc,
        le_of_mul_le_mul_right (by linarith [ht.2]) hdc⟩
    rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨r, hr1, by simp only [hw]; linarith⟩
    · exact ⟨-r, ⟨by linarith [hr1.2], by linarith [hr1.1]⟩, by simp only [hw]; linarith⟩
  set f₀ : ℂ → ℂ := fun z => sideArc D.k (w z.re) with hf₀
  set f₁ : ℂ → ℂ := fun z => AffineMap.lineMap (sideArc D.k c) (sideArc D.k d) ((z.re + 1) / 2)
    with hf₁
  have hends : segment ℝ (sideArc D.k c) (sideArc D.k d) = segment ℝ D.left D.right := by
    rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact segment_symm ℝ _ _
  have hf₁seg : ∀ z ∈ H, f₁ z ∈ segment ℝ D.left D.right := by
    intro z hz
    rw [← hends, segment_eq_image_lineMap]
    exact mem_image_of_mem _ ⟨by linarith [(hre z hz).1], by linarith [(hre z hz).2]⟩
  have hne : sideArc D.k c ≠ sideArc D.k d := fun e => hcd0 (sideArc_injective D.k e)
  have hagree : ∀ z ∈ H, z.im = 0 → ‖z‖ = 1 → f₀ z = f₁ z := by
    intro z hz hzi hzn
    have hzr : z.re = 1 ∨ z.re = -1 := by
      have h := Complex.normSq_eq_norm_sq z
      rw [Complex.normSq_apply, hzn, hzi] at h
      exact mul_self_eq_one_iff.1 (by linarith)
    rcases hzr with e | e <;> simp only [hf₀, hf₁, hw, e] <;> norm_num
  set k : ℂ → ℂ := fun z => if z.im = 0 then f₀ z else f₁ z with hk
  have hk₀ : ∀ z, z.im = 0 → k z = f₀ z := fun z hz => if_pos hz
  have hk₁ : ∀ z ∈ H, ‖z‖ = 1 → k z = f₁ z := by
    intro z hz hzn
    by_cases hzi : z.im = 0
    · rw [hk₀ z hzi, hagree z hz hzi hzn]
    · exact if_neg hzi
  have hkc : ContinuousOn k J := by
    have hJ' : J = (H ∩ {z | z.im = 0}) ∪ (H ∩ {z | ‖z‖ = 1}) := by
      ext z
      rw [hJmem, mem_union]
      exact ⟨fun ⟨h, e⟩ => e.imp (fun e => ⟨h, e⟩) fun e => ⟨h, e⟩,
        fun e => e.elim (fun e => ⟨e.1, Or.inl e.2⟩) fun e => ⟨e.1, Or.inr e.2⟩⟩
    rw [hJ']
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (hHc.isClosed.inter (isClosed_eq Complex.continuous_im continuous_const))
      (hHc.isClosed.inter (isClosed_eq continuous_norm continuous_const))
    · exact (((continuous_sideArc D.k).comp (hwc.comp Complex.continuous_re)).continuousOn).congr
        fun z hz => hk₀ z hz.2
    · have : Continuous f₁ := (AffineMap.lineMap_continuous).comp (by fun_prop)
      exact this.continuousOn.congr fun z hz => hk₁ z hz.1 hz.2
  -- the two parts of the boundary have the same real part only at the same point
  have him : ∀ z ∈ H, ∀ z' ∈ H, ‖z‖ = 1 → ‖z'‖ = 1 → z.re = z'.re → z = z' := by
    intro z hz z' hz' hn hn' hr
    have h1 := Complex.normSq_eq_norm_sq z
    have h2 := Complex.normSq_eq_norm_sq z'
    rw [Complex.normSq_apply, hn, hr] at h1
    rw [Complex.normSq_apply, hn'] at h2
    have h3 := hz.2
    have h4 := hz'.2
    refine Complex.ext hr ?_
    rcases mul_self_eq_mul_self_iff.1 (by linarith : z.im * z.im = z'.im * z'.im) with e | e
    · exact e
    · rcases hε with rfl | rfl <;> linarith
  have hf₁inj : ∀ z z', f₁ z = f₁ z' → z.re = z'.re := fun z z' e => by
    linarith [AffineMap.lineMap_injective ℝ hne e]
  have hkinj : InjOn k J := by
    have hcross : ∀ z ∈ J, ∀ z' ∈ J, z.im = 0 → ‖z'‖ = 1 → k z = k z' → z = z' := by
      intro z hz z' hz' hzi hn' e
      have hzH := ((hJmem z).1 hz).1
      have hz'H := ((hJmem z').1 hz').1
      have hmem : f₀ z ∈ D.arc ∩ segment ℝ D.left D.right := by
        refine ⟨⟨_, hwIcc _ (hre z hzH), rfl⟩, ?_⟩
        rw [← hk₀ z hzi, e, hk₁ z' hz'H hn']
        exact hf₁seg z' hz'H
      rw [D.arc_inter_chord] at hmem
      have hzr : z.re = -1 ∨ z.re = 1 := by
        have hw1 : w z.re = c ∨ w z.re = d := by
          rcases hmem with e' | e' <;> have e'' := sideArc_injective D.k e' <;>
            rcases hcd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, e'']
        rcases hw1 with e' | e'
        · exact Or.inl (hwinj (e'.trans (by simp only [hw]; ring)))
        · exact Or.inr (hwinj (e'.trans (by simp only [hw]; ring)))
      have hzn : ‖z‖ = 1 := by
        rw [show z = (z.re : ℂ) from Complex.ext rfl hzi, Complex.norm_real, Real.norm_eq_abs]
        rcases hzr with e' | e' <;> simp [e']
      refine him z hzH z' hz'H hzn hn' (hf₁inj z z' ?_)
      rw [← hagree z hzH hzi hzn, ← hk₀ z hzi, e, hk₁ z' hz'H hn']
    intro z hz z' hz' e
    rcases ((hJmem z).1 hz).2 with hzi | hn <;> rcases ((hJmem z').1 hz').2 with hzi' | hn'
    · rw [hk₀ z hzi, hk₀ z' hzi'] at e
      exact Complex.ext (hwinj (sideArc_injective D.k e)) (hzi.trans hzi'.symm)
    · exact hcross z hz z' hz' hzi hn' e
    · exact (hcross z' hz' z hz hzi' hn e.symm).symm
    · rw [hk₁ z ((hJmem z).1 hz).1 hn, hk₁ z' ((hJmem z').1 hz').1 hn'] at e
      exact him z ((hJmem z).1 hz).1 z' ((hJmem z').1 hz').1 hn hn' (hf₁inj z z' e)
  have hkimg : k '' J = D.arc ∪ segment ℝ D.left D.right := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      rcases ((hJmem z).1 hz).2 with e | e
      · rw [hk₀ z e]
        exact Or.inl ⟨_, hwIcc _ (hre z ((hJmem z).1 hz).1), rfl⟩
      · rw [hk₁ z ((hJmem z).1 hz).1 e]
        exact Or.inr (hf₁seg z ((hJmem z).1 hz).1)
    · rintro y (⟨t, ht, rfl⟩ | hy)
      · obtain ⟨x, hx, rfl⟩ := hwsurj t ht
        refine ⟨x, (hJmem _).2 ⟨⟨?_, by simp⟩, Or.inl (Complex.ofReal_im x)⟩, ?_⟩
        · rw [Complex.norm_real, Real.norm_eq_abs]
          exact abs_le.2 hx
        · rw [hk₀ _ (Complex.ofReal_im x)]
          simp [hf₀]
      · rw [← hends, segment_eq_image_lineMap] at hy
        obtain ⟨l, hl, rfl⟩ := hy
        obtain ⟨x, hx, hlx⟩ : ∃ x ∈ Icc (-1 : ℝ) 1, (x + 1) / 2 = l :=
          ⟨2 * l - 1, ⟨by linarith [hl.1], by linarith [hl.2]⟩, by ring⟩
        have hx2 : 0 ≤ 1 - x * x := by nlinarith [hx.1, hx.2]
        set y : ℂ := ⟨x, ε * Real.sqrt (1 - x * x)⟩ with hy
        have hyn : ‖y‖ = 1 := by
          rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]
          simp only [hy]
          have := Real.mul_self_sqrt hx2
          rcases hε with rfl | rfl <;> linarith
        have hyH : y ∈ H := by
          refine ⟨hyn.le, ?_⟩
          simp only [hy]
          rcases hε with rfl | rfl <;> simp
        refine ⟨y, (hJmem y).2 ⟨hyH, Or.inr hyn⟩, ?_⟩
        rw [hk₁ y hyH hyn]
        simp [hf₁, hy, hlx]
  -- the Schoenflies extension
  obtain ⟨hJD, hcellD, hinsD⟩ := D.cell_boundary
  obtain ⟨h, hhc, hhi, himg, heq⟩ := Jordan.exists_homeomorph_cell
    (Jordan.isJordanCurve_frontier_of_convex hHconv hHc hHne) hJD hkc hkinj hkimg
  rw [Jordan.cell_frontier_of_convex hHconv hHc hHne] at hhc hhi himg
  rw [hcellD] at himg
  refine ⟨h, hhc, hhi, himg, fun x hx => ?_, fun z hz hz' => ?_, fun z hz hz' => ?_⟩
  · have hxJ : (x : ℂ) ∈ J := (hJmem _).2 ⟨⟨by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.2 hx, by simp⟩,
      Or.inl (Complex.ofReal_im x)⟩
    rw [heq hxJ, hk₀ _ (Complex.ofReal_im x)]
    simp [hf₀, hw]
  · have hzH : z ∈ H := ⟨hz.le, hz'⟩
    rw [heq ((hJmem z).2 ⟨hzH, Or.inr hz⟩), hk₁ z hzH hz]
    exact hf₁seg z hzH
  · have hzH : z ∈ H := ⟨hz.le, hz'.le⟩
    by_contra hcon
    have hb : h z ∈ k '' J := by
      rw [hkimg]
      exact D.mem_boundary_of_notMem_interior (himg ▸ mem_image_of_mem h hzH) hcon
    obtain ⟨y, hy, hye⟩ := hb
    have hyz : y = z := hhi ((hJmem y).1 hy).1 hzH ((heq hy).trans hye)
    subst hyz
    rcases ((hJmem y).1 hy).2 with e | e
    · exact hz'.ne' (by rw [e, mul_zero])
    · exact hz.ne e

end CapData

end Surface.TriangleDisc
