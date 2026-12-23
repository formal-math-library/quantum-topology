/-
The smooth model handlebody is the standard handlebody up to homeomorphism.
-/
import Canon.Manifold3.SmoothHandlebody
import Canon.Lemmas.Manifold3.HandlebodyFrontierPush
import Canon.Lemmas.Manifold3.HandlebodySurface
import Canon.Lemmas.Surface.StandardModel

/-!
# The smooth model of a handlebody

The smooth model `smoothHandlebody g` lies between two sheets over a disc with holes, its
thickness tending to zero at the rim. The standard handlebody is the product of such a disc with
an interval. Near the rim a triangle of the first is carried radially onto a square of the
second, so the two are homeomorphic with boundary going to boundary.

## Main results

* `Manifold3.frontier_smoothHandlebody`: the frontier of the smooth model is where equality
  holds in its definition;
* `Manifold3.exists_homeomorph_smoothHandlebody_handlebody`: the homeomorphism.
-/

noncomputable section

open Set Metric Filter
open scoped Topology

namespace Manifold3

namespace SmoothModel

open FrontierPush

/-- Moving along the field by an amount that stays in the collar changes the capped distance to
the boundary by that amount and keeps the field. -/
theorem shift_spec {g : ℕ} {z : ℂ} (hz : z ∈ discWithHoles g) (hd : depth g z < 1 / 20) {s : ℝ}
    (hs₁ : depth g z - 1 / 20 ≤ s) (hs₂ : s ≤ depth g z) :
    z + (s : ℂ) * field g z ∈ discWithHoles g ∧
      depth g (z + (s : ℂ) * field g z) = depth g z - s ∧
      field g (z + (s : ℂ) * field g z) = field g z := by
  have hfar : ∀ {a : ℝ}, 1 / 10 ≤ a → cut a = 0 ∧ deficit a = 0 := fun {a} ha =>
    ⟨max_eq_left ((min_le_right _ _).trans (by linarith)), max_eq_left (by linarith)⟩
  have hcut : ∀ {a : ℝ}, a ≤ 1 / 20 → cut a = 1 := fun {a} ha => by
    rw [cut, clamp, min_eq_left (by linarith), max_eq_right zero_le_one]
  have hdef : ∀ {a : ℝ}, a ≤ 1 / 20 → deficit a = 1 / 20 - a := fun {a} ha =>
    max_eq_right (by linarith)
  -- near the outer circle, and near the circle of one hole
  have houter : ∀ w : ℂ, (g : ℝ) + 19 / 20 ≤ ‖w‖ → ‖w‖ ≤ g + 1 →
      w ∈ discWithHoles g ∧ depth g w = g + 1 - ‖w‖ ∧
        field g w = ((1 / ‖w‖ : ℝ) : ℂ) * w := fun w h1 h2 => by
    have hk : ∀ k < g, 1 / 10 ≤ ‖w - k‖ - 1 / 4 := fun k hk => by
      have h3 := norm_natCast_le hk
      have h4 : ‖w‖ ≤ ‖w - k‖ + ‖(k : ℂ)‖ := by simpa using norm_add_le (w - k) (k : ℂ)
      linarith
    refine ⟨⟨h2, fun k hk' => by linarith [hk k hk']⟩, ?_, ?_⟩
    · rw [depth, Finset.sum_eq_zero fun k hk' => (hfar (hk k (Finset.mem_range.1 hk'))).2,
        add_zero, hdef (by linarith)]
      ring
    · rw [field, Finset.sum_eq_zero fun k hk' => by
        rw [(hfar (hk k (Finset.mem_range.1 hk'))).1]; simp, add_zero, hcut (by linarith),
        max_eq_left (by linarith [g.cast_nonneg (α := ℝ)])]
  have hhole : ∀ k < g, ∀ w : ℂ, 1 / 4 ≤ ‖w - k‖ → ‖w - k‖ ≤ 3 / 10 →
      w ∈ discWithHoles g ∧ depth g w = ‖w - k‖ - 1 / 4 ∧
        field g w = ((1 / ‖w - k‖ : ℝ) : ℂ) * ((k : ℂ) - w) := fun k hk w h1 h2 => by
    have h3 := norm_natCast_le hk
    have h4 : ‖w‖ ≤ ‖w - k‖ + ‖(k : ℂ)‖ := by simpa using norm_add_le (w - k) (k : ℂ)
    have hout : 1 / 10 ≤ (g : ℝ) + 1 - ‖w‖ := by linarith
    have hoth : ∀ j ∈ Finset.range g, j ≠ k → 1 / 10 ≤ ‖w - j‖ - 1 / 4 := fun j _ hjk => by
      linarith [le_norm_sub_natCast hjk (show ‖w - k‖ ≤ 2 / 5 by linarith)]
    refine ⟨⟨by linarith, fun j hj => ?_⟩, ?_, ?_⟩
    · by_cases hjk : j = k
      · rwa [hjk]
      · linarith [hoth j (Finset.mem_range.2 hj) hjk]
    · rw [depth, (hfar hout).2, Finset.sum_eq_single_of_mem k (Finset.mem_range.2 hk)
        fun j hj hjk => (hfar (hoth j hj hjk)).2, zero_add, hdef (by linarith)]
      ring
    · rw [field, (hfar hout).1, Finset.sum_eq_single_of_mem k (Finset.mem_range.2 hk)
        fun j hj hjk => by rw [(hfar (hoth j hj hjk)).1]; simp, hcut (by linarith),
        max_eq_left (show (1 : ℝ) / 8 ≤ ‖w - k‖ by linarith)]
      simp
  by_cases hnear : (g : ℝ) + 19 / 20 ≤ ‖z‖
  · obtain ⟨-, e1, e2⟩ := houter z hnear hz.1
    have hz0 : (0 : ℝ) < ‖z‖ := by linarith [g.cast_nonneg (α := ℝ)]
    have hw : z + (s : ℂ) * field g z = ((1 + s / ‖z‖ : ℝ) : ℂ) * z := by
      rw [e2]; push_cast; ring
    have hpos : (0 : ℝ) < ‖z‖ + s := by linarith [g.cast_nonneg (α := ℝ), hz.1]
    have hn : ‖z + (s : ℂ) * field g z‖ = ‖z‖ + s := by
      rw [hw, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos, add_mul, one_mul,
        div_mul_cancel₀ _ hz0.ne']
      rw [show 1 + s / ‖z‖ = (‖z‖ + s) / ‖z‖ by field_simp]
      positivity
    obtain ⟨m, d1, d2⟩ := houter _ (by rw [hn]; linarith) (by rw [hn]; linarith)
    refine ⟨m, by rw [d1, hn, e1]; ring, ?_⟩
    rw [d2, hn, e2, ← e2, hw, ← mul_assoc, ← Complex.ofReal_mul, e2]
    congr 2
    field_simp
  · obtain ⟨k, hk, hzk⟩ : ∃ k < g, ‖z - k‖ ≤ 3 / 10 := by
      by_contra! hcon
      have hd0 : deficit ((g : ℝ) + 1 - ‖z‖) = 0 := max_eq_left (by linarith [not_le.1 hnear])
      have : depth g z = 1 / 20 := by
        have hs0 : ∀ k ∈ Finset.range g, deficit (‖z - k‖ - 1 / 4) = 0 := fun k hk =>
          max_eq_left (by linarith [hcon k (Finset.mem_range.1 hk)])
        rw [depth, hd0, Finset.sum_eq_zero hs0]
        ring
      linarith
    obtain ⟨-, e1, e2⟩ := hhole k hk z (hz.2 k hk) hzk
    have hz0 : (0 : ℝ) < ‖z - k‖ := by linarith [hz.2 k hk]
    have hw : z + (s : ℂ) * field g z - k = ((1 - s / ‖z - k‖ : ℝ) : ℂ) * (z - k) := by
      rw [e2]; push_cast; ring
    have hpos : (0 : ℝ) < ‖z - k‖ - s := by linarith
    have hn : ‖z + (s : ℂ) * field g z - k‖ = ‖z - k‖ - s := by
      rw [hw, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos, sub_mul, one_mul,
        div_mul_cancel₀ _ hz0.ne']
      rw [show 1 - s / ‖z - k‖ = (‖z - k‖ - s) / ‖z - k‖ by field_simp]
      positivity
    obtain ⟨m, d1, d2⟩ := hhole k hk _ (by rw [hn]; linarith) (by rw [hn]; linarith)
    refine ⟨m, by rw [d1, hn, e1]; ring, ?_⟩
    rw [d2, hn, show (k : ℂ) - (z + (s : ℂ) * field g z) =
      -(z + (s : ℂ) * field g z - k) by ring, hw, e2,
      show (k : ℂ) - z = -(z - k) by ring, mul_neg, mul_neg, ← mul_assoc, ← Complex.ofReal_mul]
    congr 3
    field_simp

/-- The capped distance vanishes exactly on the boundary of the disc with holes. -/
theorem depth_eq_zero_iff {g : ℕ} {z : ℂ} (hz : z ∈ discWithHoles g) :
    depth g z = 0 ↔ z ∈ frontier (discWithHoles g) := by
  obtain ⟨-, -, h0, -, hend⟩ := depth_spec hz
  refine ⟨fun h => ?_, h0⟩
  have := hend (by linarith)
  rwa [h, Complex.ofReal_zero, zero_mul, add_zero] at this

/-- The field towards the boundary is continuous. -/
theorem continuous_field (g : ℕ) : Continuous (field g) := by
  have h1 : Continuous fun z : ℂ => cut (g + 1 - ‖z‖) / max ‖z‖ (1 / 2) :=
    Continuous.div (by unfold cut clamp; fun_prop) (by fun_prop)
      fun z => (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne'
  have h2 : ∀ k : ℕ, Continuous fun z : ℂ => cut (‖z - k‖ - 1 / 4) / max ‖z - k‖ (1 / 8) :=
    fun k => Continuous.div (by unfold cut clamp; fun_prop) (by fun_prop)
      fun z => (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne'
  unfold field
  fun_prop

/-- How deep a point lies in the collar of the boundary: `1` on the boundary, `0` beyond it. -/
def level (g : ℕ) (z : ℂ) : ℝ := 1 - 20 * depth g z

/-- The level is continuous. -/
theorem continuous_level (g : ℕ) : Continuous (level g) :=
  continuous_const.sub (continuous_const.mul (continuous_depth g))

/-- The level of a point of the disc with holes is between `0` and `1`. -/
theorem level_mem_Icc {g : ℕ} {z : ℂ} (hz : z ∈ discWithHoles g) :
    level g z ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1, -, -, -⟩ := depth_spec hz
  constructor <;> simp only [level] <;> linarith

/-- The level is `1` exactly on the boundary. -/
theorem level_eq_one_iff {g : ℕ} {z : ℂ} (hz : z ∈ discWithHoles g) :
    level g z = 1 ↔ z ∈ frontier (discWithHoles g) := by
  rw [← depth_eq_zero_iff hz, level]
  constructor <;> intro h <;> linarith

/-- The enlargement of the disc with holes: the inner half of the collar is stretched over the
collar, the outer half goes to the outer collar. -/
def enlarge (g : ℕ) (z : ℂ) : ℂ :=
  if level g z ≤ 1 / 2 then z + ((level g z / 20 : ℝ) : ℂ) * field g z
  else HandlebodyBoundary.collar g (z + (depth g z : ℂ) * field g z) (2 - 2 * level g z)

/-- The enlargement is a continuous bijection of the disc with holes onto the enlarged one,
carrying boundary to boundary. -/
theorem enlarge_spec {g : ℕ} (hg : 0 < g) :
    ContinuousOn (enlarge g) (discWithHoles g) ∧
      BijOn (enlarge g) (discWithHoles g) {x | 0 ≤ HandlebodyBoundary.height g x} ∧
      ∀ z ∈ discWithHoles g, HandlebodyBoundary.height g (enlarge g z) = 0 ↔ level g z = 1 := by
  have hfield := continuous_field g
  have hlev := continuous_level g
  have hdep := continuous_depth g
  -- the outer half
  have houter : ∀ z ∈ discWithHoles g, ¬level g z ≤ 1 / 2 →
      z + (depth g z : ℂ) * field g z ∈ frontier (discWithHoles g) ∧
        2 - 2 * level g z ∈ Ico (0 : ℝ) 1 := fun z hz h => by
    have hd : depth g z < 1 / 20 := by simp only [level, not_le] at h; linarith
    obtain ⟨-, -, -, -, hend⟩ := depth_spec hz
    have hl := level_mem_Icc hz
    exact ⟨hend hd, ⟨by linarith [hl.2], by linarith⟩⟩
  -- the inner half
  have hinner : ∀ z ∈ discWithHoles g, 0 < level g z → level g z ≤ 1 / 2 →
      z + ((level g z / 20 : ℝ) : ℂ) * field g z ∈ discWithHoles g ∧
      depth g (z + ((level g z / 20 : ℝ) : ℂ) * field g z) = depth g z - level g z / 20 ∧
      field g (z + ((level g z / 20 : ℝ) : ℂ) * field g z) = field g z := fun z hz h0 h => by
    have hd : depth g z < 1 / 20 := by simp only [level] at h0; linarith
    refine shift_spec hz hd (by linarith [h0]) ?_
    simp only [level] at h ⊢; linarith
  have hmemD : ∀ z ∈ discWithHoles g, (enlarge g z ∈ discWithHoles g ↔ level g z ≤ 1 / 2) := by
    intro z hz
    unfold enlarge
    split <;> rename_i h
    · refine iff_of_true ?_ h
      rcases (level_mem_Icc hz).1.eq_or_lt with h0 | h0
      · simpa [← h0] using hz
      · exact (hinner z hz h0 h).1
    · exact iff_of_false
        (HandlebodyBoundary.collar_mem hg (houter z hz h).1 (houter z hz h).2).2 h
  refine ⟨?_, ⟨fun z hz => ?_, fun z hz z' hz' he => ?_, fun x hx => ?_⟩, fun z hz => ?_⟩
  · refine ContinuousOn.if (fun z hz => ?_) (by fun_prop) ?_
    · have h : level g z = 1 / 2 :=
        frontier_le_subset_eq hlev continuous_const hz.2
      rw [h, show (2 - 2 * (1 / 2 : ℝ)) = 1 by norm_num, HandlebodyBoundary.collar_one,
        show depth g z = 1 / 40 by simp only [level] at h; linarith]
      norm_num
    · exact ((HandlebodyBoundary.continuous_collar g).comp
        ((continuous_id.add (by fun_prop)).prodMk (by fun_prop))).continuousOn
  · by_cases h : level g z ≤ 1 / 2
    · exact (HandlebodyBoundary.height_pos hg ((hmemD z hz).2 h)).le
    · simp only [enlarge, if_neg h]
      exact (HandlebodyBoundary.collar_mem hg (houter z hz h).1 (houter z hz h).2).1
  · by_cases h : level g z ≤ 1 / 2
    · have h' : level g z' ≤ 1 / 2 := (hmemD z' hz').1 (he ▸ (hmemD z hz).2 h)
      simp only [enlarge, if_pos h, if_pos h'] at he
      have hD : ∀ w ∈ discWithHoles g, level g w ≤ 1 / 2 →
          depth g (w + ((level g w / 20 : ℝ) : ℂ) * field g w) = depth g w - level g w / 20 :=
        fun w hw hwl => by
          rcases (level_mem_Icc hw).1.eq_or_lt with h0 | h0
          · simp [← h0]
          · exact (hinner w hw h0 hwl).2.1
      have e1 := congrArg (depth g) he
      rw [hD z hz h, hD z' hz' h'] at e1
      have hl : level g z = level g z' := by simp only [level] at e1 ⊢; linarith
      rcases (level_mem_Icc hz).1.eq_or_lt with h0 | h0
      · simpa [← h0, ← hl] using he
      · have e2 := congrArg (field g) he
        rw [(hinner z hz h0 h).2.2, (hinner z' hz' (hl ▸ h0) h').2.2] at e2
        rw [← hl, ← e2] at he
        exact add_right_cancel he
    · have h' : ¬level g z' ≤ 1 / 2 := fun h' => h ((hmemD z hz).1 (he ▸ (hmemD z' hz').2 h'))
      simp only [enlarge, if_neg h, if_neg h'] at he
      obtain ⟨e1, e2⟩ := HandlebodyBoundary.collar_injective hg (houter z hz h).1
        (houter z' hz' h').1 (houter z hz h).2 (houter z' hz' h').2 he
      have hl : level g z = level g z' := by linarith
      have hd : depth g z = depth g z' := by simp only [level] at hl; linarith
      have hf : ∀ w ∈ discWithHoles g, ¬level g w ≤ 1 / 2 →
          field g (w + (depth g w : ℂ) * field g w) = field g w := fun w hw hwl => by
        have hdw : depth g w < 1 / 20 := by simp only [level, not_le] at hwl; linarith
        exact (shift_spec hw hdw (by linarith) le_rfl).2.2
      have e3 := congrArg (field g) e1
      rw [hf z hz h, hf z' hz' h'] at e3
      rw [← hd, ← e3] at e1
      exact add_right_cancel e1
  · by_cases hxD : x ∈ discWithHoles g
    · obtain ⟨h0, h1, -, -, -⟩ := depth_spec hxD
      set s : ℝ := (1 - 20 * depth g x) / 40 with hs
      rcases h1.eq_or_lt with hd | hd
      · have hl : level g x = 0 := by simp only [level, hd]; norm_num
        exact ⟨x, hxD, by simp [enlarge, hl]⟩
      · obtain ⟨m, d1, d2⟩ := shift_spec hxD hd (s := -s) (by rw [hs]; linarith)
          (by rw [hs]; linarith)
        have hl : level g (x + ((-s : ℝ) : ℂ) * field g x) = 20 * s := by
          simp only [level]; rw [d1, hs]; ring
        refine ⟨_, m, ?_⟩
        rw [enlarge, if_pos (by rw [hl, hs]; linarith), hl, d2]
        push_cast
        ring
    · obtain ⟨b, hb, τ, hτ, rfl⟩ := HandlebodyBoundary.exists_collar_eq hg hx hxD
      have hbD : b ∈ discWithHoles g := (isClosed_discWithHoles g).frontier_subset hb
      have hb0 := (depth_eq_zero_iff hbD).2 hb
      obtain ⟨m, d1, d2⟩ := shift_spec hbD (by rw [hb0]; norm_num) (s := -(τ / 40))
        (by rw [hb0]; linarith [hτ.2]) (by rw [hb0]; linarith [hτ.1])
      rw [hb0] at d1
      refine ⟨_, m, ?_⟩
      have hl : level g (b + ((-(τ / 40) : ℝ) : ℂ) * field g b) = 1 - τ / 2 := by
        simp only [level, d1]; ring
      rw [enlarge, if_neg (by rw [hl]; linarith [hτ.2]), hl, d1, d2]
      congr 1
      · push_cast; ring
      · ring
  · by_cases h : level g z ≤ 1 / 2
    · exact iff_of_false (HandlebodyBoundary.height_pos hg ((hmemD z hz).2 h)).ne' (by linarith)
    · rw [enlarge, if_neg h,
        HandlebodyBoundary.height_collar_eq_zero_iff hg (houter z hz h).1 (houter z hz h).2]
      constructor <;> intro h' <;> linarith

/-- A continuous bijection of the disc with holes onto the disc with holes under the standard
surface, carrying boundary to boundary. -/
theorem exists_planar (g : ℕ) :
    ∃ T : ℂ → ℂ, ContinuousOn T (discWithHoles g) ∧
      BijOn T (discWithHoles g) {w | 0 ≤ Surface.StandardModel.profile g w.re w.im} ∧
      ∀ z ∈ discWithHoles g,
        Surface.StandardModel.profile g (T z).re (T z).im = 0 ↔ level g z = 1 := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · have hp : ∀ w : ℂ, Surface.StandardModel.profile 0 w.re w.im = 1 - ‖w‖ ^ 2 := fun w => by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [Surface.StandardModel.profile]
      ring
    have hD : ∀ w : ℂ, w ∈ discWithHoles 0 ↔ 0 ≤ Surface.StandardModel.profile 0 w.re w.im :=
      fun w => by
        rw [discWithHoles_zero, mem_closedBall_zero_iff, hp, sub_nonneg,
          sq_le_one_iff₀ (norm_nonneg w)]
    refine ⟨id, continuousOn_id, ⟨fun z hz => (hD z).1 hz, injOn_id _,
      fun w hw => ⟨w, (hD w).2 hw, rfl⟩⟩, fun z hz => ?_⟩
    rw [level_eq_one_iff hz, discWithHoles_zero, frontier_closedBall _ one_ne_zero,
      mem_sphere_zero_iff_norm, id, hp, sub_eq_zero, eq_comm, pow_eq_one_iff_of_nonneg
      (norm_nonneg z) two_ne_zero]
  · obtain ⟨hc, hb, h0⟩ := enlarge_spec hg
    refine ⟨fun z => HandlebodyBoundary.toStd g (enlarge g z),
      (HandlebodyBoundary.continuous_toStd g).comp_continuousOn hc,
      ⟨fun z hz => hb.mapsTo hz, fun z hz z' hz' he => hb.injOn hz hz' ?_, fun w hw => ?_⟩, h0⟩
    · simpa [HandlebodyBoundary.ofStd_toStd hg] using
        congrArg (HandlebodyBoundary.ofStd g) he
    · obtain ⟨z, hz, hze⟩ := hb.surjOn (show HandlebodyBoundary.ofStd g w ∈
          {x | 0 ≤ HandlebodyBoundary.height g x} by
        simpa [HandlebodyBoundary.height, HandlebodyBoundary.toStd_ofStd hg] using hw)
      exact ⟨z, hz, by simp only [hze, HandlebodyBoundary.toStd_ofStd hg]⟩

/-- The factor by which a point of the triangle is pushed onto the square. -/
def stretch (a b : ℝ) : ℝ := (a + |b|) / max a |b|

/-- The stretch is between `0` and `2`. -/
theorem stretch_mem_Icc {a : ℝ} (ha : 0 ≤ a) (b : ℝ) : stretch a b ∈ Icc (0 : ℝ) 2 := by
  have hb := abs_nonneg b
  refine ⟨div_nonneg (by linarith) (le_max_of_le_left ha), ?_⟩
  rcases (le_max_of_le_left ha : 0 ≤ max a |b|).eq_or_lt with h | h
  · rw [stretch, ← h, div_zero]; norm_num
  · rw [stretch, div_le_iff₀ h]; linarith [le_max_left a |b|, le_max_right a |b|]

/-- The stretch carries the sum norm to the maximum norm. -/
theorem max_stretch {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    max (stretch a b * a) |stretch a b * b| = a + |b| := by
  rw [abs_mul, abs_of_nonneg (stretch_mem_Icc ha b).1,
    ← mul_max_of_nonneg _ _ (stretch_mem_Icc ha b).1]
  rcases (le_max_of_le_left ha : 0 ≤ max a |b|).eq_or_lt with h | h
  · rw [← h, mul_zero]
    have h1 := le_max_left a |b|
    have h2 := le_max_right a |b|
    linarith [abs_nonneg b]
  · exact div_mul_cancel₀ _ h.ne'

/-- A point multiplied by its stretch depends continuously on it. -/
theorem continuousOn_stretch {X : Type*} [TopologicalSpace X] {S : Set X} {a b : X → ℝ}
    (ha : ContinuousOn a S) (hb : ContinuousOn b S) (ha0 : ∀ x ∈ S, 0 ≤ a x) :
    ContinuousOn (fun x => stretch (a x) (b x) * a x) S ∧
      ContinuousOn (fun x => stretch (a x) (b x) * b x) S := by
  suffices h : ∀ c : X → ℝ, ContinuousOn c S → (∀ x ∈ S, |c x| ≤ max (a x) |b x|) →
      ContinuousOn (fun x => stretch (a x) (b x) * c x) S from
    ⟨h a ha fun x hx => (abs_of_nonneg (ha0 x hx)).le.trans (le_max_left _ _),
      h b hb fun x _ => le_max_right _ _⟩
  intro c hc hcb x hx
  by_cases h : max (a x) |b x| = 0
  · have hcx : c x = 0 := abs_eq_zero.1 (le_antisymm ((hcb x hx).trans h.le) (abs_nonneg _))
    show Tendsto (fun y => stretch (a y) (b y) * c y) (𝓝[S] x) (𝓝 (stretch (a x) (b x) * c x))
    rw [hcx, mul_zero]
    refine squeeze_zero_norm' (a := fun y => 2 * |c y|) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      obtain ⟨h0, h2⟩ := stretch_mem_Icc (ha0 y hy) (b y)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
      exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
    · have := ((hc x hx).abs.const_mul 2 :)
      simpa [ContinuousWithinAt, hcx] using this
  · exact (((ha x hx).add (hb x hx).abs).div ((ha x hx).max (hb x hx).abs) h).mul (hc x hx)

/-- The body under the collar: over a point of level `l` the interval of half width `1 - l`. -/
def body (g : ℕ) : Set (ℂ × ℝ) := {p | p.1 ∈ discWithHoles g ∧ level g p.1 + |p.2| ≤ 1}

/-- The body is compact. -/
theorem isCompact_body (g : ℕ) : IsCompact (body g) := by
  refine ((isCompact_discWithHoles g).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).of_isClosed_subset
    (((isClosed_discWithHoles g).preimage continuous_fst).inter
      (isClosed_le (((continuous_level g).comp continuous_fst).add continuous_snd.abs)
        continuous_const)) fun p hp => ⟨hp.1, abs_le.1 ?_⟩
  linarith [hp.2, (level_mem_Icc hp.1).1]

/-- The map of the body onto the standard handlebody. -/
def toBox (g : ℕ) (p : ℂ × ℝ) : ℂ × ℝ :=
  (p.1 + (((stretch (level g p.1) p.2 * level g p.1 - level g p.1) / 20 : ℝ) : ℂ) * field g p.1,
    (stretch (level g p.1) p.2 * p.2 + 1) / 2)

/-- The body is carried bijectively onto the standard handlebody, its rim onto the frontier. -/
theorem toBox_spec (g : ℕ) :
    ContinuousOn (toBox g) (body g) ∧ BijOn (toBox g) (body g) (handlebody g) ∧
      ∀ p ∈ body g, toBox g p ∈ frontier (handlebody g) ↔ level g p.1 + |p.2| = 1 := by
  have hshift : ∀ p ∈ body g,
      (toBox g p).1 ∈ discWithHoles g ∧
      level g (toBox g p).1 = stretch (level g p.1) p.2 * level g p.1 ∧
      (stretch (level g p.1) p.2 * level g p.1 - level g p.1 ≠ 0 →
        field g (toBox g p).1 = field g p.1) := by
    rintro ⟨z, t⟩ ⟨hz, ht⟩
    obtain ⟨l0, l1⟩ := level_mem_Icc hz
    set k := stretch (level g z) t
    rcases eq_or_ne (k * level g z - level g z) 0 with h0 | h0
    · simp [toBox, k, h0, hz]
      linarith
    · have hd : depth g z < 1 / 20 := by
        by_contra! hd
        obtain ⟨-, h1, -, -, -⟩ := depth_spec hz
        exact h0 (by simp only [level, le_antisymm h1 hd]; ring)
      have hk1 : k * level g z ≤ 1 := by
        have := max_stretch l0 t
        linarith [le_max_left (stretch (level g z) t * level g z) |stretch (level g z) t * t|]
      have hk0 : 0 ≤ k * level g z := mul_nonneg (stretch_mem_Icc l0 t).1 l0
      obtain ⟨m, d1, d2⟩ := shift_spec hz hd (s := (k * level g z - level g z) / 20)
        (by simp only [level] at hk0 ⊢; linarith) (by simp only [level] at hk1 ⊢; linarith)
      refine ⟨m, ?_, fun _ => d2⟩
      show level g (z + (((k * level g z - level g z) / 20 : ℝ) : ℂ) * field g z) = k * level g z
      conv_lhs => rw [level, d1]
      simp only [level]
      ring
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨h1, h2⟩ := continuousOn_stretch (S := body g)
      (a := fun p : ℂ × ℝ => level g p.1) (b := fun p => p.2)
      ((continuous_level g).comp continuous_fst).continuousOn continuous_snd.continuousOn
      fun p hp => (level_mem_Icc hp.1).1
    exact ((continuousOn_fst.add
      ((Complex.continuous_ofReal.comp_continuousOn
        ((h1.sub ((continuous_level g).comp continuous_fst).continuousOn).div_const 20)).mul
        ((continuous_field g).comp continuous_fst).continuousOn))).prodMk
      ((h2.add continuousOn_const).div_const 2)
  · intro p hp
    obtain ⟨m, -, -⟩ := hshift p hp
    have := max_stretch (level_mem_Icc hp.1).1 p.2
    have h2 := abs_le.1 ((le_max_right _ _).trans (this.le.trans hp.2))
    refine ⟨m, ?_, ?_⟩ <;> simp only [toBox] <;> linarith [h2.1, h2.2]
  · intro p hp q hq he
    obtain ⟨-, ep, fp⟩ := hshift p hp
    obtain ⟨-, eq, fq⟩ := hshift q hq
    have hl0p := (level_mem_Icc hp.1).1
    have hl0q := (level_mem_Icc hq.1).1
    have e1 : stretch (level g p.1) p.2 * level g p.1 =
        stretch (level g q.1) q.2 * level g q.1 := by
      rw [← ep, ← eq, congrArg Prod.fst he]
    have e2 : stretch (level g p.1) p.2 * p.2 = stretch (level g q.1) q.2 * q.2 := by
      have := congrArg Prod.snd he
      simp only [toBox] at this
      linarith
    have hN : level g p.1 + |p.2| = level g q.1 + |q.2| := by
      rw [← max_stretch hl0p, ← max_stretch hl0q, e1, e2]
    obtain ⟨hl, ht⟩ : level g p.1 = level g q.1 ∧ p.2 = q.2 := by
      rcases (add_nonneg hl0p (abs_nonneg p.2)).eq_or_lt with h | h
      · have hp0 := (add_eq_zero_iff_of_nonneg hl0p (abs_nonneg p.2)).1 h.symm
        have hq0 := (add_eq_zero_iff_of_nonneg hl0q (abs_nonneg q.2)).1 (hN ▸ h.symm)
        exact ⟨hp0.1.trans hq0.1.symm, (abs_eq_zero.1 hp0.2).trans (abs_eq_zero.1 hq0.2).symm⟩
      · have hkp : 0 < stretch (level g p.1) p.2 := div_pos h (lt_max_iff.2 (by
          by_contra! hc
          linarith [hc.1, hc.2]))
        have hkq : 0 < stretch (level g q.1) q.2 := div_pos (hN ▸ h) (lt_max_iff.2 (by
          by_contra! hc
          linarith [hc.1, hc.2]))
        have hmul : stretch (level g p.1) p.2 * (level g p.1 + |p.2|) =
            stretch (level g q.1) q.2 * (level g q.1 + |q.2|) := by
          rw [mul_add, mul_add, e1, ← abs_of_nonneg hkp.le, ← abs_mul, e2, abs_mul,
            abs_of_nonneg hkq.le]
        rw [hN] at hmul
        have hk := mul_right_cancel₀ (hN ▸ h).ne' hmul
        rw [hk] at e1 e2
        exact ⟨mul_left_cancel₀ hkq.ne' e1, mul_left_cancel₀ hkq.ne' e2⟩
    refine Prod.ext ?_ ht
    have e0 := congrArg Prod.fst he
    rcases eq_or_ne (stretch (level g p.1) p.2 * level g p.1 - level g p.1) 0 with h | h
    · simp only [toBox, ← hl, ← ht, h] at e0
      simpa using e0
    · have e3 : field g p.1 = field g q.1 := by
        rw [← fp h, ← fq (by rwa [← e1, ← hl]), congrArg Prod.fst he]
      simp only [toBox, ← hl, ← ht, ← e3] at e0
      exact add_right_cancel e0
  · rintro ⟨w, u⟩ ⟨hw, hu⟩
    set t' : ℝ := 2 * u - 1
    obtain ⟨l0, l1⟩ := level_mem_Icc hw
    set c : ℝ := max (level g w) |t'| / (level g w + |t'|)
    have ht' : |t'| ≤ 1 := abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hc0 : 0 ≤ c := div_nonneg (le_max_of_le_left l0) (by positivity)
    have hc1 : c ≤ 1 := div_le_one_of_le₀ (max_le (by linarith [abs_nonneg t'])
      (by linarith [abs_nonneg t'])) (by positivity)
    have hsum : c * level g w + |c * t'| = max (level g w) |t'| := by
      rw [abs_mul, abs_of_nonneg hc0, ← mul_add]
      rcases (add_nonneg l0 (abs_nonneg t')).eq_or_lt with h | h
      · obtain ⟨a, b⟩ := (add_eq_zero_iff_of_nonneg l0 (abs_nonneg t')).1 h.symm
        simp [a, b]
      · exact div_mul_cancel₀ _ h.ne'
    have hk : stretch (c * level g w) (c * t') * (c * level g w) = level g w ∧
        stretch (c * level g w) (c * t') * (c * t') = t' := by
      rcases (add_nonneg l0 (abs_nonneg t')).eq_or_lt with h | h
      · obtain ⟨a, b⟩ := (add_eq_zero_iff_of_nonneg l0 (abs_nonneg t')).1 h.symm
        rw [abs_eq_zero] at b
        simp [a, b]
      · have hm : 0 < max (level g w) |t'| := by
          rcases (le_max_of_le_left l0 : 0 ≤ max (level g w) |t'|).eq_or_lt with h' | h'
          · linarith [le_max_left (level g w) |t'|, le_max_right (level g w) |t'|]
          · exact h'
        have hcpos : 0 < c := div_pos hm h
        have : stretch (c * level g w) (c * t') = 1 / c := by
          rw [stretch, abs_mul, abs_of_pos hcpos, ← mul_max_of_nonneg _ _ hcpos.le, ← mul_add,
            mul_div_mul_left _ _ hcpos.ne', one_div_div]
        constructor <;> rw [this] <;> field_simp
    rcases eq_or_ne (level g w - c * level g w) 0 with h0 | h0
    · refine ⟨(w, c * t'), ⟨hw, ?_⟩, ?_⟩
      · show level g w + |c * t'| ≤ 1
        have : level g w = c * level g w := by linarith
        rw [this, hsum]
        exact max_le l1 ht'
      · have hl : level g w = c * level g w := by linarith
        have hk1 := hk.1
        have hk2 := hk.2
        rw [← hl] at hk1 hk2
        simp only [toBox, hk1, hk2]
        refine Prod.ext ?_ ?_
        · simp
        · simp only [t']; ring
    · have hd : depth g w < 1 / 20 := by
        by_contra! hd
        obtain ⟨-, h1, -, -, -⟩ := depth_spec hw
        exact h0 (by simp only [level, le_antisymm h1 hd]; ring)
      have hle : c * level g w ≤ level g w := mul_le_of_le_one_left l0 hc1
      have hge : 0 ≤ c * level g w := mul_nonneg hc0 l0
      obtain ⟨m, d1, d2⟩ := shift_spec hw hd (s := -((level g w - c * level g w) / 20))
        (by simp only [level] at hge hle ⊢; linarith)
        (by simp only [level] at hge hle ⊢; linarith [(depth_spec hw).1])
      set z : ℂ := w + ((-((level g w - c * level g w) / 20) : ℝ) : ℂ) * field g w
      have hlz : level g z = c * level g w := by
        simp only [level] at d1 ⊢
        rw [d1]; ring
      refine ⟨(z, c * t'), ⟨m, ?_⟩, ?_⟩
      · show level g z + |c * t'| ≤ 1
        rw [hlz, hsum]
        exact max_le l1 ht'
      · simp only [toBox, hlz, hk.1, hk.2, d2]
        refine Prod.ext ?_ ?_
        · simp only [z]; push_cast; ring
        · simp only [t']; ring
  · intro p hp
    obtain ⟨m, el, -⟩ := hshift p hp
    have hmax := max_stretch (level_mem_Icc hp.1).1 p.2
    have habs := abs_le.1 ((le_max_right _ _).trans (hmax.le.trans hp.2))
    have hle := (le_max_left _ _).trans (hmax.le.trans hp.2)
    rw [HandlebodyBoundary.frontier_handlebody_eq]
    simp only [mem_ofPred_eq, m, true_and, ← level_eq_one_iff m, el, ← hmax]
    constructor
    · rintro ⟨-, h | h | h⟩
      · refine le_antisymm (max_le hle (abs_le.2 habs)) (le_max_of_le_right ?_)
        simp only [toBox] at h
        rw [show stretch (level g p.1) p.2 * p.2 = -1 by linarith]
        norm_num
      · refine le_antisymm (max_le hle (abs_le.2 habs)) (le_max_of_le_right ?_)
        simp only [toBox] at h
        rw [show stretch (level g p.1) p.2 * p.2 = 1 by linarith]
        norm_num
      · exact le_antisymm (max_le hle (abs_le.2 habs)) (le_max_of_le_left h.ge)
    · intro h
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp only [toBox]; linarith [habs.1]
      · simp only [toBox]; linarith [habs.2]
      · rcases max_choice (stretch (level g p.1) p.2 * level g p.1)
            |stretch (level g p.1) p.2 * p.2| with h' | h'
        · exact Or.inr (Or.inr (h'.symm.trans h))
        · rcases (abs_eq (zero_le_one : (0 : ℝ) ≤ 1)).1 (h'.symm.trans h) with h'' | h''
          · exact Or.inr (Or.inl (by simp only [toBox, h'']; norm_num))
          · exact Or.inl (by simp only [toBox, h'']; norm_num)

end SmoothModel

/-- The frontier of the smooth model handlebody is the standard surface. -/
theorem frontier_smoothHandlebody (g : ℕ) :
    frontier (smoothHandlebody g) = Surface.StandardModel.carrier g := by
  let P : EuclideanSpace ℝ (Fin 3) → ℝ := fun q => Surface.StandardModel.profile g (q 0) (q 1)
  have hP : Continuous P := by unfold P Surface.StandardModel.profile; fun_prop
  have h2 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 2 ^ 2 := by fun_prop
  show frontier {q | q 2 ^ 2 ≤ P q} = {q | q 2 ^ 2 = P q}
  refine Subset.antisymm (frontier_le_subset_eq h2 hP) fun q (hq : q 2 ^ 2 = P q) => ?_
  refine ⟨subset_closure hq.le, fun hint => ?_⟩
  let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hint)
  set s : ℝ := if 0 ≤ q 2 then δ / 2 else -(δ / 2)
  have hs : ‖s‖ = δ / 2 := by
    simp only [s]; split <;> simp [abs_of_pos hδ]
  have hmem : q + s • e ∈ {x : EuclideanSpace ℝ (Fin 3) | x 2 ^ 2 ≤ P x} := hball (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hs]
    simp [e]; linarith)
  have hsame : P (q + s • e) = P q := by simp [P, e]
  have hgt : q 2 ^ 2 < (q 2 + s) ^ 2 := by
    simp only [s]; split <;> rename_i h <;> nlinarith
  simp only [mem_ofPred_eq, hsame, ← hq] at hmem
  simp [e] at hmem
  linarith

open SmoothModel in
/-- The smooth model handlebody of genus `g` is homeomorphic to the standard handlebody of genus
`g`, its frontier going onto the frontier. -/
theorem exists_homeomorph_smoothHandlebody_handlebody (g : ℕ) :
    ∃ e : smoothHandlebody g ≃ₜ handlebody g, ∀ x : smoothHandlebody g,
      (x : EuclideanSpace ℝ (Fin 3)) ∈ frontier (smoothHandlebody g) ↔
        (e x : ℂ × ℝ) ∈ frontier (handlebody g) := by
  obtain ⟨T, hTc, hTb, hT0⟩ := exists_planar g
  set P : ℂ → ℝ := fun w => Surface.StandardModel.profile g w.re w.im
  have hP : Continuous P := by unfold P Surface.StandardModel.profile; fun_prop
  set Ψ : ℂ × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun p => !₂[(T p.1).re, (T p.1).im, p.2 / (1 - level g p.1) * √(P (T p.1))]
  have hratio : ∀ p ∈ body g, |p.2 / (1 - level g p.1)| ≤ 1 := fun p hp => by
    have hl := (level_mem_Icc hp.1).2
    rw [abs_div, abs_of_nonneg (show 0 ≤ 1 - level g p.1 by linarith)]
    exact div_le_one_of_le₀ (by linarith [hp.2]) (by linarith)
  have hsheet : ∀ p ∈ body g,
      (p.2 / (1 - level g p.1) * √(P (T p.1))) ^ 2 =
        (p.2 / (1 - level g p.1)) ^ 2 * P (T p.1) := fun p hp => by
    rw [mul_pow, Real.sq_sqrt (hTb.mapsTo hp.1)]
  have hcoord : ∀ p, (⟨Ψ p 0, Ψ p 1⟩ : ℂ) = T p.1 := fun p => by simp [Ψ]
  have hmaps : MapsTo Ψ (body g) (smoothHandlebody g) := fun p hp => by
    show Ψ p 2 ^ 2 ≤ Surface.StandardModel.profile g (Ψ p 0) (Ψ p 1)
    have h1 : (p.2 / (1 - level g p.1)) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (hratio p hp)
    simpa [Ψ, hsheet p hp] using mul_le_of_le_one_left (hTb.mapsTo hp.1) h1
  have hrim : ∀ p ∈ body g,
      Ψ p ∈ frontier (smoothHandlebody g) ↔ level g p.1 + |p.2| = 1 := fun p hp => by
    rw [frontier_smoothHandlebody]
    show Ψ p 2 ^ 2 = Surface.StandardModel.profile g (Ψ p 0) (Ψ p 1) ↔ _
    rw [show Ψ p 2 = p.2 / (1 - level g p.1) * √(P (T p.1)) by simp [Ψ], hsheet p hp,
      show Surface.StandardModel.profile g (Ψ p 0) (Ψ p 1) = P (T p.1) by simp [Ψ, P],
      mul_left_eq_self₀]
    have hl := (level_mem_Icc hp.1).2
    constructor
    · rintro (h | h)
      · have h' : |p.2 / (1 - level g p.1)| = 1 := by
          rw [← Real.sqrt_sq_eq_abs, h, Real.sqrt_one]
        rw [abs_div, abs_of_nonneg (show 0 ≤ 1 - level g p.1 by linarith)] at h'
        rcases eq_or_ne (1 - level g p.1) 0 with h0 | h0
        · rw [h0, div_zero] at h'; norm_num at h'
        · rw [div_eq_one_iff_eq h0] at h'; linarith
      · have := (hT0 p.1 hp.1).1 h
        linarith [hp.2, abs_nonneg p.2]
    · intro h
      rcases eq_or_ne (1 - level g p.1) 0 with h0 | h0
      · exact Or.inr ((hT0 p.1 hp.1).2 (by linarith))
      · left
        rw [div_pow, ← sq_abs p.2, show |p.2| = 1 - level g p.1 by linarith,
          div_self (pow_ne_zero 2 h0)]
  have hcont : ContinuousOn Ψ (body g) := by
    have hT : ContinuousOn (fun p : ℂ × ℝ => T p.1) (body g) :=
      hTc.comp continuousOn_fst fun p hp => hp.1
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    fin_cases i
    · simpa [Function.comp_def] using Complex.continuous_re.comp_continuousOn hT
    · simpa [Function.comp_def] using Complex.continuous_im.comp_continuousOn hT
    intro p hp
    show ContinuousWithinAt (fun p : ℂ × ℝ => p.2 / (1 - level g p.1) * √(P (T p.1))) (body g) p
    have hsq : ContinuousWithinAt (fun p : ℂ × ℝ => √(P (T p.1))) (body g) p :=
      ((hP.comp_continuousOn hT) p hp).sqrt
    by_cases h0 : 1 - level g p.1 = 0
    · have hz : √(P (T p.1)) = 0 := by
        simp only [P, (hT0 p.1 hp.1).2 (by linarith), Real.sqrt_zero]
      show Tendsto _ _ (𝓝 (p.2 / (1 - level g p.1) * √(P (T p.1))))
      rw [hz, mul_zero]
      refine squeeze_zero_norm' (a := fun q : ℂ × ℝ => √(P (T q.1))) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with q hq
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (hratio q hq)
      · simpa [ContinuousWithinAt, hz] using hsq
    · exact (continuousWithinAt_snd.div (continuousWithinAt_const.sub
        ((continuous_level g).comp continuous_fst).continuousWithinAt) h0).mul hsq
  have hinj : InjOn Ψ (body g) := fun p hp q hq he => by
    have hT : T p.1 = T q.1 := by rw [← hcoord p, ← hcoord q, he]
    have h1 := hTb.injOn hp.1 hq.1 hT
    refine Prod.ext h1 ?_
    have h2 : Ψ p 2 = Ψ q 2 := by rw [he]
    simp [Ψ, ← h1] at h2
    rcases h2 with h2 | h2
    · rcases eq_or_ne (1 - level g p.1) 0 with h0 | h0
      · have hp2 : |p.2| ≤ 0 := by linarith [hp.2]
        have hq2 : |q.2| ≤ 0 := by
          have := hq.2
          rw [← h1] at this
          linarith
        rw [abs_nonpos_iff.1 hp2, abs_nonpos_iff.1 hq2]
      · exact (div_left_inj' h0).1 h2
    · have hl := (hT0 p.1 hp.1).1 (le_antisymm (Real.sqrt_eq_zero'.1 h2) (hTb.mapsTo hp.1))
      have hp2 : |p.2| ≤ 0 := by linarith [hp.2]
      have hq2 : |q.2| ≤ 0 := by
        have := hq.2
        rw [← h1] at this
        linarith
      rw [abs_nonpos_iff.1 hp2, abs_nonpos_iff.1 hq2]
  have hsurj : SurjOn Ψ (body g) (smoothHandlebody g) := fun x hx => by
    have hx' : x 2 ^ 2 ≤ P ⟨x 0, x 1⟩ := hx
    obtain ⟨z, hz, hTz⟩ :=
      hTb.surjOn (show P ⟨x 0, x 1⟩ ≥ 0 from (sq_nonneg _).trans hx')
    have hl := (level_mem_Icc hz).2
    rcases eq_or_ne (P ⟨x 0, x 1⟩) 0 with h0 | h0
    · have hx2 : x 2 = 0 := (pow_eq_zero_iff two_ne_zero).1 (le_antisymm (hx'.trans h0.le)
        (sq_nonneg _))
      refine ⟨(z, 0), ⟨hz, by simpa using hl⟩, ?_⟩
      ext i
      fin_cases i <;> simp [Ψ, hTz, hx2]
    · have hpos : 0 < P ⟨x 0, x 1⟩ := lt_of_le_of_ne ((sq_nonneg _).trans hx') (Ne.symm h0)
      have hl1 : 1 - level g z ≠ 0 := fun h => h0 (by
        have := (hT0 z hz).2 (by linarith)
        rwa [hTz] at this)
      set t := x 2 / √(P ⟨x 0, x 1⟩) * (1 - level g z)
      refine ⟨(z, t), ⟨hz, ?_⟩, ?_⟩
      · have : |x 2 / √(P ⟨x 0, x 1⟩)| ≤ 1 := by
          rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_le_one (Real.sqrt_pos.2 hpos)]
          exact Real.abs_le_sqrt hx'
        have h2 : |t| ≤ 1 - level g z := by
          rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 - level g z by linarith)]
          exact mul_le_of_le_one_left (by linarith) this
        show level g z + |t| ≤ 1
        linarith
      · ext i
        fin_cases i
        · simp [Ψ, hTz]
        · simp [Ψ, hTz]
        · simp [Ψ, hTz, t, mul_div_cancel_right₀ _ hl1, (Real.sqrt_pos.2 hpos).ne']
  obtain ⟨hbc, hbb, hbf⟩ := toBox_spec g
  have : CompactSpace (body g) := isCompact_iff_compactSpace.1 (isCompact_body g)
  let A : body g ≃ smoothHandlebody g :=
    (BijOn.mk hmaps hinj hsurj : BijOn Ψ (body g) (smoothHandlebody g)).equiv Ψ
  let B : body g ≃ handlebody g := hbb.equiv (toBox g)
  let eA : body g ≃ₜ smoothHandlebody g := Continuous.homeoOfEquivCompactToT2 (f := A)
    (hcont.domRestrict.subtype_mk _)
  let eB : body g ≃ₜ handlebody g := Continuous.homeoOfEquivCompactToT2 (f := B)
    (hbc.domRestrict.subtype_mk _)
  refine ⟨eA.symm.trans eB, fun x => ?_⟩
  obtain ⟨p, rfl⟩ := eA.surjective x
  rw [Homeomorph.trans_apply, eA.symm_apply_apply]
  exact (hrim p p.2).trans (hbf p p.2).symm

end Manifold3

end
