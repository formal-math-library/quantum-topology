/-
The solid handles of a handlebody on both faces of the cube.
-/
import Canon.Lemmas.FiniteTypeFoundations.HandlebodyHomology
import Canon.Lemmas.FiniteTypeFoundations.StandardHandlebody
import Canon.Lemmas.FiniteTypeFoundations.Topology.Dig
import Canon.Lemmas.FiniteTypeFoundations.Topology.ModelPieces
import Canon.StatementNotions.PresentedCobordism

/-!
# Solid handles

The handlebody `M_{s,t}` is the cube with one solid handle for each arc of a tangle with standard
ends.  A handle is parametrised by the parameter of its arc and a disc coordinate, and meets the
cube in the discs about the two ends of the arc.

## Main results

* `StatementNotions.FrontSurgery.mem_baseHandlebody_iff`: the cube and the handles cover.
* `StatementNotions.FrontSurgery.overArc_inj`: the handles are parametrised injectively.
* `StatementNotions.FrontSurgery.eq_end_of_overArc_mem`: a handle meets the cube at its ends.
-/

open Set FiniteTypeFoundations
open scoped Real

noncomputable section

namespace StatementNotions.FrontSurgery

variable {n s t : ℕ}

theorem radius_pos {w : ℂ} (hw : ‖w‖ ≤ 1) : 0 < 1 / 4 + w.im / 12 := by
  linarith [(abs_le.1 ((Complex.abs_im_le_norm w).trans hw)).1]

theorem handleCoord_solidHandlePoint (i : Fin n) (x : ℝ) (w : ℂ) :
    handleCoord n i (solidHandlePoint i x w) = (1 / 4 + w.im / 12) * Real.cos (π * x) := by
  rw [solidHandlePoint, handleCoord_handlePoint, sub_self, add_zero]

theorem radius_solidHandlePoint (i : Fin n) (x : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    √(handleCoord n i (solidHandlePoint i x w) ^ 2 + solidHandlePoint i x w 2 ^ 2) =
      1 / 4 + w.im / 12 := by
  rw [handleCoord_solidHandlePoint,
    show solidHandlePoint i x w 2 = (1 / 4 + w.im / 12) * Real.sin (π * x) from rfl, mul_pow,
    mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq (radius_pos hw).le]

theorem coreDistSq_solidHandlePoint_le (i : Fin n) (x : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    coreDistSq n i (solidHandlePoint i x w) ≤ (1 / 12) ^ 2 := by
  have h : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
    have := Complex.sq_norm w
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg w]
  rw [coreDistSq, radius_solidHandlePoint i x hw,
    show solidHandlePoint i x w 1 = -(w.re / 12) from rfl]
  linarith

/-- The parameters of a solid handle are determined by the point. -/
theorem solidHandlePoint_inj {i j : Fin n} {x y : ℝ} {w v : ℂ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (hw : ‖w‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (h : solidHandlePoint i x w = solidHandlePoint j y v) : i = j ∧ x = y ∧ w = v := by
  obtain rfl : i = j := handle_unique (coreDistSq_solidHandlePoint_le i x hw)
    (h ▸ coreDistSq_solidHandlePoint_le j y hv)
  have him : w.im = v.im := by
    have := (radius_solidHandlePoint i x hw).symm.trans
      ((congrArg (fun q => √(handleCoord n i q ^ 2 + q 2 ^ 2)) h).trans
        (radius_solidHandlePoint i y hv))
    linarith
  have hre : -(w.re / 12) = -(v.re / 12) := congrArg (fun q : Space => q 1) h
  refine ⟨rfl, ?_, Complex.ext (by linarith) him⟩
  have := congrArg (handleCoord n i) h
  rw [handleCoord_solidHandlePoint, handleCoord_solidHandlePoint, him] at this
  exact mul_left_cancel₀ Real.pi_ne_zero (Real.injOn_cos
    ⟨mul_nonneg Real.pi_pos.le hx.1, mul_le_of_le_one_right Real.pi_pos.le hx.2⟩
    ⟨mul_nonneg Real.pi_pos.le hy.1, mul_le_of_le_one_right Real.pi_pos.le hy.2⟩
    (mul_left_cancel₀ (radius_pos hv).ne' this))

/-- The parametrisation covers the solid handles. -/
theorem exists_solidHandlePoint {i : Fin n} {q : Space} (h0 : 0 ≤ q 2)
    (hi : coreDistSq n i q ≤ (1 / 12) ^ 2) :
    ∃ x ∈ Icc (0 : ℝ) 1, ∃ w : ℂ, ‖w‖ ≤ 1 ∧ solidHandlePoint i x w = q := by
  set r := √(handleCoord n i q ^ 2 + q 2 ^ 2) with hr
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (bounds_of_coreDistSq_le hi).1
  have hsq : r ^ 2 = handleCoord n i q ^ 2 + q 2 ^ 2 := Real.sq_sqrt (by positivity)
  have hc : |handleCoord n i q / r| ≤ 1 := by
    rw [abs_div, abs_of_pos hr0, div_le_one hr0]
    exact Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  refine ⟨Real.arccos (handleCoord n i q / r) / π,
    ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
      (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)⟩,
    ⟨-(12 * q 1), 12 * (r - 1 / 4)⟩, ?_, ?_⟩
  · rw [Complex.norm_def, Complex.normSq_mk]
    have : (r - 1 / 4) ^ 2 + q 1 ^ 2 ≤ (1 / 12) ^ 2 := hi
    exact Real.sqrt_le_one.2 (by linarith)
  · have h2 : √(1 - (handleCoord n i q / r) ^ 2) = q 2 / r := by
      rw [show 1 - (handleCoord n i q / r) ^ 2 = (q 2 / r) ^ 2 by field_simp; linarith,
        Real.sqrt_sq (div_nonneg h0 hr0.le)]
    rw [solidHandlePoint, mul_div_cancel₀ _ Real.pi_ne_zero,
      Real.cos_arccos (abs_le.1 hc).1 (abs_le.1 hc).2, Real.sin_arccos, h2]
    conv_rhs => rw [← handlePoint_handleCoord i q]
    congr 1 <;> field_simp <;> ring

theorem solidHandlePoint_mem (i : Fin n) {x : ℝ} {w : ℂ} (hx : x ∈ Icc (0 : ℝ) 1) (hw : ‖w‖ ≤ 1) :
    solidHandlePoint i x w ∈ standardHandlebody n := by
  have hi := coreDistSq_solidHandlePoint_le i x hw
  have h0 := abs_handleCoord_le_of_coreDistSq_le hi
  exact ⟨(abs_zero_lt_one (lt_of_le_of_lt h0 (by norm_num))).le,
    (bounds_of_coreDistSq_le hi).2.2.trans (by norm_num), Or.inr ⟨mul_nonneg (radius_pos hw).le
      (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx.1)
        (mul_le_of_le_one_right Real.pi_pos.le hx.2)), i, hi⟩⟩

theorem continuous_solidHandlePoint (i : Fin n) :
    Continuous fun p : ℝ × ℂ => solidHandlePoint i p.1 p.2 := by
  unfold solidHandlePoint handlePoint
  have h1 : Continuous fun p : ℝ × ℂ => p.2.re := Complex.continuous_re.comp continuous_snd
  have h2 : Continuous fun p : ℝ × ℂ => p.2.im := Complex.continuous_im.comp continuous_snd
  fun_prop

theorem continuous_overArc (a : ArcIndex t s) : Continuous fun p : ℝ × ℂ => overArc a p.1 p.2 := by
  rcases a with i | i
  · exact ((continuous_solidHandlePoint i).comp
      ((continuous_const.sub continuous_fst).prodMk continuous_snd)).add continuous_const
  · have : Continuous mirrored := by unfold mirrored; fun_prop
    exact (this.comp (continuous_solidHandlePoint i)).sub continuous_const

/-- A handle stands on the face on which its arc ends. -/
theorem overArc_apply_two (a : ArcIndex t s) (u : ℝ) (w : ℂ) :
    overArc a u w 2 = faceHeight a.isTop * (1 + (1 / 4 + w.im / 12) * Real.sin (π * u)) := by
  rcases a with i | i
  · show (1 / 4 + w.im / 12) * Real.sin (π * (1 - u)) + 1 = 1 * _
    rw [mul_sub, mul_one, Real.sin_pi_sub]
    ring
  · show -((1 / 4 + w.im / 12) * Real.sin (π * u)) - 1 = -1 * _
    ring

/-- A handle begins and ends in the discs about the ends of its arc. -/
theorem overArc_end (a : ArcIndex t s) (b : Bool) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    overArc a (if b then 1 else 0) w = endPoint a b w := by
  rcases a with i | i
  · rw [endPoint_inl, coe_footFacePoint _ _ _ hw]
    cases b <;>
      refine eq_iff_coord.2 ⟨?_, ?_, ?_⟩ <;>
      simp [overArc, solidHandlePoint, handlePoint, vertical, faceHeight]
  · rw [endPoint_inr, coe_footFacePoint _ _ _ hw]
    cases b <;>
      refine eq_iff_coord.2 ⟨?_, ?_, ?_⟩ <;>
      simp [overArc, solidHandlePoint, handlePoint, vertical, faceHeight, mirrored]

/-- A handle meets the cube at its ends only. -/
theorem eq_end_of_overArc_mem {a : ArcIndex t s} {u : ℝ} {w : ℂ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hw : ‖w‖ ≤ 1) (h : overArc a u w ∈ standardCube) : u = 0 ∨ u = 1 := by
  by_contra hc
  push Not at hc
  have hs : 0 < Real.sin (π * u) := Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos (lt_of_le_of_ne hu.1 hc.1.symm))
    (mul_lt_of_lt_one_right Real.pi_pos (lt_of_le_of_ne hu.2 hc.2))
  have h2 := h.2.2
  have hp := mul_pos (radius_pos hw) hs
  rw [overArc_apply_two, abs_mul] at h2
  have h1 : |faceHeight a.isTop| = 1 := by cases a.isTop <;> simp [faceHeight]
  rw [h1, one_mul, abs_of_pos (by linarith)] at h2
  linarith

/-- The handles are parametrised injectively. -/
theorem overArc_inj {a b : ArcIndex t s} {x y : ℝ} {w v : ℂ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (hw : ‖w‖ ≤ 1) (hv : ‖v‖ ≤ 1) (h : overArc a x w = overArc b y v) :
    a = b ∧ x = y ∧ w = v := by
  have hpos : ∀ {u : ℝ} {z : ℂ}, u ∈ Icc (0 : ℝ) 1 → ‖z‖ ≤ 1 →
      0 ≤ (1 / 4 + z.im / 12) * Real.sin (π * u) := fun hu hz =>
    mul_nonneg (radius_pos hz).le (Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg Real.pi_pos.le hu.1) (mul_le_of_le_one_right Real.pi_pos.le hu.2))
  have h2 := congrArg (fun q : Space => q 2) h
  simp only [overArc_apply_two] at h2
  rcases a with i | i <;> rcases b with j | j
  · obtain ⟨rfl, h', rfl⟩ := solidHandlePoint_inj ⟨sub_nonneg.2 hx.2, sub_le_self 1 hx.1⟩
      ⟨sub_nonneg.2 hy.2, sub_le_self 1 hy.1⟩ hw hv (add_right_cancel h)
    exact ⟨rfl, by linarith, rfl⟩
  · simp only [ArcIndex.isTop, faceHeight, if_true, Bool.false_eq_true, if_false] at h2
    linarith [hpos hx hw, hpos hy hv]
  · simp only [ArcIndex.isTop, faceHeight, if_true, Bool.false_eq_true, if_false] at h2
    linarith [hpos hx hw, hpos hy hv]
  · have h' : solidHandlePoint i x w = solidHandlePoint j y v := by
      have h' := sub_left_injective h
      obtain ⟨h0, h1, h2⟩ := eq_iff_coord.1 h'
      exact eq_iff_coord.2 ⟨h0, h1, neg_injective h2⟩
    obtain ⟨rfl, rfl, rfl⟩ := solidHandlePoint_inj hx hy hw hv h'
    exact ⟨rfl, rfl, rfl⟩

/-- The handlebody is covered by the cube and the handles. -/
theorem mem_baseHandlebody_iff {q : Space} : q ∈ baseHandlebody s t ↔ q ∈ standardCube ∨
    ∃ (a : ArcIndex t s), ∃ u ∈ Icc (0 : ℝ) 1, ∃ w : ℂ, ‖w‖ ≤ 1 ∧ overArc a u w = q := by
  constructor
  · rintro (⟨p, ⟨h0, h1, h2 | ⟨h2, i, hi⟩⟩, rfl⟩ | ⟨p, ⟨h0, h1, h2 | ⟨h2, i, hi⟩⟩, rfl⟩)
    · refine Or.inl ⟨?_, ?_, ?_⟩
      · simpa [vertical] using h0
      · simpa [vertical] using h1
      · show |p 2 + 1| ≤ 1
        exact abs_le.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩
    · obtain ⟨x, hx, w, hw, rfl⟩ := exists_solidHandlePoint h2 hi
      exact Or.inr ⟨.inl i, 1 - x, ⟨sub_nonneg.2 hx.2, sub_le_self 1 hx.1⟩, w, hw,
        congrArg (fun y => solidHandlePoint i y w + vertical) (sub_sub_cancel 1 x)⟩
    · refine Or.inl ⟨?_, ?_, ?_⟩
      · simpa [vertical, mirrored] using h0
      · simpa [vertical, mirrored] using h1
      · show |-p 2 - 1| ≤ 1
        exact abs_le.2 ⟨by linarith [h2.2], by linarith [h2.1]⟩
    · obtain ⟨x, hx, w, hw, rfl⟩ := exists_solidHandlePoint h2 hi
      exact Or.inr ⟨.inr i, x, hx, w, hw, rfl⟩
  · rintro (⟨h0, h1, h2⟩ | ⟨i | i, u, hu, w, hw, rfl⟩)
    · refine Or.inl ⟨q - vertical, ⟨?_, ?_, Or.inl ⟨?_, ?_⟩⟩, sub_add_cancel q vertical⟩
      · simpa [vertical] using h0
      · simpa [vertical] using h1
      · show -2 ≤ q 2 - 1
        linarith [(abs_le.1 h2).1]
      · show q 2 - 1 ≤ 0
        linarith [(abs_le.1 h2).2]
    · exact Or.inl ⟨_, solidHandlePoint_mem i ⟨sub_nonneg.2 hu.2, sub_le_self 1 hu.1⟩ hw, rfl⟩
    · exact Or.inr ⟨_, solidHandlePoint_mem i hu hw, rfl⟩

theorem isCompact_baseHandlebody (s t : ℕ) : IsCompact (baseHandlebody s t) := by
  have : Continuous mirrored := by unfold mirrored; fun_prop
  exact ((isCompact_standardHandlebody t).image (continuous_id.add continuous_const)).union
    ((isCompact_standardHandlebody s).image (this.sub continuous_const))

instance (s t : ℕ) : CompactSpace (baseHandlebody s t) :=
  isCompact_iff_compactSpace.1 (isCompact_baseHandlebody s t)

end StatementNotions.FrontSurgery

end
