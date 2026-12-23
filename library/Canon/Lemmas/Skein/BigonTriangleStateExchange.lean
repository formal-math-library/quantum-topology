/-
The exchange of states for two parallel arcs of the strip without a point of its right edge.
-/
import Canon.Lemmas.Skein.BigonTrianglePair
import Canon.Lemmas.Skein.CapProfile
import Canon.Lemmas.Skein.HalfPlaneBand
import Canon.Lemmas.Skein.ReturnArcValue
import Canon.Lemmas.Skein.TangleEndOrder

/-!
# Exchange of states on a surface with three boundary edges

In the strip `[0, 1] × ℝ` without the point `(1, 1/2)` of its right edge, the chart
`(x₀, x₁) ↦ (x₀ / (1 + x₀), (x₁ + 1) / 2)` of the left edge carries the two standard strands of
the state exchange relation to two arcs across the strip at the levels `0` and `1`, and the
standard cap to an arc that leaves the lower right edge at the level `0`, turns back at the point
`(3/5, 1/2)` and reaches the upper right edge at the level `1`.  The first two are isotopic to two
parallel arcs whose left ends are in positive order, the last to the right cap.  So the state
exchange relation holds for two parallel arcs, and with the height exchange of
`Canon.Lemmas.Skein.BigonTrianglePair` it gives the height exchange for two ends with different
states.

For the states `+` and `-` the height exchange also needs the class of the two caps whose left
cap has the state `-` on its higher and the state `+` on its lower end.  The chart
`(x₀, x₁) ↦ (x₀ / (1 + x₀), 8 x₁)` of the left edge embeds the half-plane in the surface; the
linear map of stated skein modules which it induces carries the value `-r⁻⁵` of the trivial arc
of the half-plane (`Canon.Lemmas.Skein.ReturnArcValue`) to the left cap alone, and the two caps
are the product of the left cap and the right cap.

## Main definitions and statements

* `Skein.BigonTriangle.strandTangle`: the image of the two standard strands, continued to the
  right edges.
* `Skein.BigonTriangle.turnTangle`: the image of the standard cap, continued to the right edges.
* `Skein.BigonTriangle.isStateExchange_strandTangle`: the three tangles are related by an
  exchange of states.
* `Skein.BigonTriangle.mk_pairTangle_twist_neg_pos`: the state exchange relation for two parallel
  arcs whose left ends are in positive order.
* `Skein.BigonTriangle.mk_pairTangle_flat_neg_pos`: the height exchange for two left ends with
  the state `-` at the level `0` and the state `+` at the level `1`.
* `Skein.BigonTriangle.isMarkedEmbedding_leftChart`: a chart of the left edge is an embedding of
  surfaces with boundary.
* `Skein.BigonTriangle.leftCapTangle`, `Skein.BigonTriangle.isotopic_stack_leftCapTangle`: the
  left cap alone, and its stack above the right cap.
* `Skein.BigonTriangle.mk_capTangle_neg_pos`: the two caps with the states `-` and `+` on the
  left cap are `-r⁻⁵` times the right cap.
* `Skein.BigonTriangle.mk_pairTangle_flat_pos_neg`: the height exchange for two left ends with
  the state `+` at the level `0` and the state `-` at the level `1`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

namespace BigonTriangle

/-! ### The two strands -/

/-- The height of the middle line of the upper standard strand over the point `t` of the
segment: `smoothTransition ((1 - 2 t) / (1 - t))`, which is `smoothTransition (1 - x₀)` for
`t = x₀ / (1 + x₀)`.  It is `1` at `t = 0` and `0` for `t ≥ 1 / 2`. -/
def strandHeight (t : ℝ) : ℝ :=
  Real.smoothTransition ((1 - 2 * t) / (1 - t))

theorem strandHeight_zero : strandHeight 0 = 1 := by
  rw [strandHeight, show ((1 : ℝ) - 2 * 0) / (1 - 0) = 1 by norm_num, Real.smoothTransition.one]

theorem strandHeight_of_ge {t : ℝ} (h : 1 / 2 ≤ t) (h1 : t ≤ 1) : strandHeight t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem strandHeight_nonneg (t : ℝ) : 0 ≤ strandHeight t :=
  Real.smoothTransition.nonneg _

theorem strandHeight_le_one (t : ℝ) : strandHeight t ≤ 1 :=
  Real.smoothTransition.le_one _

/-- The height of the upper standard strand, in the coordinate of the half-plane. -/
theorem strandHeight_eq {t : ℝ} (h : t < 1) :
    strandHeight t = Real.smoothTransition (1 - t / (1 - t)) := by
  have h1 : (1 : ℝ) - t ≠ 0 := by linarith
  rw [strandHeight]
  congr 1
  field_simp
  ring

theorem contDiffOn_strandHeight : ContDiffOn ℝ ∞ strandHeight (Icc 0 1) := by
  intro t ht
  rcases ht.2.eq_or_lt with rfl | h
  · have hev : strandHeight =ᶠ[𝓝[Icc 0 1] (1 : ℝ)] fun _ => 0 := by
      have hmem : Ioi (1 / 2 : ℝ) ∈ 𝓝[Icc 0 1] (1 : ℝ) :=
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num))
      filter_upwards [hmem, self_mem_nhdsWithin] with s hs hs'
      exact strandHeight_of_ge (le_of_lt hs) hs'.2
    exact contDiffWithinAt_const.congr_of_eventuallyEq hev
      (strandHeight_of_ge (by norm_num) le_rfl)
  · have h1 : (1 : ℝ) - t ≠ 0 := by linarith
    have hd : ContDiffAt ℝ ∞ (fun s : ℝ => (1 - 2 * s) / (1 - s)) t :=
      (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).div
        (contDiffAt_const.sub contDiffAt_id) h1
    exact (Real.smoothTransition.contDiff.contDiffAt.comp t hd).contDiffWithinAt

variable {L : Type*}

/-- Two arcs across the strip at the levels `0` and `1`, with any smooth heights that differ by
more than `1 / 2` on the left edge, are ribbons of a tangle of the surface: their right ends lie
on the two different right edges. -/
theorem isRibbonFamily_pairHeights {H : Fin 2 → ℝ → ℝ}
    (hH : ∀ j, ContDiffOn ℝ ∞ (H j) (Icc 0 1)) (h0 : 1 / 2 < |H 0 0 - H 1 0|) :
    IsRibbonFamily (fun (_ : Fin 2) t => t) (fun j _ => (![0, 1] : Fin 2 → ℝ) j) H where
  contDiffOn_fst := fun _ => contDiffOn_id
  contDiffOn_snd := fun _ => contDiffOn_const
  contDiffOn_height := hH
  mem_Icc := fun _ _ ht => ht
  boundary_iff := fun _ _ _ => Iff.rfl
  velocity := fun _ t _ => Or.inl ⟨1, one_ne_zero, hasDerivWithinAt_id t _⟩
  separated := fun j j' t _ t' _ e1 e2 => Or.inl ⟨Bigon.injective_levels₂ e2, e1⟩
  ne_notch := by
    intro j t _ _
    fin_cases j <;> norm_num
  ends_separated := by
    intro j j' t ht t' ht' e hside
    have e' : t = t' := e
    subst e'
    by_cases hj : j = j'
    · exact Or.inl ⟨hj, rfl⟩
    · right
      rcases ht with rfl | rfl
      · rcases Bigon.fin_two_ne hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h0
        · rw [abs_sub_comm]
          exact h0
      · exfalso
        have hs := hside rfl
        fin_cases j <;> fin_cases j' <;> first | exact hj rfl | norm_num at hs

/-- The heights of the two standard strands: the strand at the level `0` descends from the
height `1` on the left edge to the height `0`, the strand at the level `1` is at the height
`0`. -/
def strandHeights : Fin 2 → ℝ → ℝ := ![strandHeight, fun _ => 0]

theorem isRibbonFamily_strands :
    IsRibbonFamily (fun (_ : Fin 2) t => t) (fun j _ => (![0, 1] : Fin 2 → ℝ) j)
      strandHeights :=
  isRibbonFamily_pairHeights (fun j => by
    fin_cases j
    · exact contDiffOn_strandHeight
    · exact contDiffOn_const) (by
    show 1 / 2 < |strandHeight 0 - 0|
    rw [strandHeight_zero]
    norm_num)

/-- The two standard strands of the state exchange relation in the chart
`(x₀, x₁) ↦ (x₀ / (1 + x₀), (x₁ + 1) / 2)` of the left edge, continued to the right edges at the
height `0`: two arcs across the strip at the levels `0` and `1`, with the labels `σ`. -/
def strandTangle (σ : Fin 2 → Bool → L) : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) L :=
  ribbonTangle _ _ _ isRibbonFamily_strands σ

/-- The points of the two strands. -/
theorem mem_strandTangle_bands (σ : Fin 2 → Bool → L) (q : surface × ℝ) :
    q ∈ (strandTangle σ).1.1 ↔
      ((q.1 : Icc (0 : ℝ) 1 × ℝ).2 = 0 ∧
          |q.2 - strandHeight ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ)| ≤ 1 / 4) ∨
        ((q.1 : Icc (0 : ℝ) 1 × ℝ).2 = 1 ∧ |q.2| ≤ 1 / 4) := by
  rw [strandTangle, mem_ribbonTangle_bands, Fin.exists_fin_two]
  constructor
  · rintro (⟨t, -, e1, e2, e3⟩ | ⟨t, -, e1, e2, e3⟩)
    · left
      refine ⟨e2, ?_⟩
      rw [e1]
      exact e3
    · right
      refine ⟨e2, ?_⟩
      have e : q.2 - strandHeights 1 t = q.2 := sub_zero _
      rw [← e]
      exact e3
  · rintro (⟨e2, e3⟩ | ⟨e2, e3⟩)
    · exact Or.inl ⟨_, (q.1 : Icc (0 : ℝ) 1 × ℝ).1.2, rfl, e2, e3⟩
    · refine Or.inr ⟨_, (q.1 : Icc (0 : ℝ) 1 × ℝ).1.2, rfl, e2, ?_⟩
      have e : q.2 - strandHeights 1 ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = q.2 := sub_zero _
      rw [e]
      exact e3

theorem strandHeight_one : strandHeight 1 = 0 :=
  strandHeight_of_ge (by norm_num) le_rfl

/-- The ends of the two strands with the label `l`. -/
theorem mem_strandTangle_ends (σ : Fin 2 → Bool → L) (l : L) (q : surface × ℝ) :
    q ∈ (strandTangle σ).1.2 l ↔
      (σ 0 false = l ∧ ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0 ∧
          (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = 0 ∧ |q.2 - 1| ≤ 1 / 4) ∨
        (σ 0 true = l ∧ ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 ∧
          (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = 0 ∧ |q.2| ≤ 1 / 4) ∨
        (σ 1 false = l ∧ ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0 ∧
          (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = 1 ∧ |q.2| ≤ 1 / 4) ∨
        (σ 1 true = l ∧ ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 ∧
          (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = 1 ∧ |q.2| ≤ 1 / 4) := by
  have e00 : strandHeights 0 0 = 1 := strandHeight_zero
  have e01 : strandHeights 0 1 = 0 := strandHeight_one
  have e10 : strandHeights 1 0 = 0 := rfl
  have e11 : strandHeights 1 1 = 0 := rfl
  rw [strandTangle, mem_ribbonTangle_ends, Fin.exists_fin_two, e00, e01, e10, e11, sub_zero]
  constructor
  · rintro ((h | h) | (h | h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · rintro (h | h | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-- The two strands are isotopic to two parallel arcs whose left ends are in positive order: the
arc at the level `0` has the height `1` on the left edge, the arc at the level `1` the height
`0`. -/
theorem isotopic_strandTangle (σ : Fin 2 → Bool → L) (hr : Fin 2 → ℝ) :
    (strandTangle σ).IsotopicB (pairTangle ![1, 0] Bigon.separated_twist₂ hr σ) := by
  refine isotopic_ribbonTangle_of_eq (X := fun _ _ t => t)
    (Y := fun _ j _ => (![0, 1] : Fin 2 → ℝ) j)
    (H := fun u j t => (1 - u) * strandHeights j t +
      u * ((![1, 0] : Fin 2 → ℝ) j + (hr j - (![1, 0] : Fin 2 → ℝ) j) * t))
    (fun _ => contDiff_snd.contDiffOn) (fun _ => contDiffOn_const)
    (fun j => Bigon.contDiffOn_segment_prod (f := strandHeights j)
      (g := fun t => (![1, 0] : Fin 2 → ℝ) j + (hr j - (![1, 0] : Fin 2 → ℝ) j) * t)
      (isRibbonFamily_strands.contDiffOn_height j) (ContDiff.contDiffOn (by fun_prop)))
    (fun u hu => isRibbonFamily_pairHeights (fun j => ?_) ?_)
    isRibbonFamily_strands (isRibbonFamily_pair Bigon.separated_twist₂ hr) rfl rfl ?_ rfl rfl ?_ σ
  · exact (contDiffOn_const.mul (isRibbonFamily_strands.contDiffOn_height j)).add
      (ContDiff.contDiffOn (by fun_prop))
  · have e : (1 - u) * strandHeights 0 0 +
        u * ((![1, 0] : Fin 2 → ℝ) 0 + (hr 0 - (![1, 0] : Fin 2 → ℝ) 0) * 0) -
        ((1 - u) * strandHeights 1 0 +
          u * ((![1, 0] : Fin 2 → ℝ) 1 + (hr 1 - (![1, 0] : Fin 2 → ℝ) 1) * 0)) = 1 := by
      have e00 : strandHeights 0 0 = 1 := strandHeight_zero
      have e10 : strandHeights 1 0 = 0 := rfl
      rw [e00, e10]
      simp
    rw [e]
    norm_num
  · funext j t
    simp
  · funext j t
    simp

/-! ### The turning arc -/

/-- The first coordinate of the turning arc: `1 - 8/5 t (1 - t)`, which is `1` at the two ends
and `3 / 5` at `t = 1 / 2`. -/
def turnX (t : ℝ) : ℝ :=
  1 - 8 / 5 * (t * (1 - t))

/-- The parameter `p` of the point `(3/2 + p², capCoord p)` of the standard cap that the chart
`(x₀, x₁) ↦ (x₀ / (1 + x₀), (x₁ + 1) / 2)` carries to the point `t` of the turning arc. -/
def turnParam (t : ℝ) : ℝ :=
  (2 * t - 1) * Real.sqrt (5 / (8 * (t * (1 - t))))

/-- The second coordinate of the turning arc: `(1 + capCoord p) / 2` at the parameter
`p = turnParam t` for `0 < t < 1`, with the values `0` at `t = 0` and `1` at `t = 1`.  It is `0`
near `t = 0`, `1` near `t = 1` and `1 / 2` at `t = 1 / 2`. -/
def turnY (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 1 else (1 + capCoord (turnParam t)) / 2

theorem turn_pos {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : 0 < 5 / (8 * (t * (1 - t))) :=
  div_pos (by norm_num) (mul_pos (by norm_num) (mul_pos h0 (by linarith)))

theorem turnParam_sq {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    turnParam t ^ 2 = 5 / (8 * (t * (1 - t))) - 5 / 2 := by
  have ht : t ≠ 0 := h0.ne'
  have ht' : 1 - t ≠ 0 := by linarith
  rw [turnParam, mul_pow, Real.sq_sqrt (turn_pos h0 h1).le]
  field_simp
  ring

theorem turnParam_neg {t : ℝ} (h0 : 0 < t) (h : t < 1 / 2) : turnParam t < 0 :=
  mul_neg_of_neg_of_pos (by linarith) (Real.sqrt_pos.2 (turn_pos h0 (by linarith)))

theorem turnParam_pos {t : ℝ} (h : 1 / 2 < t) (h1 : t < 1) : 0 < turnParam t :=
  mul_pos (by linarith) (Real.sqrt_pos.2 (turn_pos (by linarith) h1))

theorem turnParam_half : turnParam (1 / 2) = 0 := by
  rw [turnParam, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, zero_mul]

/-- Where `t (1 - t) ≤ 5 / 24` the parameter lies on a straight part of the standard cap. -/
theorem half_le_turnParam_sq {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (hw : t * (1 - t) ≤ 5 / 24) :
    1 / 2 ≤ turnParam t ^ 2 := by
  have hpos : 0 < t * (1 - t) := mul_pos h0 (by linarith)
  rw [turnParam_sq h0 h1, le_sub_iff_add_le, le_div_iff₀ (mul_pos (by norm_num) hpos)]
  linarith

/-- Every parameter of the standard cap is the parameter of a point of the turning arc. -/
theorem exists_turnParam_eq (p : ℝ) : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ turnParam t = p := by
  set D := Real.sqrt (p ^ 2 + 5 / 2) with hD
  have hD2 : D ^ 2 = p ^ 2 + 5 / 2 := Real.sq_sqrt (by positivity)
  have hDpos : 0 < D := Real.sqrt_pos.2 (by positivity)
  obtain ⟨hl, hr⟩ := abs_lt.1 (abs_lt_of_sq_lt_sq (a := p) (by rw [hD2]; linarith) hDpos.le)
  have h1 : -1 < p / D := by
    rw [lt_div_iff₀ hDpos]
    linarith
  have h2 : p / D < 1 := by
    rw [div_lt_one hDpos]
    exact hr
  refine ⟨(1 + p / D) / 2, by linarith, by linarith, ?_⟩
  have hw : (1 + p / D) / 2 * (1 - (1 + p / D) / 2) = (D ^ 2 - p ^ 2) / (4 * D ^ 2) := by
    field_simp
    ring
  have hw' : (5 : ℝ) / (8 * ((D ^ 2 - p ^ 2) / (4 * D ^ 2))) = D ^ 2 := by
    have e : D ^ 2 - p ^ 2 = 5 / 2 := by linarith
    rw [e]
    field_simp
    ring
  rw [turnParam, hw, hw', Real.sqrt_sq hDpos.le]
  field_simp
  ring

/-- The point of the standard cap under the point `t` of the turning arc, first coordinate. -/
theorem turnX_div {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    turnX t / (1 - turnX t) = 3 / 2 + turnParam t ^ 2 := by
  have ht : t ≠ 0 := h0.ne'
  have ht' : 1 - t ≠ 0 := by linarith
  rw [turnParam_sq h0 h1, turnX]
  field_simp
  ring

theorem turnX_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : turnX t ∈ Icc (3 / 5 : ℝ) 1 := by
  have hw := Bigon.mul_one_sub_mem_Icc ht
  rw [turnX]
  exact ⟨by linarith [hw.2], by linarith [hw.1]⟩

theorem turnY_zero : turnY 0 = 0 := by
  simp [turnY]

theorem turnY_one : turnY 1 = 1 := by
  simp [turnY]

theorem turnY_of_mem_Ioo {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    turnY t = (1 + capCoord (turnParam t)) / 2 := by
  rw [turnY, if_neg (not_le.2 h0), if_neg (not_le.2 h1)]

/-- Near its first end the turning arc stays at the level `0`. -/
theorem turnY_of_lt {t : ℝ} (h0 : 0 ≤ t) (h : t < 1 / 2) (hw : t * (1 - t) ≤ 5 / 24) :
    turnY t = 0 := by
  rcases h0.eq_or_lt with rfl | h0
  · exact turnY_zero
  · rw [turnY_of_mem_Ioo h0 (by linarith), capCoord_eq_neg_one (turnParam_neg h0 h)
      (half_le_turnParam_sq h0 (by linarith) hw)]
    norm_num

/-- Near its last end the turning arc stays at the level `1`. -/
theorem turnY_of_gt {t : ℝ} (h : 1 / 2 < t) (h1 : t ≤ 1) (hw : t * (1 - t) ≤ 5 / 24) :
    turnY t = 1 := by
  rcases h1.eq_or_lt with rfl | h1
  · exact turnY_one
  · rw [turnY_of_mem_Ioo (by linarith) h1, capCoord_eq_one (turnParam_pos h h1)
      (half_le_turnParam_sq (by linarith) h1 hw)]
    norm_num

theorem turnY_lt_half {t : ℝ} (h0 : 0 ≤ t) (h : t < 1 / 2) : turnY t < 1 / 2 := by
  rcases h0.eq_or_lt with rfl | h0
  · rw [turnY_zero]
    norm_num
  · rw [turnY_of_mem_Ioo h0 (by linarith)]
    have := capCoord_neg_of_neg (turnParam_neg h0 h)
    linarith

theorem half_lt_turnY {t : ℝ} (h : 1 / 2 < t) (h1 : t ≤ 1) : 1 / 2 < turnY t := by
  rcases h1.eq_or_lt with rfl | h1
  · rw [turnY_one]
    norm_num
  · rw [turnY_of_mem_Ioo (by linarith) h1]
    have := capCoord_pos (turnParam_pos h h1)
    linarith

theorem abs_capCoord_le_one (p : ℝ) : |capCoord p| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one, capCoord_sq]
  exact capProfile_le_one _

theorem turnY_mem_Icc (t : ℝ) : turnY t ∈ Icc (0 : ℝ) 1 := by
  rw [turnY]
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · have h := abs_le.1 (abs_capCoord_le_one (turnParam t))
    exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem contDiffOn_turnY : ContDiffOn ℝ ∞ turnY (Icc 0 1) := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | h0
  · have hev : turnY =ᶠ[𝓝[Icc 0 1] (0 : ℝ)] fun _ => 0 := by
      have hmem : Iio (1 / 5 : ℝ) ∈ 𝓝[Icc 0 1] (0 : ℝ) :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
      filter_upwards [hmem, self_mem_nhdsWithin] with s hs hs'
      have hs1 : s < 1 / 5 := hs
      exact turnY_of_lt hs'.1 (by linarith) (by nlinarith [sq_nonneg s])
    exact contDiffWithinAt_const.congr_of_eventuallyEq hev turnY_zero
  rcases ht.2.eq_or_lt with rfl | h1
  · have hev : turnY =ᶠ[𝓝[Icc 0 1] (1 : ℝ)] fun _ => 1 := by
      have hmem : Ioi (4 / 5 : ℝ) ∈ 𝓝[Icc 0 1] (1 : ℝ) :=
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num))
      filter_upwards [hmem, self_mem_nhdsWithin] with s hs hs'
      have hs1 : 4 / 5 < s := hs
      exact turnY_of_gt (by linarith) hs'.2 (by nlinarith [sq_nonneg (1 - s)])
    exact contDiffWithinAt_const.congr_of_eventuallyEq hev turnY_one
  · have hev : turnY =ᶠ[𝓝 t] fun s => (1 + capCoord (turnParam s)) / 2 := by
      filter_upwards [Ioo_mem_nhds h0 h1] with s hs
      exact turnY_of_mem_Ioo hs.1 hs.2
    have hw : 8 * (t * (1 - t)) ≠ 0 := (mul_pos (by norm_num) (mul_pos h0 (by linarith))).ne'
    have h5 : ContDiffAt ℝ ∞ (fun s : ℝ => 5 / (8 * (s * (1 - s)))) t :=
      contDiffAt_const.div (by fun_prop) hw
    have hp : ContDiffAt ℝ ∞ turnParam t :=
      (by fun_prop : ContDiffAt ℝ ∞ (fun s : ℝ => 2 * s - 1) t).mul
        (h5.sqrt (turn_pos h0 h1).ne')
    have hc : ContDiffAt ℝ ∞ (fun s => (1 + capCoord (turnParam s)) / 2) t :=
      (contDiffAt_const.add (contDiff_capCoord.contDiffAt.comp t hp)).div_const 2
    exact (hc.congr_of_eventuallyEq hev).contDiffWithinAt

/-- At `t = 1 / 2`, where it turns back, the turning arc has a positive vertical velocity. -/
theorem exists_hasDerivAt_turnY_half : ∃ d : ℝ, 0 < d ∧ HasDerivAt turnY d (1 / 2) := by
  have hq : DifferentiableAt ℝ (fun t : ℝ => 5 / (8 * (t * (1 - t)))) (1 / 2) :=
    (differentiableAt_const _).div (by fun_prop) (by norm_num)
  have hg : DifferentiableAt ℝ (fun t : ℝ => Real.sqrt (5 / (8 * (t * (1 - t))))) (1 / 2) :=
    hq.sqrt (by norm_num)
  have hlin : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 (1 / 2) := by
    simpa using ((hasDerivAt_id' (1 / 2 : ℝ)).const_mul 2).sub_const 1
  have hp : HasDerivAt turnParam
      (2 * Real.sqrt (5 / (8 * ((1 / 2 : ℝ) * (1 - 1 / 2)))) +
        (2 * (1 / 2 : ℝ) - 1) *
          deriv (fun t : ℝ => Real.sqrt (5 / (8 * (t * (1 - t))))) (1 / 2)) (1 / 2) :=
    hlin.mul hg.hasDerivAt
  have hc : HasDerivAt capCoord 2 (turnParam (1 / 2)) := by
    rw [turnParam_half, ← deriv_capCoord_zero]
    exact ((contDiff_capCoord.differentiable (by simp)) 0).hasDerivAt
  have hform := ((hc.comp (1 / 2 : ℝ) hp).const_add 1).div_const 2
  have hev : turnY =ᶠ[𝓝 (1 / 2 : ℝ)] fun t => (1 + capCoord (turnParam t)) / 2 := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)] with s hs
    exact turnY_of_mem_Ioo hs.1 hs.2
  refine ⟨_, ?_, hform.congr_of_eventuallyEq hev⟩
  have e : (2 * (1 / 2 : ℝ) - 1) = 0 := by norm_num
  have hs : 0 < Real.sqrt (5 / (8 * ((1 / 2 : ℝ) * (1 - 1 / 2)))) :=
    Real.sqrt_pos.2 (by norm_num)
  rw [e, zero_mul, add_zero]
  linarith

/-! ### From the turning arc to the right cap -/

/-- Two convex combinations of `1 - 8/5 w` and `1 / (1 + w)` with the same weights are equal
only for the same `w`. -/
theorem turnSegment_inj_aux {u w w' : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hw : 0 ≤ w) (hw' : 0 ≤ w')
    (h : (1 - u) * (1 - 8 / 5 * w) + u * (1 / (1 + w)) =
      (1 - u) * (1 - 8 / 5 * w') + u * (1 / (1 + w'))) : w = w' := by
  have h1 : (1 : ℝ) + w ≠ 0 := by linarith
  have h2 : (1 : ℝ) + w' ≠ 0 := by linarith
  have key : (w' - w) * ((1 - u) * (8 / 5) + u * (1 / ((1 + w) * (1 + w')))) = 0 := by
    have e : (w' - w) * ((1 - u) * (8 / 5) + u * (1 / ((1 + w) * (1 + w')))) =
        ((1 - u) * (1 - 8 / 5 * w) + u * (1 / (1 + w))) -
          ((1 - u) * (1 - 8 / 5 * w') + u * (1 / (1 + w'))) := by
      field_simp
      ring
    rw [e, h, sub_self]
  have hK : 0 < 1 / ((1 + w) * (1 + w')) := by positivity
  have hpos : 0 < (1 - u) * (8 / 5) + u * (1 / ((1 + w) * (1 + w'))) := by
    rcases le_or_gt u (1 / 2) with h' | h'
    · have := mul_nonneg hu.1 hK.le
      nlinarith
    · have := mul_pos (by linarith : (0 : ℝ) < u) hK
      nlinarith [hu.2]
  rcases mul_eq_zero.1 key with h' | h'
  · linarith
  · exact absurd h' hpos.ne'

theorem capX_one_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Bigon.capX 1 t ∈ Icc (4 / 5 : ℝ) 1 := by
  have hw := Bigon.mul_one_sub_mem_Icc ht
  refine ⟨Bigon.le_capX_one ht, ?_⟩
  rw [Bigon.capX_one, div_le_one (by linarith [hw.1])]
  linarith [hw.1]

/-- A stage of the straight-line homotopy from the turning arc to the right cap is the middle
line of a ribbon of a tangle of the surface. -/
theorem isRibbonFamily_turnSegment {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsRibbonFamily (fun (_ : Fin 1) t => (1 - u) * turnX t + u * Bigon.capX 1 t)
      (fun _ t => (1 - u) * turnY t + u * Bigon.capY 1 t)
      (fun _ t => (1 - u) * 0 + u * Bigon.capH 1 t) where
  contDiffOn_fst := fun _ =>
    (contDiffOn_const.mul (ContDiff.contDiffOn (by unfold turnX; fun_prop))).add
      (contDiffOn_const.mul (Bigon.isRibbonFamily_cap.contDiffOn_fst 1))
  contDiffOn_snd := fun _ =>
    (contDiffOn_const.mul contDiffOn_turnY).add
      (contDiffOn_const.mul (Bigon.isRibbonFamily_cap.contDiffOn_snd 1))
  contDiffOn_height := fun _ =>
    contDiffOn_const.add (contDiffOn_const.mul (Bigon.isRibbonFamily_cap.contDiffOn_height 1))
  mem_Icc := by
    intro _ t ht
    have h1 := turnX_mem_Icc ht
    have h2 := capX_one_mem_Icc ht
    have a1 := mul_nonneg (sub_nonneg.2 hu.2) (by linarith [h1.1] : (0 : ℝ) ≤ turnX t)
    have a2 := mul_nonneg hu.1 (by linarith [h2.1] : (0 : ℝ) ≤ Bigon.capX 1 t)
    have a3 := mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 h1.2)
    have a4 := mul_nonneg hu.1 (sub_nonneg.2 h2.2)
    exact ⟨by linarith, by nlinarith⟩
  boundary_iff := by
    intro _ t ht
    have h1 := turnX_mem_Icc ht
    have h2 := capX_one_mem_Icc ht
    have hw := Bigon.mul_one_sub_mem_Icc ht
    constructor
    · rintro (h | h)
      · exfalso
        have a1 := mul_nonneg (sub_nonneg.2 hu.2) (by linarith [h1.1] : (0 : ℝ) ≤ turnX t - 3 / 5)
        have a2 := mul_nonneg hu.1 (by linarith [h2.1] : (0 : ℝ) ≤ Bigon.capX 1 t - 3 / 5)
        nlinarith
      · have h0 : (1 - u) * turnX 0 + u * Bigon.capX 1 0 = 1 := by
          rw [turnX, Bigon.capX_one]
          norm_num
        have hinj := turnSegment_inj_aux hu hw.1 (le_refl (0 : ℝ)) (by
          have e := h.trans h0.symm
          rw [turnX, turnX, Bigon.capX_one, Bigon.capX_one] at e
          simpa using e)
        exact Bigon.mul_one_sub_eq_zero_iff.1 hinj
    · intro h
      right
      rcases h with rfl | rfl <;> rw [turnX, Bigon.capX_one] <;> norm_num
  velocity := by
    intro _ t ht
    have hw := Bigon.mul_one_sub_mem_Icc ht
    have hwd : HasDerivAt (fun s : ℝ => s * (1 - s)) (1 - 2 * t) t := by
      have h : HasDerivAt (fun s : ℝ => s * (1 - s)) (1 * (1 - t) + t * -1) t :=
        (hasDerivAt_id' t).mul ((hasDerivAt_id' t).const_sub 1)
      have e : (1 : ℝ) * (1 - t) + t * -1 = 1 - 2 * t := by ring
      rw [e] at h
      exact h
    by_cases h12 : t = 1 / 2
    · right
      obtain ⟨d, hd, hder⟩ := exists_hasDerivAt_turnY_half
      have hlin : HasDerivAt (fun s : ℝ => 16 * s - 8) 16 t := by
        simpa using ((hasDerivAt_id' t).const_mul 16).sub_const 8
      rw [← h12] at hder
      refine ⟨(1 - u) * d + u * 16, ?_,
        ((hder.const_mul (1 - u)).add (hlin.const_mul u)).hasDerivWithinAt⟩
      have a1 := mul_nonneg (sub_nonneg.2 hu.2) hd.le
      rcases le_or_gt u (1 / 2) with h' | h'
      · have a3 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - u) hd.le
        nlinarith [hu.1]
      · nlinarith [hu.1]
    · left
      have hX : HasDerivAt turnX (-(8 / 5 * (1 - 2 * t))) t := (hwd.const_mul (8 / 5)).const_sub 1
      have hne : (1 : ℝ) + t * (1 - t) ≠ 0 := by linarith [hw.1]
      have hC : HasDerivAt (fun s : ℝ => 1 / (1 + s * (1 - s)))
          (-(1 - 2 * t) / (1 + t * (1 - t)) ^ 2) t := by
        have h : HasDerivAt (fun s : ℝ => (1 + s * (1 - s))⁻¹)
            (-(1 - 2 * t) / (1 + t * (1 - t)) ^ 2) t := (hwd.const_add 1).inv hne
        simpa only [one_div] using h
      have hK : 0 < 1 / (1 + t * (1 - t)) ^ 2 := by positivity
      have hpos : 0 < (1 - u) * (8 / 5) + u * (1 / (1 + t * (1 - t)) ^ 2) := by
        rcases le_or_gt u (1 / 2) with h' | h'
        · have := mul_nonneg hu.1 hK.le
          nlinarith
        · have := mul_pos (by linarith : (0 : ℝ) < u) hK
          nlinarith [hu.2]
      refine ⟨(1 - u) * -(8 / 5 * (1 - 2 * t)) + u * (-(1 - 2 * t) / (1 + t * (1 - t)) ^ 2),
        ?_, ((hX.const_mul (1 - u)).add (hC.const_mul u)).hasDerivWithinAt⟩
      have e : (1 - u) * -(8 / 5 * (1 - 2 * t)) + u * (-(1 - 2 * t) / (1 + t * (1 - t)) ^ 2) =
          -(1 - 2 * t) * ((1 - u) * (8 / 5) + u * (1 / (1 + t * (1 - t)) ^ 2)) := by
        ring
      rw [e]
      refine mul_ne_zero ?_ hpos.ne'
      intro h0
      exact h12 (by linarith)
  separated := by
    intro j j' t ht t' ht' e1 e2
    left
    refine ⟨Subsingleton.elim j j', ?_⟩
    have hw := Bigon.mul_one_sub_mem_Icc ht
    have hw' := Bigon.mul_one_sub_mem_Icc ht'
    have hww : t * (1 - t) = t' * (1 - t') := by
      refine turnSegment_inj_aux hu hw.1 hw'.1 ?_
      have e := e1
      simp only [turnX, Bigon.capX_one] at e
      exact e
    have hfac : (t - t') * (1 - t - t') = 0 := by linarith
    rcases mul_eq_zero.1 hfac with h | h
    · linarith
    · by_contra hne
      have e2' : (1 - u) * turnY t + u * (16 * t - 8) = (1 - u) * turnY t' + u * (16 * t' - 8) := e2
      rcases lt_trichotomy t (1 / 2) with hlt | heq | hgt
      · have a := turnY_lt_half ht.1 hlt
        have b := half_lt_turnY (by linarith : 1 / 2 < t') ht'.2
        have a1 := mul_nonneg (sub_nonneg.2 hu.2) (by linarith : (0 : ℝ) ≤ turnY t' - turnY t)
        have a2 := mul_nonneg hu.1 (by linarith : (0 : ℝ) ≤ t' - t)
        rcases le_or_gt u (1 / 2) with h' | h'
        · nlinarith
        · nlinarith
      · exact hne (by linarith)
      · have a := half_lt_turnY hgt ht.2
        have b := turnY_lt_half ht'.1 (by linarith : t' < 1 / 2)
        have a1 := mul_nonneg (sub_nonneg.2 hu.2) (by linarith : (0 : ℝ) ≤ turnY t - turnY t')
        have a2 := mul_nonneg hu.1 (by linarith : (0 : ℝ) ≤ t - t')
        rcases le_or_gt u (1 / 2) with h' | h'
        · nlinarith
        · nlinarith
  ne_notch := by
    rintro _ t (rfl | rfl) -
    · rw [turnY_zero, Bigon.capY_apply]
      nlinarith [hu.1]
    · rw [turnY_one, Bigon.capY_apply]
      nlinarith [hu.1]
  ends_separated := by
    intro j j' t ht t' ht' _ hside
    left
    refine ⟨Subsingleton.elim j j', ?_⟩
    have hX0 : (1 - u) * turnX 0 + u * Bigon.capX 1 0 = 1 := by
      rw [turnX, Bigon.capX_one]
      norm_num
    have hX1 : (1 - u) * turnX 1 + u * Bigon.capX 1 1 = 1 := by
      rw [turnX, Bigon.capX_one]
      norm_num
    have hY0 : (1 - u) * turnY 0 + u * Bigon.capY 1 0 = -8 * u := by
      rw [turnY_zero, Bigon.capY_apply]
      ring
    have hY1 : (1 - u) * turnY 1 + u * Bigon.capY 1 1 = 1 + 7 * u := by
      rw [turnY_one, Bigon.capY_apply]
      ring
    rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl
    · rfl
    · exfalso
      have hs := hside hX0
      rw [hY0, hY1] at hs
      have := hs.2 (by linarith [hu.1])
      linarith [hu.1]
    · exfalso
      have hs := hside hX1
      rw [hY0, hY1] at hs
      have := hs.1 (by linarith [hu.1])
      linarith [hu.1]
    · rfl

/-- The turning arc is the middle line of a ribbon of a tangle of the surface. -/
theorem isRibbonFamily_turn :
    IsRibbonFamily (fun _ : Fin 1 => turnX) (fun _ => turnY) (fun _ _ => 0) := by
  have h := isRibbonFamily_turnSegment (u := 0) (left_mem_Icc.2 zero_le_one)
  simpa using h

/-- The image of the standard cap of the state exchange relation in the chart
`(x₀, x₁) ↦ (x₀ / (1 + x₀), (x₁ + 1) / 2)` of the left edge, continued to the right edges: the
ribbon at the height `0` over the turning arc, with the label `τ false` on its end at the level
`0` and the label `τ true` on its end at the level `1`. -/
def turnTangle (τ : Bool → L) : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) L :=
  ribbonTangle _ _ _ isRibbonFamily_turn fun _ => τ

/-- The points of the ribbon over the turning arc. -/
theorem mem_turnTangle_bands (τ : Bool → L) (q : surface × ℝ) :
    q ∈ (turnTangle τ).1.1 ↔
      ∃ t ∈ Icc (0 : ℝ) 1, ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = turnX t ∧
        (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = turnY t ∧ |q.2| ≤ 1 / 4 := by
  rw [turnTangle, mem_ribbonTangle_bands, Fin.exists_fin_one]
  simp only [sub_zero]

/-- The ends of the ribbon over the turning arc with the label `l`. -/
theorem mem_turnTangle_ends (τ : Bool → L) (l : L) (q : surface × ℝ) :
    q ∈ (turnTangle τ).1.2 l ↔
      (τ false = l ∧ ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 ∧
          (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = 0 ∧ |q.2| ≤ 1 / 4) ∨
        (τ true = l ∧ ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 ∧
          (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = 1 ∧ |q.2| ≤ 1 / 4) := by
  have e0 : turnX 0 = 1 := by rw [turnX]; norm_num
  have e1 : turnX 1 = 1 := by rw [turnX]; norm_num
  rw [turnTangle, mem_ribbonTangle_ends, Fin.exists_fin_one]
  simp only [sub_zero, e0, e1, turnY_zero, turnY_one]

/-- The ribbon over the turning arc is isotopic to the right cap. -/
theorem isotopic_turnTangle (τ : Bool → L) : (turnTangle τ).IsotopicB (rightCapTangle τ) :=
  isotopic_ribbonTangle_segment isRibbonFamily_turn _
    (fun _ hu => isRibbonFamily_turnSegment hu) fun _ => τ

/-! ### The standard pictures in the chart of the left edge -/

/-- A point of the half-plane is determined by its two coordinates. -/
theorem pt_val_eq (x : EuclideanHalfSpace 2) : HalfPlaneBand.pt (x.1 0) (x.1 1) = x := by
  apply EuclideanHalfSpace.ext
  rw [HalfPlaneBand.pt_val]
  ext i
  fin_cases i
  · simp [max_eq_left x.2]
  · simp

/-- **The chart of the left edge, point by point.**  A point of the thickened surface lies in
the image of a set `A` of the thickened half-plane under the chart
`(x₀, x₁) ↦ (x₀ / (1 + x₀), (x₁ + 1) / 2)`, with the heights unchanged, exactly when its first
coordinate `x` is less than `1` and the point `(x / (1 - x), 2 y - 1)` of the half-plane, at the
same height, lies in `A`. -/
theorem mem_image_leftChart_iff (A : Set (EuclideanHalfSpace 2 × ℝ)) (q : surface × ℝ) :
    q ∈ Prod.map (leftChart (1 / 2) (1 / 2)) (id : ℝ → ℝ) '' A ↔
      ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) < 1 ∧
        (HalfPlaneBand.pt (((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) /
            (1 - ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ)))
          (2 * (q.1 : Icc (0 : ℝ) 1 × ℝ).2 - 1), q.2) ∈ A := by
  constructor
  · rintro ⟨⟨x, h⟩, hx, rfl⟩
    have h0 : 0 ≤ x.1 0 := x.2
    have h1 : (1 : ℝ) + x.1 0 ≠ 0 := by linarith
    have hfst : (((leftChart (1 / 2) (1 / 2) x : surface) : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) =
        x.1 0 / (1 + x.1 0) := by
      rw [coe_leftChart, Bigon.leftChart_fst_coe]
    have hsnd : ((leftChart (1 / 2) (1 / 2) x : surface) : Icc (0 : ℝ) 1 × ℝ).2 =
        1 / 2 * x.1 1 + 1 / 2 := by
      rw [coe_leftChart]
      rfl
    have e1 : x.1 0 / (1 + x.1 0) / (1 - x.1 0 / (1 + x.1 0)) = x.1 0 := by
      have h2 : 1 - x.1 0 / (1 + x.1 0) = 1 / (1 + x.1 0) := by
        field_simp
        ring
      rw [h2]
      field_simp
    have e2 : 2 * (1 / 2 * x.1 1 + 1 / 2) - 1 = x.1 1 := by ring
    refine ⟨?_, ?_⟩
    · show (((leftChart (1 / 2) (1 / 2) x : surface) : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) < 1
      rw [hfst, div_lt_one (by linarith)]
      linarith
    · show (HalfPlaneBand.pt
          ((((leftChart (1 / 2) (1 / 2) x : surface) : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) /
            (1 - (((leftChart (1 / 2) (1 / 2) x : surface) : Icc (0 : ℝ) 1 × ℝ).1 : ℝ)))
          (2 * ((leftChart (1 / 2) (1 / 2) x : surface) : Icc (0 : ℝ) 1 × ℝ).2 - 1), h) ∈ A
      rw [hfst, hsnd, e1, e2, pt_val_eq]
      exact hx
  · rintro ⟨h1, hA⟩
    have hξ := (q.1 : Icc (0 : ℝ) 1 × ℝ).1.2
    have hne : (1 : ℝ) - ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) ≠ 0 := by linarith
    have hnn : 0 ≤ ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) /
        (1 - ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ)) := div_nonneg hξ.1 (by linarith)
    refine ⟨_, hA, Prod.ext (Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)) rfl⟩
    · show (((leftChart (1 / 2) (1 / 2) (HalfPlaneBand.pt
          (((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) / (1 - ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ)))
          (2 * (q.1 : Icc (0 : ℝ) 1 × ℝ).2 - 1)) : surface) : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) =
        ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ)
      rw [coe_leftChart, Bigon.leftChart_fst_coe, HalfPlaneBand.pt_val_zero, max_eq_left hnn]
      field_simp
      ring
    · show ((leftChart (1 / 2) (1 / 2) (HalfPlaneBand.pt
          (((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) / (1 - ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ)))
          (2 * (q.1 : Icc (0 : ℝ) 1 × ℝ).2 - 1)) : surface) : Icc (0 : ℝ) 1 × ℝ).2 =
        (q.1 : Icc (0 : ℝ) 1 × ℝ).2
      rw [coe_leftChart]
      show 1 / 2 * (HalfPlaneBand.pt
          (((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) / (1 - ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ)))
          (2 * (q.1 : Icc (0 : ℝ) 1 × ℝ).2 - 1)).1 1 + 1 / 2 = (q.1 : Icc (0 : ℝ) 1 × ℝ).2
      rw [HalfPlaneBand.pt_val_one]
      ring

/-- The image of the standard half-ball in the chart of the left edge: the points over the part
`x ≤ 3 / 4`, `-1 ≤ y ≤ 2` of the strip at a height in `[-3, 3]`. -/
theorem mem_image_halfBall_iff (q : surface × ℝ) :
    q ∈ Prod.map (leftChart (1 / 2) (1 / 2)) (id : ℝ → ℝ) '' standardHalfBall ↔
      ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) ≤ 3 / 4 ∧
        |2 * (q.1 : Icc (0 : ℝ) 1 × ℝ).2 - 1| ≤ 3 ∧ |q.2| ≤ 3 := by
  rw [mem_image_leftChart_iff]
  have hξ := (q.1 : Icc (0 : ℝ) 1 × ℝ).1.2
  constructor
  · rintro ⟨h1, hdisc, hh⟩
    have hnn : 0 ≤ ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) /
        (1 - ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ)) := div_nonneg hξ.1 (by linarith)
    have h0 := hdisc 0
    have h1' := hdisc 1
    rw [HalfPlaneBand.pt_val_zero, max_eq_left hnn] at h0
    rw [HalfPlaneBand.pt_val_one] at h1'
    refine ⟨?_, h1', abs_le.2 hh⟩
    have h3 := (abs_le.1 h0).2
    rw [div_le_iff₀ (by linarith)] at h3
    linarith
  · rintro ⟨h34, hy, hh⟩
    have hnn : 0 ≤ ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) /
        (1 - ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ)) := div_nonneg hξ.1 (by linarith)
    refine ⟨by linarith, fun k => ?_, abs_le.1 hh⟩
    fin_cases k
    · show |(HalfPlaneBand.pt
          (((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) / (1 - ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ)))
          (2 * (q.1 : Icc (0 : ℝ) 1 × ℝ).2 - 1)).1 0| ≤ 3
      rw [HalfPlaneBand.pt_val_zero, max_eq_left hnn, abs_of_nonneg hnn,
        div_le_iff₀ (by linarith)]
      linarith
    · show |(HalfPlaneBand.pt
          (((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) / (1 - ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ)))
          (2 * (q.1 : Icc (0 : ℝ) 1 × ℝ).2 - 1)).1 1| ≤ 3
      rw [HalfPlaneBand.pt_val_one]
      exact hy

/-- The image of the two standard strands in the chart of the left edge: the parts over
`x ≤ 3 / 4` of the two strands of `Skein.BigonTriangle.strandTangle`. -/
theorem mem_image_endStrands_iff (q : surface × ℝ) :
    q ∈ Prod.map (leftChart (1 / 2) (1 / 2)) (id : ℝ → ℝ) '' (endStrands ∩ standardHalfBall) ↔
      ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) ≤ 3 / 4 ∧
        (((q.1 : Icc (0 : ℝ) 1 × ℝ).2 = 0 ∧
            |q.2 - strandHeight ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ)| ≤ 1 / 4) ∨
          ((q.1 : Icc (0 : ℝ) 1 × ℝ).2 = 1 ∧ |q.2| ≤ 1 / 4)) := by
  have hξ := (q.1 : Icc (0 : ℝ) 1 × ℝ).1.2
  rw [mem_image_leftChart_iff]
  constructor
  · rintro ⟨h1, hS, hB⟩
    have hnn : 0 ≤ ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) /
        (1 - ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ)) := div_nonneg hξ.1 (by linarith)
    obtain ⟨h34, -, -⟩ := (mem_image_halfBall_iff q).1
      ((mem_image_leftChart_iff _ q).2 ⟨h1, hB⟩)
    refine ⟨h34, ?_⟩
    rcases hS with ⟨e, hh⟩ | ⟨e, hh⟩
    · left
      rw [HalfPlaneBand.pt_val_one] at e
      rw [HalfPlaneBand.pt_val_zero, max_eq_left hnn] at hh
      refine ⟨by linarith, ?_⟩
      rw [strandHeight_eq h1]
      exact hh
    · right
      rw [HalfPlaneBand.pt_val_one] at e
      exact ⟨by linarith, hh⟩
  · rintro ⟨h34, hq⟩
    have h1 : ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) < 1 := by linarith
    have hnn : 0 ≤ ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) /
        (1 - ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ)) := div_nonneg hξ.1 (by linarith)
    refine ⟨h1, ?_, ((mem_image_leftChart_iff _ q).1 ((mem_image_halfBall_iff q).2
      ⟨h34, ?_, ?_⟩)).2⟩
    · rcases hq with ⟨e, hh⟩ | ⟨e, hh⟩
      · left
        refine ⟨?_, ?_⟩
        · show (HalfPlaneBand.pt _ _).1 1 = -1
          rw [HalfPlaneBand.pt_val_one, e]
          norm_num
        · show |q.2 - Real.smoothTransition (1 - (HalfPlaneBand.pt _ _).1 0)| ≤ 1 / 4
          rw [HalfPlaneBand.pt_val_zero, max_eq_left hnn, ← strandHeight_eq h1]
          exact hh
      · right
        refine ⟨?_, hh⟩
        show (HalfPlaneBand.pt _ _).1 1 = 1
        rw [HalfPlaneBand.pt_val_one, e]
        norm_num
    · rcases hq with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> norm_num
    · rcases hq with ⟨-, hh⟩ | ⟨-, hh⟩
      · have a := strandHeight_nonneg ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ)
        have b := strandHeight_le_one ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ)
        rw [abs_le] at hh ⊢
        exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
      · exact hh.trans (by norm_num)

/-- The turning arc is the image of the curve `x₁² + 2 smoothTransition (2 - x₀) = 1` of the
standard cap. -/
theorem exists_turn_iff {ξ y : ℝ} (h1 : ξ < 1) :
    (∃ t ∈ Icc (0 : ℝ) 1, ξ = turnX t ∧ y = turnY t) ↔
      (2 * y - 1) * (2 * y - 1) + 2 * Real.smoothTransition (2 - ξ / (1 - ξ)) = 1 := by
  constructor
  · rintro ⟨t, ht, e1, e2⟩
    have ht0 : 0 < t := by
      rcases ht.1.eq_or_lt with rfl | h
      · rw [turnX] at e1
        norm_num at e1
        linarith
      · exact h
    have ht1 : t < 1 := by
      rcases ht.2.eq_or_lt with rfl | h
      · rw [turnX] at e1
        norm_num at e1
        linarith
      · exact h
    have hc := capCoord_sq (turnParam t)
    rw [capProfile] at hc
    have e : 2 - (3 / 2 + turnParam t ^ 2) = 1 / 2 - turnParam t ^ 2 := by ring
    rw [e1, e2, turnY_of_mem_Ioo ht0 ht1, turnX_div ht0 ht1, e]
    linear_combination hc
  · intro h
    have hne : (1 : ℝ) - ξ ≠ 0 := by linarith
    set x₀ := ξ / (1 - ξ) with hx₀
    have hprof : capProfile (x₀ - 3 / 2) = (2 * y - 1) ^ 2 := by
      rw [capProfile]
      have e : 1 / 2 - (x₀ - 3 / 2) = 2 - x₀ := by ring
      rw [e]
      linear_combination -h
    have hδ : 0 ≤ x₀ - 3 / 2 := by
      by_contra hneg
      have h2 := capProfile_neg (not_le.1 hneg)
      have h3 := sq_nonneg (2 * y - 1)
      linarith
    set c := Real.sqrt (x₀ - 3 / 2) with hc
    have hc0 : 0 ≤ c := Real.sqrt_nonneg _
    have hc2 : c ^ 2 = x₀ - 3 / 2 := Real.sq_sqrt hδ
    have hcap : capCoord c ^ 2 = (2 * y - 1) ^ 2 := by rw [capCoord_sq, hc2, hprof]
    have hcap0 : 0 ≤ capCoord c := by
      rcases hc0.eq_or_lt with h' | h'
      · rw [← h', capCoord_zero]
      · exact (capCoord_pos h').le
    have hfac : (2 * y - 1 - capCoord c) * (2 * y - 1 + capCoord c) = 0 := by
      have e : (2 * y - 1 - capCoord c) * (2 * y - 1 + capCoord c) =
          (2 * y - 1) ^ 2 - capCoord c ^ 2 := by ring
      rw [e, hcap, sub_self]
    obtain ⟨p, hp2, hpy⟩ : ∃ p : ℝ, p ^ 2 = x₀ - 3 / 2 ∧ capCoord p = 2 * y - 1 := by
      rcases mul_eq_zero.1 hfac with h' | h'
      · exact ⟨c, hc2, by linarith⟩
      · exact ⟨-c, by rw [neg_sq, hc2], by rw [capCoord_neg]; linarith⟩
    obtain ⟨t, ht0, ht1, rfl⟩ := exists_turnParam_eq p
    have hX1 : turnX t < 1 := by
      have := mul_pos ht0 (by linarith : (0 : ℝ) < 1 - t)
      rw [turnX]
      linarith
    have hdiv : turnX t / (1 - turnX t) = ξ / (1 - ξ) := by
      rw [turnX_div ht0 ht1, hp2]
      ring
    refine ⟨t, ⟨ht0.le, ht1.le⟩, ?_, ?_⟩
    · have hne' : (1 : ℝ) - turnX t ≠ 0 := by linarith
      rw [div_eq_div_iff hne' hne] at hdiv
      linarith
    · rw [turnY_of_mem_Ioo ht0 ht1, hpy]
      ring

/-- The image of the standard cap in the chart of the left edge: the part over `x ≤ 3 / 4` of
the ribbon over the turning arc. -/
theorem mem_image_endCap_iff (q : surface × ℝ) :
    q ∈ Prod.map (leftChart (1 / 2) (1 / 2)) (id : ℝ → ℝ) '' (endCap ∩ standardHalfBall) ↔
      ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) ≤ 3 / 4 ∧
        (∃ t ∈ Icc (0 : ℝ) 1, ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = turnX t ∧
          (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = turnY t) ∧ |q.2| ≤ 1 / 4 := by
  have hξ := (q.1 : Icc (0 : ℝ) 1 × ℝ).1.2
  rw [mem_image_leftChart_iff]
  constructor
  · rintro ⟨h1, ⟨hC, hh⟩, hB⟩
    have hnn : 0 ≤ ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) /
        (1 - ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ)) := div_nonneg hξ.1 (by linarith)
    obtain ⟨h34, -, -⟩ := (mem_image_halfBall_iff q).1
      ((mem_image_leftChart_iff _ q).2 ⟨h1, hB⟩)
    rw [HalfPlaneBand.pt_val_one, HalfPlaneBand.pt_val_zero, max_eq_left hnn] at hC
    exact ⟨h34, (exists_turn_iff h1).2 hC, hh⟩
  · rintro ⟨h34, hex, hh⟩
    have h1 : ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) < 1 := by linarith
    have hnn : 0 ≤ ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) /
        (1 - ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ)) := div_nonneg hξ.1 (by linarith)
    refine ⟨h1, ⟨?_, hh⟩, ((mem_image_leftChart_iff _ q).1 ((mem_image_halfBall_iff q).2
      ⟨h34, ?_, hh.trans (by norm_num)⟩)).2⟩
    · show (HalfPlaneBand.pt _ _).1 1 * (HalfPlaneBand.pt _ _).1 1 +
        2 * Real.smoothTransition (2 - (HalfPlaneBand.pt _ _).1 0) = 1
      rw [HalfPlaneBand.pt_val_one, HalfPlaneBand.pt_val_zero, max_eq_left hnn]
      exact (exists_turn_iff h1).1 hex
    · obtain ⟨t, -, -, e2⟩ := hex
      have hy := turnY_mem_Icc t
      rw [e2, abs_le]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- The image of the upper end in the chart of the left edge: the end of the strand at the
level `0`, at the height `1`. -/
theorem mem_image_upperEnd_iff (q : surface × ℝ) :
    q ∈ Prod.map (leftChart (1 / 2) (1 / 2)) (id : ℝ → ℝ) '' upperEnd ↔
      ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0 ∧ (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = 0 ∧
        |q.2 - 1| ≤ 1 / 4 := by
  have hξ := (q.1 : Icc (0 : ℝ) 1 × ℝ).1.2
  rw [mem_image_leftChart_iff]
  constructor
  · rintro ⟨h1, e0, e1, hh⟩
    have hnn : 0 ≤ ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) /
        (1 - ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ)) := div_nonneg hξ.1 (by linarith)
    rw [HalfPlaneBand.pt_val_zero, max_eq_left hnn, div_eq_zero_iff] at e0
    rw [HalfPlaneBand.pt_val_one] at e1
    refine ⟨?_, by linarith, hh⟩
    rcases e0 with h | h
    · exact h
    · linarith
  · rintro ⟨e0, e1, hh⟩
    refine ⟨by rw [e0]; norm_num, ?_, ?_, hh⟩
    · show (HalfPlaneBand.pt _ _).1 0 = 0
      rw [HalfPlaneBand.pt_val_zero, e0]
      norm_num
    · show (HalfPlaneBand.pt _ _).1 1 = -1
      rw [HalfPlaneBand.pt_val_one, e1]
      norm_num

/-- The image of the lower end in the chart of the left edge: the end of the strand at the
level `1`, at the height `0`. -/
theorem mem_image_lowerEnd_iff (q : surface × ℝ) :
    q ∈ Prod.map (leftChart (1 / 2) (1 / 2)) (id : ℝ → ℝ) '' lowerEnd ↔
      ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0 ∧ (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = 1 ∧
        |q.2| ≤ 1 / 4 := by
  have hξ := (q.1 : Icc (0 : ℝ) 1 × ℝ).1.2
  rw [mem_image_leftChart_iff]
  constructor
  · rintro ⟨h1, e0, e1, hh⟩
    have hnn : 0 ≤ ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) /
        (1 - ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ)) := div_nonneg hξ.1 (by linarith)
    rw [HalfPlaneBand.pt_val_zero, max_eq_left hnn, div_eq_zero_iff] at e0
    rw [HalfPlaneBand.pt_val_one] at e1
    refine ⟨?_, by linarith, hh⟩
    rcases e0 with h | h
    · exact h
    · linarith
  · rintro ⟨e0, e1, hh⟩
    refine ⟨by rw [e0]; norm_num, ?_, ?_, hh⟩
    · show (HalfPlaneBand.pt _ _).1 0 = 0
      rw [HalfPlaneBand.pt_val_zero, e0]
      norm_num
    · show (HalfPlaneBand.pt _ _).1 1 = 1
      rw [HalfPlaneBand.pt_val_one, e1]
      norm_num

/-- Over the part `x > 3 / 4` of the strip the turning arc consists of the two levels `0` and
`1`. -/
theorem exists_turn_of_gt {ξ : ℝ} (h : 3 / 4 < ξ) (h1 : ξ ≤ 1) :
    (∃ t ∈ Icc (0 : ℝ) 1, turnX t = ξ ∧ turnY t = 0) ∧
      ∃ t ∈ Icc (0 : ℝ) 1, turnX t = ξ ∧ turnY t = 1 := by
  have hρ : 0 < 1 - 5 / 2 * (1 - ξ) := by linarith
  set ρ := Real.sqrt (1 - 5 / 2 * (1 - ξ)) with hρdef
  have hρ2 : ρ ^ 2 = 1 - 5 / 2 * (1 - ξ) := Real.sq_sqrt hρ.le
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 hρ
  have hρ1 : ρ ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have hw : ∀ s : ℝ, s = ρ ∨ s = -ρ →
      (1 + s) / 2 * (1 - (1 + s) / 2) = 5 / 8 * (1 - ξ) := by
    intro s hs
    have hs2 : s ^ 2 = 1 - 5 / 2 * (1 - ξ) := by
      rcases hs with rfl | rfl
      · exact hρ2
      · rw [neg_sq, hρ2]
    have e : (1 + s) / 2 * (1 - (1 + s) / 2) = (1 - s ^ 2) / 4 := by ring
    rw [e, hs2]
    ring
  constructor
  · refine ⟨(1 + -ρ) / 2, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [turnX, hw _ (Or.inr rfl)]
      ring
    · exact turnY_of_lt (by linarith) (by linarith) (by rw [hw _ (Or.inr rfl)]; linarith)
  · refine ⟨(1 + ρ) / 2, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [turnX, hw _ (Or.inl rfl)]
      ring
    · exact turnY_of_gt (by linarith) (by linarith) (by rw [hw _ (Or.inl rfl)]; linarith)

/-! ### The exchange of states -/

/-- **An exchange of states on the left edge.**  The two standard strands in the chart
`(x₀, x₁) ↦ (x₀ / (1 + x₀), (x₁ + 1) / 2)` of the left edge, with the label `μ` on the higher
left end, at the level `0`, and the label `ν` on the lower left end, at the level `1`; the same
strands with these two labels exchanged; and the ribbon over the turning arc, are related by an
exchange of states.  The labels `τ` of the right ends are the same in the three tangles. -/
theorem isStateExchange_strandTangle (μ ν : L) (τ : Bool → L) :
    StatedTangle.IsStateExchange orientation μ ν
      (strandTangle (Bigon.endLabels ![μ, ν] ![τ false, τ true]))
      (strandTangle (Bigon.endLabels ![ν, μ] ![τ false, τ true])) (turnTangle τ) := by
  refine ⟨leftChart (1 / 2) (1 / 2), id, isOrientedHalfDisc_leftChart (by norm_num) _,
    ⟨contDiff_id, fun h => by simp⟩, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · ext q
    rw [mem_inter_iff, mem_strandTangle_bands, mem_image_halfBall_iff, mem_image_endStrands_iff]
    constructor
    · rintro ⟨hq, h34, -, -⟩
      exact ⟨h34, hq⟩
    · rintro ⟨h34, hq⟩
      refine ⟨hq, h34, ?_, ?_⟩
      · rcases hq with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> norm_num
      · rcases hq with ⟨-, hh⟩ | ⟨-, hh⟩
        · have a := strandHeight_nonneg ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ)
          have b := strandHeight_le_one ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ)
          rw [abs_le] at hh ⊢
          exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
        · exact hh.trans (by norm_num)
  · ext q
    rw [mem_inter_iff, mem_turnTangle_bands, mem_image_halfBall_iff, mem_image_endCap_iff]
    constructor
    · rintro ⟨⟨t, ht, e1, e2, e3⟩, h34, -, -⟩
      exact ⟨h34, ⟨t, ht, e1, e2⟩, e3⟩
    · rintro ⟨h34, ⟨t, ht, e1, e2⟩, e3⟩
      refine ⟨⟨t, ht, e1, e2, e3⟩, h34, ?_, e3.trans (by norm_num)⟩
      have hy := turnY_mem_Icc t
      rw [e2, abs_le]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  · ext q
    have hξ := (q.1 : Icc (0 : ℝ) 1 × ℝ).1.2
    rw [mem_sdiff, mem_sdiff, mem_strandTangle_bands, mem_turnTangle_bands, mem_image_halfBall_iff]
    constructor
    · rintro ⟨hq, hn⟩
      have h34 : 3 / 4 < ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) := by
        by_contra hle
        refine hn ⟨not_lt.1 hle, ?_, ?_⟩
        · rcases hq with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> norm_num
        · rcases hq with ⟨-, hh⟩ | ⟨-, hh⟩
          · have a := strandHeight_nonneg ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ)
            have b := strandHeight_le_one ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ)
            rw [abs_le] at hh ⊢
            exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
          · exact hh.trans (by norm_num)
      obtain ⟨⟨t0, ht0, e0x, e0y⟩, ⟨t1, ht1, e1x, e1y⟩⟩ := exists_turn_of_gt h34 hξ.2
      refine ⟨?_, hn⟩
      rcases hq with ⟨e, hh⟩ | ⟨e, hh⟩
      · rw [strandHeight_of_ge (by linarith) hξ.2, sub_zero] at hh
        exact ⟨t0, ht0, e0x.symm, by rw [e, e0y], hh⟩
      · exact ⟨t1, ht1, e1x.symm, by rw [e, e1y], hh⟩
    · rintro ⟨⟨t, ht, e1, e2, e3⟩, hn⟩
      have hy := turnY_mem_Icc t
      have h34 : 3 / 4 < ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) := by
        by_contra hle
        refine hn ⟨not_lt.1 hle, ?_, e3.trans (by norm_num)⟩
        rw [e2, abs_le]
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hw : t * (1 - t) < 5 / 32 := by
        rw [e1, turnX] at h34
        linarith
      refine ⟨?_, hn⟩
      rcases lt_trichotomy t (1 / 2) with hlt | heq | hgt
      · left
        refine ⟨by rw [e2, turnY_of_lt ht.1 hlt (by linarith)], ?_⟩
        rw [strandHeight_of_ge (by linarith) hξ.2, sub_zero]
        exact e3
      · exfalso
        rw [heq] at hw
        norm_num at hw
      · right
        exact ⟨by rw [e2, turnY_of_gt hgt ht.2 (by linarith)], e3⟩
  · intro p hp hb hcc
    exfalso
    obtain ⟨t, ht, e1, -⟩ := (mem_turnTangle_bands τ p).1 hp
    have h0 : ((leftChart (1 / 2) (1 / 2) 0 : surface) : Icc (0 : ℝ) 1 × ℝ).1 = (0 : ℝ) := by
      have hz : (0 : EuclideanHalfSpace 2).1 0 = 0 := rfl
      rw [coe_leftChart, Bigon.leftChart_fst_coe, hz, zero_div]
    have hb0 : leftChart (1 / 2) (1 / 2) 0 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface :=
      (mem_boundary_iff _).2 (Or.inl h0)
    have h := (ends_of_connectedComponentIn_eq hb hb0 hcc).1
    have hX := (turnX_mem_Icc ht).1
    rw [h0] at h
    linarith
  · funext l
    ext q
    have l00 : Bigon.endLabels ![μ, ν] ![τ false, τ true] 0 false = μ := rfl
    have l01 : Bigon.endLabels ![μ, ν] ![τ false, τ true] 0 true = τ false := rfl
    have l10 : Bigon.endLabels ![μ, ν] ![τ false, τ true] 1 false = ν := rfl
    have l11 : Bigon.endLabels ![μ, ν] ![τ false, τ true] 1 true = τ true := rfl
    rw [mem_strandTangle_ends, l00, l01, l10, l11]
    simp only [addEnds, mem_union, mem_ofPred_eq, mem_turnTangle_ends, mem_image_upperEnd_iff,
      mem_image_lowerEnd_iff]
    tauto
  · funext l
    ext q
    have l00 : Bigon.endLabels ![ν, μ] ![τ false, τ true] 0 false = ν := rfl
    have l01 : Bigon.endLabels ![ν, μ] ![τ false, τ true] 0 true = τ false := rfl
    have l10 : Bigon.endLabels ![ν, μ] ![τ false, τ true] 1 false = μ := rfl
    have l11 : Bigon.endLabels ![ν, μ] ![τ false, τ true] 1 true = τ true := rfl
    rw [mem_strandTangle_ends, l00, l01, l10, l11]
    simp only [addEnds, mem_union, mem_ofPred_eq, mem_turnTangle_ends, mem_image_upperEnd_iff,
      mem_image_lowerEnd_iff]
    tauto

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- **The state exchange relation for two parallel arcs.**  In the stated skein module of the
strip without the point `(1, 1/2)`, take two parallel arcs at the levels `0` and `1` whose left
ends are in positive order: the left end at the level `0` is the higher one.  Their class with
the state `-` on the higher and the state `+` on the lower left end is `q² = r⁴` times their
class with these two states exchanged plus `q^(-1/2) = r⁻¹` times the class of the right cap,
the arc around the removed point that joins the two right ends. -/
theorem mk_pairTangle_twist_neg_pos (ρ : Fin 2 → ℤˣ) (hr : Fin 2 → ℝ) :
    StatedSkein.mk orientation R r
        (pairTangle ![1, 0] Bigon.separated_twist₂ hr (Bigon.endLabels ![-1, 1] ρ)) =
      ((r ^ 4 : Rˣ) : R) • StatedSkein.mk orientation R r
          (pairTangle ![1, 0] Bigon.separated_twist₂ hr (Bigon.endLabels ![1, -1] ρ)) +
        ((r⁻¹ : Rˣ) : R) • StatedSkein.mk orientation R r
          (rightCapTangle fun b => bif b then ρ 1 else ρ 0) := by
  have hρ : ∀ η : Fin 2 → ℤˣ, Bigon.endLabels η ρ =
      Bigon.endLabels η ![(fun b => bif b then ρ 1 else ρ 0) false,
        (fun b => bif b then ρ 1 else ρ 0) true] := by
    intro η
    funext j b
    fin_cases j <;> cases b <;> rfl
  have key := StatedSkein.mk_stateExchange (R := R) (r := r)
    (isStateExchange_strandTangle (-1 : ℤˣ) 1 fun b => bif b then ρ 1 else ρ 0)
  rw [← hρ, ← hρ, StatedSkein.mk_eq_of_isotopic (isotopic_strandTangle _ hr),
    StatedSkein.mk_eq_of_isotopic (isotopic_strandTangle _ hr),
    StatedSkein.mk_eq_of_isotopic (isotopic_turnTangle _)] at key
  exact key

/-- **Height exchange for two ends with the states `-` and `+`** (the relation
`q^(3/2) [first end higher] - q^(-3/2) [second end higher] = (q² - q⁻²) [cap]`).  In the stated
skein module of the strip without the point `(1, 1/2)`, take two parallel arcs at the levels `0`
and `1` whose left ends have the states `-` at the level `0` and `+` at the level `1`; on the
left edge, oriented downwards, the end at the level `1` comes first.  Then `r³` times the class
of the diagram in which this first end is the higher one, minus `r⁻³` times the class of the
diagram in which the second end is the higher one, is `r⁴ - r⁻⁴` times the class of the right
cap. -/
theorem mk_pairTangle_flat_neg_pos (ρ : Fin 2 → ℤˣ) (hr hr' : Fin 2 → ℝ) :
    ((r ^ 3 : Rˣ) : R) • StatedSkein.mk orientation R r
          (pairTangle ![0, 1] Bigon.separated_flat₂ hr (Bigon.endLabels ![-1, 1] ρ)) -
        (((r ^ 3)⁻¹ : Rˣ) : R) • StatedSkein.mk orientation R r
          (pairTangle ![1, 0] Bigon.separated_twist₂ hr' (Bigon.endLabels ![-1, 1] ρ)) =
      (((r ^ 4 : Rˣ) : R) - (((r ^ 4)⁻¹ : Rˣ) : R)) • StatedSkein.mk orientation R r
        (rightCapTangle fun b => bif b then ρ 1 else ρ 0) := by
  have hinf : Bigon.inftyLabels (Bigon.endLabels ![-1, 1] ρ) = Bigon.endLabels ![1, -1] ρ := by
    funext j b
    fin_cases j <;> cases b <;> rfl
  have hcap : Bigon.zeroLabels (Bigon.endLabels ![-1, 1] ρ) 1 =
      fun b => bif b then ρ 1 else ρ 0 := by
    funext b
    cases b <;> rfl
  have hflat := mk_pairTangle_flat R r (Bigon.endLabels ![-1, 1] ρ) hr hr'
  rw [hinf, mk_capTangle_pos_neg R r _ rfl rfl, hcap] at hflat
  have hex := mk_pairTangle_twist_neg_pos R r ρ hr'
  rw [hflat, hex]
  simp only [smul_add, smul_smul, sub_smul]
  have e1 : ((r ^ 3 : Rˣ) : R) * (((r ^ 2 : Rˣ) : R) * ((r⁻¹ : Rˣ) : R)) = ((r ^ 4 : Rˣ) : R) := by
    rw [← Units.val_mul, ← Units.val_mul]
    congr 1
    group
  have e2 : ((r ^ 3 : Rˣ) : R) * (((r ^ 2)⁻¹ : Rˣ) : R) =
      (((r ^ 3)⁻¹ : Rˣ) : R) * ((r ^ 4 : Rˣ) : R) := by
    rw [← Units.val_mul, ← Units.val_mul]
    congr 1
    group
  have e3 : (((r ^ 3)⁻¹ : Rˣ) : R) * ((r⁻¹ : Rˣ) : R) = (((r ^ 4)⁻¹ : Rˣ) : R) := by
    rw [← Units.val_mul]
    congr 1
    group
  rw [e1, e2, e3]
  abel


/-! ### The left cap alone and the value of the two caps with the states `-` and `+` -/

section LeftCap

variable {L : Type*}

/-- A subfamily of a family of ribbons of a tangle of the surface is a family of ribbons of a
tangle of the surface. -/
theorem IsRibbonFamily.comp_injective {m m' : ℕ} {X Y H : Fin m → ℝ → ℝ}
    (h : IsRibbonFamily X Y H) {e : Fin m' → Fin m} (he : Function.Injective e) :
    IsRibbonFamily (fun j => X (e j)) (fun j => Y (e j)) (fun j => H (e j)) where
  contDiffOn_fst := fun j => h.contDiffOn_fst (e j)
  contDiffOn_snd := fun j => h.contDiffOn_snd (e j)
  contDiffOn_height := fun j => h.contDiffOn_height (e j)
  mem_Icc := fun j => h.mem_Icc (e j)
  boundary_iff := fun j => h.boundary_iff (e j)
  velocity := fun j => h.velocity (e j)
  separated := fun j j' t ht t' ht' e1 e2 =>
    (h.separated (e j) (e j') t ht t' ht' e1 e2).imp_left fun hh => ⟨he hh.1, hh.2⟩
  ne_notch := fun j => h.ne_notch (e j)
  ends_separated := fun j j' t ht t' ht' e1 e2 =>
    (h.ends_separated (e j) (e j') t ht t' ht' e1 e2).imp_left fun hh => ⟨he hh.1, hh.2⟩

/-- Two tangles of ribbons over the same curves are isotopic when every stage of the
straight-line homotopy between their heights is a family of ribbons of a tangle of the
surface. -/
theorem isotopic_ribbonTangle_heights {m : ℕ} {X Y H₀ H₁ : Fin m → ℝ → ℝ}
    (h₀ : IsRibbonFamily X Y H₀) (h₁ : IsRibbonFamily X Y H₁)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsRibbonFamily X Y (fun j t => (1 - u) * H₀ j t + u * H₁ j t))
    (σ : Fin m → Bool → L) :
    (ribbonTangle X Y H₀ h₀ σ).IsotopicB (ribbonTangle X Y H₁ h₁ σ) :=
  isotopic_ribbonTangle_of_eq (X := fun _ => X) (Y := fun _ => Y)
    (H := fun u j t => (1 - u) * H₀ j t + u * H₁ j t)
    (fun j => (h₀.contDiffOn_fst j).comp contDiff_snd.contDiffOn fun _ hp => hp.2)
    (fun j => (h₀.contDiffOn_snd j).comp contDiff_snd.contDiffOn fun _ hp => hp.2)
    (fun j => Bigon.contDiffOn_segment_prod (h₀.contDiffOn_height j) (h₁.contDiffOn_height j))
    h h₀ h₁ rfl rfl (by funext j t; simp) rfl rfl (by funext j t; simp) σ

/-- The two caps, with any smooth heights for which the heights of the two ends of the left cap
differ by more than `1 / 2`, are ribbons of a tangle of the surface: the two ends of the right
cap lie on the two different right edges, so their heights are not compared. -/
theorem isRibbonFamily_capHeights {H : Fin 2 → ℝ → ℝ}
    (hH : ∀ j, ContDiffOn ℝ ∞ (H j) (Icc 0 1)) (h0 : 1 / 2 < |H 0 0 - H 0 1|) :
    IsRibbonFamily Bigon.capX Bigon.capY H := by
  have h := Bigon.isRibbonFamily_cap.triangle ne_notch_cap
  refine ⟨h.contDiffOn_fst, h.contDiffOn_snd, hH, h.mem_Icc, h.boundary_iff, h.velocity, ?_,
    h.ne_notch, ?_⟩
  · intro j j' t ht t' _ e1 e2
    have htt' : t = t' := by
      rw [Bigon.capY_apply, Bigon.capY_apply] at e2
      linarith
    subst htt'
    have hu := Bigon.mul_one_sub_mem_Icc ht
    have hpos : (0 : ℝ) < 1 + t * (1 - t) := by linarith [hu.1]
    have hne : Bigon.capX 0 t ≠ Bigon.capX 1 t := by
      rw [Bigon.capX_zero, Bigon.capX_one, Ne, div_left_inj' hpos.ne']
      linarith [hu.2]
    left
    refine ⟨?_, rfl⟩
    fin_cases j <;> fin_cases j'
    · rfl
    · exact absurd e1 hne
    · exact absurd e1.symm hne
    · rfl
  · have h00 : Bigon.capX 0 0 = 0 := by norm_num [Bigon.capX_zero]
    have h01 : Bigon.capX 0 1 = 0 := by norm_num [Bigon.capX_zero]
    have h10 : Bigon.capX 1 0 = 1 := by norm_num [Bigon.capX_one]
    have h11 : Bigon.capX 1 1 = 1 := by norm_num [Bigon.capX_one]
    intro j j' t ht t' ht' e hside
    fin_cases j <;> fin_cases j' <;> rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl <;>
      first
      | exact Or.inl ⟨rfl, rfl⟩
      | exact Or.inr h0
      | exact Or.inr (by rw [abs_sub_comm]; exact h0)
      | (exfalso
         simp only [Fin.zero_eta, Fin.mk_one, h00, h01, h10, h11] at e
         norm_num at e
         done)
      | (exfalso
         have hs := hside (by first | exact h10 | exact h11)
         rw [Bigon.capY_apply, Bigon.capY_apply] at hs
         norm_num at hs)

/-- The heights of the two caps when the left cap is stacked above the right cap: the left cap
descends from the height `2` at `(0, -8)` to the height `1` at `(0, 8)`, the right cap rises
from the height `-3 / 2` at `(1, -8)` to the height `-1 / 2` at `(1, 8)`. -/
def stackCapH : Fin 2 → ℝ → ℝ := ![fun t => 2 - t, fun t => t - 3 / 2]

theorem isRibbonFamily_stackCap : IsRibbonFamily Bigon.capX Bigon.capY stackCapH :=
  isRibbonFamily_capHeights
    (Fin.forall_fin_two.2 ⟨ContDiff.contDiffOn (f := fun t : ℝ => 2 - t) (by fun_prop),
      ContDiff.contDiffOn (f := fun t : ℝ => t - 3 / 2) (by fun_prop)⟩)
    (by
      show 1 / 2 < |(2 : ℝ) - 0 - (2 - 1)|
      norm_num)

/-- The points of the ends with the label `l` of the two caps at any heights. -/
theorem mem_capRibbon_ends {H : Fin 2 → ℝ → ℝ} (h : IsRibbonFamily Bigon.capX Bigon.capY H)
    (σ : Fin 2 → Bool → L) (l : L) (q : surface × ℝ) :
    q ∈ (ribbonTangle Bigon.capX Bigon.capY H h σ).1.2 l ↔
      ((σ 0 false = l ∧ ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0 ∧
            (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = -8 ∧ |q.2 - H 0 0| ≤ 1 / 4) ∨
          (σ 0 true = l ∧ ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0 ∧
            (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = 8 ∧ |q.2 - H 0 1| ≤ 1 / 4)) ∨
        ((σ 1 false = l ∧ ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 ∧
            (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = -8 ∧ |q.2 - H 1 0| ≤ 1 / 4) ∨
          (σ 1 true = l ∧ ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 ∧
            (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = 8 ∧ |q.2 - H 1 1| ≤ 1 / 4)) := by
  have h00 : Bigon.capX 0 0 = 0 := by norm_num [Bigon.capX_zero]
  have h01 : Bigon.capX 0 1 = 0 := by norm_num [Bigon.capX_zero]
  have h10 : Bigon.capX 1 0 = 1 := by norm_num [Bigon.capX_one]
  have h11 : Bigon.capX 1 1 = 1 := by norm_num [Bigon.capX_one]
  have y0 : ∀ j, Bigon.capY j 0 = -8 := fun j => by norm_num [Bigon.capY_apply]
  have y1 : ∀ j, Bigon.capY j 1 = 8 := fun j => by norm_num [Bigon.capY_apply]
  rw [mem_ribbonTangle_ends, Fin.exists_fin_two, h00, h01, h10, h11, y0, y0, y1, y1]

/-- The right cap lowered by `1`, as a stated tangle of the surface: it lies below the height
`-1 / 4`. -/
def lowCapTangle (τ : Bool → L) : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) L :=
  ribbonTangle (fun _ : Fin 1 => Bigon.capX 1) (fun _ => Bigon.capY 1) (fun _ => stackCapH 1)
    (isRibbonFamily_stackCap.comp_injective (e := fun _ : Fin 1 => (1 : Fin 2))
      (Function.injective_of_subsingleton _)) fun _ => τ

/-- The points of the lowered right cap. -/
theorem mem_lowCapTangle_bands (τ : Bool → L) (q : surface × ℝ) :
    q ∈ (lowCapTangle τ).1.1 ↔
      ∃ t ∈ Icc (0 : ℝ) 1, ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = Bigon.capX 1 t ∧
        (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = Bigon.capY 1 t ∧ |q.2 - stackCapH 1 t| ≤ 1 / 4 := by
  rw [lowCapTangle, mem_ribbonTangle_bands]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩

/-- The points of the ends of the lowered right cap with the label `l`. -/
theorem mem_lowCapTangle_ends (τ : Bool → L) (l : L) (q : surface × ℝ) :
    q ∈ (lowCapTangle τ).1.2 l ↔
      (τ false = l ∧ ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 ∧
          (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = -8 ∧ |q.2 - stackCapH 1 0| ≤ 1 / 4) ∨
        (τ true = l ∧ ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 ∧
          (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = 8 ∧ |q.2 - stackCapH 1 1| ≤ 1 / 4) := by
  have h10 : Bigon.capX 1 0 = 1 := by norm_num [Bigon.capX_one]
  have h11 : Bigon.capX 1 1 = 1 := by norm_num [Bigon.capX_one]
  have y0 : Bigon.capY 1 0 = -8 := by norm_num [Bigon.capY_apply]
  have y1 : Bigon.capY 1 1 = 8 := by norm_num [Bigon.capY_apply]
  rw [lowCapTangle, mem_ribbonTangle_ends, h10, h11, y0, y1]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩

/-- The lowered right cap is isotopic to the right cap. -/
theorem isotopic_lowCapTangle (τ : Bool → L) : (lowCapTangle τ).IsotopicB (rightCapTangle τ) :=
  isotopic_ribbonTangle_heights _ _
    (fun u _ => (isRibbonFamily_capHeights
      (H := ![fun t => 2 - t, fun t => (1 - u) * stackCapH 1 t + u * Bigon.capH 1 t])
      (Fin.forall_fin_two.2 ⟨ContDiff.contDiffOn (f := fun t : ℝ => 2 - t) (by fun_prop),
        ContDiff.contDiffOn (f := fun t : ℝ => (1 - u) * (t - 3 / 2) + u * (t - 1 / 2))
          (by fun_prop)⟩)
      (by
        show 1 / 2 < |(2 : ℝ) - 0 - (2 - 1)|
        norm_num)).comp_injective (e := fun _ : Fin 1 => (1 : Fin 2))
      (Function.injective_of_subsingleton _)) fun _ => τ

/-- The chart `(x₀, x₁) ↦ (x₀ / (1 + x₀), a x₁ + b)` of the left edge is injective for
`a ≠ 0`. -/
theorem injective_leftChart {a : ℝ} (ha : a ≠ 0) (b : ℝ) : Function.Injective (leftChart a b) := by
  intro x y h
  have h' : Bigon.leftChart a b x = Bigon.leftChart a b y := by
    have h'' := congrArg Subtype.val h
    rwa [coe_leftChart, coe_leftChart] at h''
  have hpos : ∀ z : EuclideanHalfSpace 2, 0 < 1 + z.1 0 := fun z => by
    have := z.2
    linarith
  have h0 : x.1 0 / (1 + x.1 0) = y.1 0 / (1 + y.1 0) := by
    rw [← Bigon.leftChart_fst_coe a b x, ← Bigon.leftChart_fst_coe a b y, h']
  have h1 : a * x.1 1 + b = a * y.1 1 + b := congrArg Prod.snd h'
  have h0' : x.1 0 = y.1 0 := by
    rw [div_eq_div_iff (hpos x).ne' (hpos y).ne'] at h0
    linarith
  have h1' : x.1 1 = y.1 1 := mul_left_cancel₀ ha (add_right_cancel h1)
  apply Subtype.ext
  ext i
  fin_cases i
  · exact h0'
  · exact h1'

/-- **The chart of the left edge as an embedding of surfaces with boundary.**  For `a > 0` the
map `(x₀, x₁) ↦ (x₀ / (1 + x₀), a x₁ + b)` is an embedding of the half-plane in the surface that
preserves orientation and sends the boundary line to the left edge. -/
theorem isMarkedEmbedding_leftChart {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IsMarkedEmbedding halfPlaneOrientation orientation ((𝓡∂ 2).boundary (EuclideanHalfSpace 2))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) (leftChart a b) := by
  obtain ⟨h1, h2, -, h4⟩ := isOrientedHalfDisc_leftChart ha b
  have hb : ∀ x ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2),
      leftChart a b x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface :=
    fun x hx => (h4 x).2 ((Manifold.mem_boundary_euclideanHalfSpace_iff x).1 hx)
  exact ⟨h1, injective_leftChart ha.ne' b, h2, hb, hb, fun x hx y hy _ => by
    rw [isPreconnected_boundary_halfPlane.connectedComponentIn hx,
      isPreconnected_boundary_halfPlane.connectedComponentIn hy]⟩

/-- The left cap alone, as a stated tangle of the surface: the image of the standard trivial arc
of the half-plane under the chart `(x₀, x₁) ↦ (x₀ / (1 + x₀), 8 x₁)` of the left edge, with the
heights unchanged; `μ` is the label of its higher end, over `(0, -8)` at the height `1`, and `ν`
the label of its lower end, over `(0, 8)` at the height `0`. -/
def leftCapTangle (μ ν : L) : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) L :=
  (returnTangle μ ν).mapEmbedding (isMarkedEmbedding_leftChart (a := 8) (by norm_num) 0)

/-- A point of the thickened surface lies in the image of a set of the thickened half-plane
under the chart `(x₀, x₁) ↦ (x₀ / (1 + x₀), 8 x₁)`, with the heights unchanged, exactly when the
point at distance `1 / 2` below it lies in the image of the set under the same chart of the
strip with the heights lowered by `1 / 2`. -/
theorem mem_image_leftChart_eight_iff (A : Set (EuclideanHalfSpace 2 × ℝ)) (q : surface × ℝ) :
    q ∈ Prod.map (leftChart 8 0) (id : ℝ → ℝ) '' A ↔
      (((q.1 : Icc (0 : ℝ) 1 × ℝ), q.2 - 1 / 2) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) ∈
        Prod.map (Bigon.leftChart 8 0) (fun h : ℝ => h - 1 / 2) '' A := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, Prod.ext (coe_leftChart 8 0 p.1).symm rfl⟩
  · rintro ⟨p, hp, e⟩
    refine ⟨p, hp, Prod.ext (Subtype.ext ((coe_leftChart 8 0 p.1).trans (congrArg Prod.fst e))) ?_⟩
    have h2 : p.2 - 1 / 2 = q.2 - 1 / 2 := congrArg Prod.snd e
    show p.2 = q.2
    linarith

/-- The points of the left cap. -/
theorem mem_leftCapTangle_bands (μ ν : L) (q : surface × ℝ) :
    q ∈ (leftCapTangle μ ν).1.1 ↔
      ∃ t ∈ Icc (0 : ℝ) 1, ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = Bigon.capX 0 t ∧
        (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = Bigon.capY 0 t ∧ |q.2 - 1 - (-t)| ≤ 1 / 4 := by
  rw [leftCapTangle, StatedTangle.mapEmbedding_fst, returnTangle_bands]
  change q ∈ Prod.map (leftChart 8 0) (id : ℝ → ℝ) '' returnArc ↔ _
  rw [mem_image_leftChart_eight_iff, Bigon.mem_image_leftChart_returnArc]
  refine exists_congr fun t => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => ?_
  have e : q.2 - 1 / 2 - Bigon.capH 0 t = q.2 - 1 - (-t) := by
    rw [Bigon.capH_zero]
    ring
  show |q.2 - 1 / 2 - Bigon.capH 0 t| ≤ 1 / 4 ↔ _
  rw [e]

/-- The points of the ends of the left cap with the label `l`. -/
theorem mem_leftCapTangle_ends (μ ν l : L) (q : surface × ℝ) :
    q ∈ (leftCapTangle μ ν).1.2 l ↔
      (μ = l ∧ ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0 ∧
          (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = -8 ∧ |q.2 - 1| ≤ 1 / 4) ∨
        (ν = l ∧ ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0 ∧
          (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = 8 ∧ |q.2| ≤ 1 / 4) := by
  have hU : ∀ q' : surface × ℝ, q' ∈ Prod.map (leftChart 8 0) (id : ℝ → ℝ) '' upperEnd ↔
      ((q'.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0 ∧ (q'.1 : Icc (0 : ℝ) 1 × ℝ).2 = -8 ∧
        |q'.2 - 1| ≤ 1 / 4 := by
    intro q'
    rw [mem_image_leftChart_eight_iff, Bigon.mem_image_leftChart_upperEnd]
    have e : q'.2 - 1 / 2 - 1 / 2 = q'.2 - 1 := by ring
    show _ ∧ _ ∧ |q'.2 - 1 / 2 - 1 / 2| ≤ 1 / 4 ↔ _
    rw [e]
  have hL : ∀ q' : surface × ℝ, q' ∈ Prod.map (leftChart 8 0) (id : ℝ → ℝ) '' lowerEnd ↔
      ((q'.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0 ∧ (q'.1 : Icc (0 : ℝ) 1 × ℝ).2 = 8 ∧
        |q'.2| ≤ 1 / 4 := by
    intro q'
    rw [mem_image_leftChart_eight_iff, Bigon.mem_image_leftChart_lowerEnd]
    have e : q'.2 - 1 / 2 + 1 / 2 = q'.2 := by ring
    show _ ∧ _ ∧ |q'.2 - 1 / 2 + 1 / 2| ≤ 1 / 4 ↔ _
    rw [e]
  rw [leftCapTangle, StatedTangle.mapEmbedding_snd]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases (mem_returnTangle_ends μ ν l p).1 hp with ⟨hp', hl⟩ | ⟨hp', hl⟩
    · exact Or.inl ⟨hl, (hU _).1 ⟨p, hp', rfl⟩⟩
    · exact Or.inr ⟨hl, (hL _).1 ⟨p, hp', rfl⟩⟩
  · rintro (⟨hl, hq⟩ | ⟨hl, hq⟩)
    · obtain ⟨p, hp', rfl⟩ := (hU q).2 hq
      exact ⟨p, (mem_returnTangle_ends μ ν l p).2 (Or.inl ⟨hp', hl⟩), rfl⟩
    · obtain ⟨p, hp', rfl⟩ := (hL q).2 hq
      exact ⟨p, (mem_returnTangle_ends μ ν l p).2 (Or.inr ⟨hp', hl⟩), rfl⟩

/-- **The stack of the left cap above the right cap.**  The stack of the left cap alone above
the lowered right cap is isotopic to the two caps at the heights `stackCapH`; the ends keep
their labels. -/
theorem isotopic_stack_leftCapTangle (σ : Fin 2 → Bool → L) :
    ((leftCapTangle (σ 0 false) (σ 0 true)).stack (lowCapTangle (σ 1))).IsotopicB
      (ribbonTangle Bigon.capX Bigon.capY stackCapH isRibbonFamily_stackCap σ) := by
  refine StatedTangle.isotopic_stack_of_le (fun p hp => ?_) (fun q hq => ?_)
    (Prod.ext (Set.ext fun q => ?_) (funext fun l => Set.ext fun q => ?_))
  · obtain ⟨t, ht, -, -, h3⟩ := (mem_leftCapTangle_bands _ _ p).1 hp
    have h4 := (abs_le.1 h3).1
    linarith [ht.2]
  · obtain ⟨t, ht, -, -, h3⟩ := (mem_lowCapTangle_bands _ q).1 hq
    have h4 : q.2 - (t - 3 / 2) ≤ 1 / 4 := (abs_le.1 h3).2
    linarith [ht.2]
  · show q ∈ (ribbonTangle Bigon.capX Bigon.capY stackCapH isRibbonFamily_stackCap σ).1.1 ↔ _
    rw [mem_ribbonTangle_bands, Fin.exists_fin_two, mem_union, mem_image_add_one, Prod.map_id,
      image_id, mem_leftCapTangle_bands, mem_lowCapTangle_bands]
    refine or_congr (exists_congr fun t => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => ?_) Iff.rfl
    have e : q.2 - stackCapH 0 t = q.2 - 1 - 1 - (-t) := by
      show q.2 - (2 - t) = _
      ring
    rw [e]
  · show q ∈ (ribbonTangle Bigon.capX Bigon.capY stackCapH isRibbonFamily_stackCap σ).1.2 l ↔ _
    rw [mem_capRibbon_ends, mem_union, mem_image_add_one, Prod.map_id, image_id,
      mem_leftCapTangle_ends, mem_lowCapTangle_ends]
    have e1 : q.2 - stackCapH 0 0 = q.2 - 1 - 1 := by
      show q.2 - (2 - 0) = _
      ring
    have e2 : q.2 - stackCapH 0 1 = q.2 - 1 := by
      show q.2 - (2 - 1) = _
      ring
    rw [e1, e2]

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- **The two caps with the states `-` and `+` on the left cap.**  When the higher end of the
left cap has the state `-` and its lower end the state `+`, the class of the two caps is
`-q^(-5/2) = -r⁻⁵` times the class of the right cap.  The chart of the left edge embeds the
half-plane in the surface, and it induces a linear map of stated skein modules; this map sends
the trivial arc of the half-plane, whose class is `-r⁻⁵` times the class of the empty tangle, to
the left cap alone, and the two caps are the product of the left cap and the right cap. -/
theorem mk_capTangle_neg_pos (σ : Fin 2 → Bool → ℤˣ) (h0 : σ 0 false = -1) (h1 : σ 0 true = 1) :
    StatedSkein.mk orientation R r (capTangle σ) =
      -((((r ^ 5)⁻¹ : Rˣ) : R) • StatedSkein.mk orientation R r (rightCapTangle (σ 1))) := by
  obtain ⟨F, hF⟩ := StatedSkein.exists_linearMap_mapEmbedding R r
    (isMarkedEmbedding_leftChart (a := 8) (by norm_num) 0)
  have hE : (emptyHalfPlaneTangle ℤˣ).mapEmbedding
      (isMarkedEmbedding_leftChart (a := 8) (by norm_num) 0) =
      StatedTangle.empty ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) ℤˣ :=
    Subtype.ext (Prod.ext (image_empty _) (funext fun _ => image_empty _))
  have key : StatedSkein.mk orientation R r (leftCapTangle (-1 : ℤˣ) 1) =
      -((((r ^ 5)⁻¹ : Rˣ) : R) • (1 : StatedSkein orientation R r)) := by
    have h := congrArg F (StatedSkein.mk_returnTangle_neg_pos R r)
    rw [map_neg, map_smul, hF, hF, hE, ← StatedSkein.one_def] at h
    exact h
  have hiso := isotopic_stack_leftCapTangle σ
  rw [h0, h1] at hiso
  have hcap : (ribbonTangle Bigon.capX Bigon.capY stackCapH isRibbonFamily_stackCap σ).IsotopicB
      (capTangle σ) :=
    isotopic_ribbonTangle_heights _ _ (fun u _ => isRibbonFamily_capHeights
      (Fin.forall_fin_two.2
        ⟨ContDiff.contDiffOn (f := fun t : ℝ => (1 - u) * (2 - t) + u * (1 / 2 - t)) (by fun_prop),
          ContDiff.contDiffOn (f := fun t : ℝ => (1 - u) * (t - 3 / 2) + u * (t - 1 / 2))
            (by fun_prop)⟩)
      (by
        show 1 / 2 < |(1 - u) * ((2 : ℝ) - 0) + u * (1 / 2 - 0) -
          ((1 - u) * (2 - 1) + u * (1 / 2 - 1))|
        have e : (1 - u) * ((2 : ℝ) - 0) + u * (1 / 2 - 0) -
            ((1 - u) * (2 - 1) + u * (1 / 2 - 1)) = 1 := by ring
        rw [e]
        norm_num)) σ
  have key2 := congrArg (fun x => x * StatedSkein.mk orientation R r (lowCapTangle (σ 1))) key
  simp only [neg_mul, smul_mul_assoc, one_mul] at key2
  rw [StatedSkein.mk_mul_mk, StatedSkein.mk_eq_of_isotopic hiso,
    StatedSkein.mk_eq_of_isotopic hcap,
    StatedSkein.mk_eq_of_isotopic (isotopic_lowCapTangle (σ 1))] at key2
  exact key2

/-- **Height exchange for two ends with the states `+` and `-`** (the relation
`[first end higher] = q [second end higher]`).  In the stated skein module of the strip without
the point `(1, 1/2)`, take two parallel arcs at the levels `0` and `1` whose left ends have the
states `+` at the level `0` and `-` at the level `1`; on the left edge, oriented downwards, the
end at the level `1` comes first.  Then the class of the diagram in which this first end is the
higher one is `q = r²` times the class of the diagram in which the second end is the higher
one, whatever the heights and the states of the right ends. -/
theorem mk_pairTangle_flat_pos_neg (ρ : Fin 2 → ℤˣ) (hr hr' : Fin 2 → ℝ) :
    StatedSkein.mk orientation R r
        (pairTangle ![0, 1] Bigon.separated_flat₂ hr (Bigon.endLabels ![1, -1] ρ)) =
      ((r ^ 2 : Rˣ) : R) • StatedSkein.mk orientation R r
        (pairTangle ![1, 0] Bigon.separated_twist₂ hr' (Bigon.endLabels ![1, -1] ρ)) := by
  have hinf : Bigon.inftyLabels (Bigon.endLabels ![1, -1] ρ) = Bigon.endLabels ![-1, 1] ρ := by
    funext j b
    fin_cases j <;> cases b <;> rfl
  have hcap : Bigon.zeroLabels (Bigon.endLabels ![1, -1] ρ) 1 =
      fun b => bif b then ρ 1 else ρ 0 := by
    funext b
    cases b <;> rfl
  rw [mk_pairTangle_flat R r (Bigon.endLabels ![1, -1] ρ) hr hr', hinf,
    mk_capTangle_neg_pos R r _ rfl rfl, hcap, mk_pairTangle_twist_neg_pos R r ρ hr']
  simp only [smul_add, smul_smul, smul_neg]
  have e1 : ((r ^ 2 : Rˣ) : R) * (((r ^ 5)⁻¹ : Rˣ) : R) =
      (((r ^ 2)⁻¹ : Rˣ) : R) * ((r⁻¹ : Rˣ) : R) := by
    rw [← Units.val_mul, ← Units.val_mul]
    congr 1
    group
  have e2 : (((r ^ 2)⁻¹ : Rˣ) : R) * ((r ^ 4 : Rˣ) : R) = ((r ^ 2 : Rˣ) : R) := by
    rw [← Units.val_mul]
    congr 1
    group
  rw [e1, e2]
  abel

end LeftCap

end BigonTriangle

end Skein
