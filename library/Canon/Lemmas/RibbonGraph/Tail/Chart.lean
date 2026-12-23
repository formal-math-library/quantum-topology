/-
The continuations of the legs of a coupon in the chart of its tail.
-/
import Canon.Lemmas.RibbonGraph.Tail.Legs
import Canon.Lemmas.RibbonGraph.Tail.Cross

/-!
# The continuations of the legs in the chart of a tail

For a system of tails of a ribbon diagram, the plane curves that continue the legs of a coupon
stay in the unit square and the band of its tail, start at the points where the legs are
attached, are injective and pairwise disjoint, and end on the lower edge of the band on their
columns.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace Tail

variable {c : Fin D.graph.coupons} (T : D.Tail c)

theorem depth_pos : 0 < T.depth := T.margin_pos.trans T.margin_lt

theorem chart_eq_plaque {q : ℝ × ℝ} (hq : q ∈ unitSquare) : T.chart q = D.plaque c q :=
  T.chart_eq q (lt_of_lt_of_le (neg_lt_zero.2 T.margin_pos) hq.2.1)

/-- Above the height `-margin` the derivative of the chart is that of the square of the
coupon. -/
theorem fderiv_chart {q : ℝ × ℝ} (hq : -T.margin < q.2) :
    fderiv ℝ T.chart q = fderiv ℝ (D.plaque c) q := by
  have hopen : IsOpen {q : ℝ × ℝ | -T.margin < q.2} := isOpen_lt continuous_const continuous_snd
  have : T.chart =ᶠ[nhds q] D.plaque c := by
    filter_upwards [hopen.mem_nhds hq] with q' hq'
    exact T.chart_eq q' hq'
  exact this.fderiv_eq

theorem fderiv_chart_of_mem {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    fderiv ℝ T.chart q = fderiv ℝ (D.plaque c) q :=
  T.fderiv_chart (lt_of_lt_of_le (neg_lt_zero.2 T.margin_pos) hq.2.1)

theorem subset_region_right : T.band ⊆ T.region := subset_union_right

/-- Below the height `margin - depth` the normal vector of the chart is the first coordinate
direction. -/
theorem chartNormal_foot {q : ℝ × ℝ} (hq : q.2 < T.margin - T.depth) :
    chartNormal T.chart q = (1, 0, 0) := by
  have hopen : IsOpen {q : ℝ × ℝ | q.2 < T.margin - T.depth} :=
    isOpen_lt continuous_snd continuous_const
  have hev : T.chart =ᶠ[nhds q] fun q : ℝ × ℝ => ((1 / 2 : ℝ), T.shift + q.1, q.2 + T.depth) := by
    filter_upwards [hopen.mem_nhds hq] with q' hq'
    exact T.chart_foot q' hq'
  have hd : HasFDerivAt (fun q : ℝ × ℝ => ((1 / 2 : ℝ), T.shift + q.1, q.2 + T.depth))
      ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (((ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ))) q := by
    refine (hasFDerivAt_const _ _).prodMk (HasFDerivAt.prodMk ?_ ?_)
    · simpa using (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).const_add T.shift
    · simpa using (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).add_const T.depth
  rw [chartNormal, hev.fderiv_eq, hd.fderiv]
  simp [cross3]

/-- The columns of the continuations lie strictly inside the band. -/
theorem cableColumn_mem {k : ℕ} (hk : k < T.numLegs) :
    T.column - T.halfWidth < T.cableColumn k ∧ T.cableColumn k < T.column + T.halfWidth := by
  have hN : (0 : ℝ) < T.numLegs := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hk
  have hk' : (k : ℝ) + 1 ≤ T.numLegs := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : -1 < (2 * (k : ℝ) + 1 - T.numLegs) / T.numLegs := by
    rw [lt_div_iff₀ hN]; linarith
  have h2 : (2 * (k : ℝ) + 1 - T.numLegs) / T.numLegs < 1 := by
    rw [div_lt_iff₀ hN]; linarith
  have hw := T.halfWidth_pos
  simp only [cableColumn]
  constructor <;> nlinarith

/-- The columns of the continuations are numbered from left to right. -/
theorem cableColumn_lt {k k' : ℕ} (h : k < k') (hk' : k' < T.numLegs) :
    T.cableColumn k < T.cableColumn k' := by
  have hN : (0 : ℝ) < T.numLegs := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hk'
  have hkk : (k : ℝ) < k' := by exact_mod_cast h
  have hw := T.halfWidth_pos
  simp only [cableColumn]
  have : (2 * (k : ℝ) + 1 - T.numLegs) / T.numLegs < (2 * (k' : ℝ) + 1 - T.numLegs) / T.numLegs :=
    div_lt_div_of_pos_right (by linarith) hN
  nlinarith

theorem turnSize_pos : 0 < T.turnSize := by
  unfold turnSize
  positivity

theorem turnSize_le : T.turnSize ≤ 1 / 6 := by
  unfold turnSize
  have h : (0 : ℝ) ≤ T.numBottom := Nat.cast_nonneg _
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

end Tail

namespace TailSystem

variable (τ : D.TailSystem)

theorem legIndex_lt (ℓ : D.graph.Leg) : τ.legIndex ℓ < (τ ℓ.coupon).numLegs := by
  obtain ⟨c, top, i⟩ := ℓ
  have hi := i.2
  cases top
  · simp only [legIndex, Tail.numLegs, Bool.false_eq_true, if_false]
    omega
  · simp only [legIndex, Tail.numLegs, if_true]
    omega

/-- The column of a leg lies strictly inside the band. -/
theorem legColumn_mem (ℓ : D.graph.Leg) :
    (τ ℓ.coupon).column - (τ ℓ.coupon).halfWidth < τ.legColumn ℓ ∧
      τ.legColumn ℓ < (τ ℓ.coupon).column + (τ ℓ.coupon).halfWidth :=
  (τ ℓ.coupon).cableColumn_mem (τ.legIndex_lt ℓ)

theorem legColumn_mem_Ioo (ℓ : D.graph.Leg) : τ.legColumn ℓ ∈ Ioo (0 : ℝ) 1 :=
  ⟨(τ ℓ.coupon).column_pos.trans (τ.legColumn_mem ℓ).1,
    (τ.legColumn_mem ℓ).2.trans (τ ℓ.coupon).column_lt⟩

/-- The legs of the bottom base sit on the left of all columns of the band. -/
theorem legX_lt_legColumn {c : Fin D.graph.coupons} (i : Fin (D.graph.legs c false).length)
    {ℓ : D.graph.Leg} (hℓ : ℓ.coupon = c) : D.legX ⟨c, false, i⟩ < τ.legColumn ℓ := by
  subst hℓ
  exact ((τ ℓ.coupon).lt_column _ (D.legX_mem_legPos ⟨ℓ.coupon, false, i⟩)).trans
    (τ.legColumn_mem ℓ).1

/-- The turn of a leg of the bottom base is at least twice the turn size above the base. -/
theorem le_turnHeight {c : Fin D.graph.coupons} (i : Fin (D.graph.legs c false).length) :
    2 * (τ c).turnSize ≤ τ.turnHeight ⟨c, false, i⟩ := by
  have hd := (τ c).turnSize_pos
  have hi : (i : ℝ) + 1 ≤ (D.graph.legs c false).length := by exact_mod_cast i.2
  simp only [turnHeight]
  nlinarith

/-- The turns stay below the height `1 / 3`. -/
theorem turnHeight_lt {c : Fin D.graph.coupons} (i : Fin (D.graph.legs c false).length) :
    τ.turnHeight ⟨c, false, i⟩ < 1 / 3 := by
  have hn : (0 : ℝ) ≤ (D.graph.legs c false).length := Nat.cast_nonneg _
  have hi : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have e : (τ c).turnSize * (6 * ((D.graph.legs c false).length + 1)) = 1 := by
    simp only [Tail.turnSize, Tail.numBottom]
    field_simp
  have hd := (τ c).turnSize_pos
  simp only [turnHeight]
  nlinarith

/-- The turn of a leg of the bottom base further to the right is lower by the turn size at
least. -/
theorem turnHeight_add_le {c : Fin D.graph.coupons} {i j : Fin (D.graph.legs c false).length}
    (h : i < j) :
    τ.turnHeight ⟨c, false, j⟩ + (τ c).turnSize ≤ τ.turnHeight ⟨c, false, i⟩ := by
  have hd := (τ c).turnSize_pos
  have hij : (i : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
  simp only [turnHeight]
  nlinarith

theorem legCurve_bottom {c : Fin D.graph.coupons} (i : Fin (D.graph.legs c false).length) :
    τ.legCurve ⟨c, false, i⟩ = turnCurve (τ c).turnSize (D.legX ⟨c, false, i⟩)
      (τ.legColumn ⟨c, false, i⟩) (τ.turnHeight ⟨c, false, i⟩) := by
  funext s
  simp [legCurve]

theorem legCurve_top {c : Fin D.graph.coupons} (j : Fin (D.graph.legs c true).length) :
    τ.legCurve ⟨c, true, j⟩ = shiftCurve (D.legX ⟨c, true, j⟩) (τ.legColumn ⟨c, true, j⟩) := by
  funext s
  simp [legCurve]

/-- The columns of the legs of the bottom base are in the reversed order. -/
theorem legColumn_bottom_lt {c : Fin D.graph.coupons} {i j : Fin (D.graph.legs c false).length}
    (h : i < j) : τ.legColumn ⟨c, false, j⟩ < τ.legColumn ⟨c, false, i⟩ := by
  refine (τ c).cableColumn_lt ?_ (τ.legIndex_lt ⟨c, false, i⟩)
  have hj := j.2
  have hij : (i : ℕ) < j := h
  simp only [legIndex, Bool.false_eq_true, if_false]
  omega

/-- The columns of the legs of the bottom base are on the left of those of the top base. -/
theorem legColumn_bottom_lt_top {c : Fin D.graph.coupons}
    (i : Fin (D.graph.legs c false).length) (j : Fin (D.graph.legs c true).length) :
    τ.legColumn ⟨c, false, i⟩ < τ.legColumn ⟨c, true, j⟩ := by
  refine (τ c).cableColumn_lt ?_ (τ.legIndex_lt ⟨c, true, j⟩)
  have hi := i.2
  simp only [legIndex, Bool.false_eq_true, if_false, if_true]
  omega

/-- The columns of the legs of the top base are in their order. -/
theorem legColumn_top_lt {c : Fin D.graph.coupons} {i j : Fin (D.graph.legs c true).length}
    (h : i < j) : τ.legColumn ⟨c, true, i⟩ < τ.legColumn ⟨c, true, j⟩ := by
  refine (τ c).cableColumn_lt ?_ (τ.legIndex_lt ⟨c, true, j⟩)
  have hij : (i : ℕ) < j := h
  simp only [legIndex, if_true]
  omega

/-! ### The plane curves of the legs -/

theorem contDiff_legCurve (ℓ : D.graph.Leg) : ContDiff ℝ ∞ (τ.legCurve ℓ) := by
  obtain ⟨c, top, i⟩ := ℓ
  cases top
  · rw [legCurve_bottom]
    exact contDiff_turnCurve _ _ contDiff_const contDiff_const contDiff_id
  · rw [legCurve_top]
    exact contDiff_shiftCurve contDiff_const contDiff_const contDiff_id

/-- The continuation of a leg starts at the point where the leg is attached. -/
theorem legCurve_zero (ℓ : D.graph.Leg) : τ.legCurve ℓ 0 = D.legBase ℓ := by
  obtain ⟨c, top, i⟩ := ℓ
  cases top
  · rw [legCurve_bottom, turnCurve_of_le (τ c).turnSize_pos
      (by linarith [τ.le_turnHeight i, (τ c).turnSize_pos])]
    rfl
  · rw [legCurve_top, shiftCurve_of_le (by norm_num)]
    simp [legBase, level]

/-- Near its start the continuation of a leg runs straight across the base. -/
theorem legCurve_eventuallyEq (ℓ : D.graph.Leg) :
    τ.legCurve ℓ =ᶠ[nhds 0] fun s => (D.legX ℓ, level ℓ.top - outward ℓ.top * s) := by
  obtain ⟨c, top, i⟩ := ℓ
  cases top
  · have hd := (τ c).turnSize_pos
    have hh := τ.le_turnHeight i
    filter_upwards [Iio_mem_nhds (show (0 : ℝ) < (τ c).turnSize from hd)] with s hs
    rw [legCurve_bottom, turnCurve_of_le hd (by linarith [mem_Iio.1 hs])]
    simp [level, outward]
  · filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 / 3 by norm_num)] with s hs
    rw [legCurve_top, shiftCurve_of_le (mem_Iio.1 hs).le]
    simp [level, outward]

/-- The velocity of the continuation of a leg at its start. -/
theorem hasDerivAt_legCurve_zero (ℓ : D.graph.Leg) :
    HasDerivAt (τ.legCurve ℓ) (0, -outward ℓ.top) 0 := by
  have h : HasDerivAt (fun s : ℝ => (D.legX ℓ, level ℓ.top - outward ℓ.top * s))
      (0, -outward ℓ.top) 0 := by
    have h2 : HasDerivAt (fun s : ℝ => level ℓ.top - outward ℓ.top * s) (-outward ℓ.top) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (outward ℓ.top)).const_sub (level ℓ.top)
    exact (hasDerivAt_const _ _).prodMk h2
  exact h.congr_of_eventuallyEq (τ.legCurve_eventuallyEq ℓ)

/-- The velocity of the continuation of a leg does not vanish. -/
theorem deriv_legCurve_ne_zero (ℓ : D.graph.Leg) (s : ℝ) : deriv (τ.legCurve ℓ) s ≠ 0 := by
  obtain ⟨c, top, i⟩ := ℓ
  cases top
  · rw [legCurve_bottom]
    exact deriv_turnCurve_ne_zero (τ c).turnSize_pos (τ.legX_lt_legColumn i rfl) _ _
  · rw [legCurve_top]
    exact deriv_shiftCurve_ne_zero _ _ _

/-- The continuations of the legs of one coupon are injective and pairwise disjoint. -/
theorem legCurve_inj {ℓ ℓ' : D.graph.Leg} (hc : ℓ.coupon = ℓ'.coupon) {s s' : ℝ}
    (h : τ.legCurve ℓ s = τ.legCurve ℓ' s') : ℓ = ℓ' ∧ s = s' := by
  obtain ⟨c, top, i⟩ := ℓ
  obtain ⟨c', top', i'⟩ := ℓ'
  obtain rfl : c = c' := hc
  have hd := (τ c).turnSize_pos
  cases top <;> cases top'
  · rw [legCurve_bottom, legCurve_bottom] at h
    rcases lt_trichotomy i i' with hlt | rfl | hlt
    · exact absurd h (turnCurve_ne_turnCurve hd (D.legX_lt_legX hlt)
        (τ.legX_lt_legColumn i' rfl).le (τ.legColumn_bottom_lt hlt) (τ.turnHeight_add_le hlt))
    · exact ⟨rfl, turnCurve_injective hd (τ.legX_lt_legColumn i rfl) _ h⟩
    · exact absurd h.symm (turnCurve_ne_turnCurve hd (D.legX_lt_legX hlt)
        (τ.legX_lt_legColumn i rfl).le (τ.legColumn_bottom_lt hlt) (τ.turnHeight_add_le hlt))
  · rw [legCurve_bottom, legCurve_top] at h
    exact absurd h (turnCurve_ne_shiftCurve hd (τ.legX_lt_legColumn i rfl).le
      (τ.legColumn_bottom_lt_top i i') (τ.turnHeight_lt i))
  · rw [legCurve_bottom, legCurve_top] at h
    exact absurd h.symm (turnCurve_ne_shiftCurve hd (τ.legX_lt_legColumn i' rfl).le
      (τ.legColumn_bottom_lt_top i' i) (τ.turnHeight_lt i'))
  · rw [legCurve_top, legCurve_top] at h
    rcases lt_trichotomy i i' with hlt | rfl | hlt
    · exact absurd h (shiftCurve_ne_shiftCurve (D.legX_lt_legX hlt) (τ.legColumn_top_lt hlt))
    · exact ⟨rfl, shiftCurve_injective _ _ h⟩
    · exact absurd h.symm (shiftCurve_ne_shiftCurve (D.legX_lt_legX hlt)
        (τ.legColumn_top_lt hlt))

theorem legTime_pos (ℓ : D.graph.Leg) : 0 < τ.legTime ℓ := by
  obtain ⟨c, top, i⟩ := ℓ
  have hL := (τ c).depth_pos
  cases top
  · have := τ.le_turnHeight i
    have hd := (τ c).turnSize_pos
    simp only [legTime, Bool.false_eq_true, if_false]
    linarith
  · simp only [legTime, if_true]
    linarith

/-- From the time at which it crosses the bottom base, the continuation of a leg runs straight
down its column. -/
theorem legCurve_of_ge (ℓ : D.graph.Leg) {s : ℝ}
    (hs : τ.legTime ℓ - (τ ℓ.coupon).depth ≤ s) :
    τ.legCurve ℓ s = (τ.legColumn ℓ, τ.legTime ℓ - (τ ℓ.coupon).depth - s) := by
  obtain ⟨c, top, i⟩ := ℓ
  cases top
  · have hd := (τ c).turnSize_pos
    have hh := τ.le_turnHeight i
    simp only [legTime, Bool.false_eq_true, if_false] at hs ⊢
    rw [legCurve_bottom, turnCurve_of_ge hd (by linarith)]
    ext
    · rfl
    · simp only
      ring
  · simp only [legTime, if_true] at hs ⊢
    rw [legCurve_top, shiftCurve_of_ge (by linarith)]
    ext
    · rfl
    · simp only
      ring

/-- Until it crosses the bottom base, the continuation of a leg stays in the unit square. -/
theorem legCurve_mem_unitSquare (ℓ : D.graph.Leg) {s : ℝ} (h0 : 0 ≤ s)
    (hs : s ≤ τ.legTime ℓ - (τ ℓ.coupon).depth) : τ.legCurve ℓ s ∈ unitSquare := by
  obtain ⟨c, top, i⟩ := ℓ
  cases top
  · have hd := (τ c).turnSize_pos
    have hh := τ.le_turnHeight i
    have hh' := τ.turnHeight_lt i
    have hx := D.legX_mem_Ioo ⟨c, false, i⟩
    have hp := τ.legColumn_mem_Ioo ⟨c, false, i⟩
    simp only [legTime, Bool.false_eq_true, if_false] at hs
    rw [legCurve_bottom]
    have h1 := turnCurve_fst_mem (d := (τ c).turnSize) (h := τ.turnHeight ⟨c, false, i⟩) (τ := s)
      (τ.legX_lt_legColumn i (ℓ := ⟨c, false, i⟩) rfl).le
    have h2 := turnCurve_snd_le (x := D.legX ⟨c, false, i⟩) (p := τ.legColumn ⟨c, false, i⟩)
      (h := τ.turnHeight ⟨c, false, i⟩) (τ := s) hd
    have h3 := le_turnCurve_snd (x := D.legX ⟨c, false, i⟩) (p := τ.legColumn ⟨c, false, i⟩)
      (h := τ.turnHeight ⟨c, false, i⟩) (τ := s) hd
    have h4 : |s - τ.turnHeight ⟨c, false, i⟩| ≤ τ.turnHeight ⟨c, false, i⟩ :=
      abs_le.2 ⟨by linarith, by linarith⟩
    exact ⟨⟨by linarith [h1.1, hx.1], by linarith [h1.2, hp.2]⟩, ⟨by linarith, by linarith⟩⟩
  · simp only [legTime, if_true] at hs
    rw [legCurve_top]
    have h1 := shiftCurve_fst_mem_Ioo (τ := s) (D.legX_mem_Ioo ⟨c, true, i⟩)
      (τ.legColumn_mem_Ioo ⟨c, true, i⟩)
    refine ⟨⟨h1.1.le, h1.2.le⟩, ?_⟩
    rw [shiftCurve_snd]
    exact ⟨by linarith, by linarith⟩

/-- The continuation of a leg stays in the unit square and the band. -/
theorem legCurve_mem_region (ℓ : D.graph.Leg) {s : ℝ} (hs : s ∈ Icc 0 (τ.legTime ℓ)) :
    τ.legCurve ℓ s ∈ (τ ℓ.coupon).region := by
  rcases le_or_gt s (τ.legTime ℓ - (τ ℓ.coupon).depth) with h | h
  · exact Or.inl (τ.legCurve_mem_unitSquare ℓ hs.1 h)
  · refine Or.inr ?_
    rw [τ.legCurve_of_ge ℓ h.le]
    have hc := τ.legColumn_mem ℓ
    exact ⟨⟨hc.1.le, hc.2.le⟩, ⟨by simp only; linarith [hs.2], by simp only; linarith⟩⟩

/-- After the time at which it crosses the bottom base, the continuation of a leg is in the
band. -/
theorem legCurve_mem_band (ℓ : D.graph.Leg) {s : ℝ}
    (h : τ.legTime ℓ - (τ ℓ.coupon).depth ≤ s) (hs : s ≤ τ.legTime ℓ) :
    τ.legCurve ℓ s ∈ (τ ℓ.coupon).band := by
  rw [τ.legCurve_of_ge ℓ h]
  have hc := τ.legColumn_mem ℓ
  exact ⟨⟨hc.1.le, hc.2.le⟩, ⟨by simp only; linarith, by simp only; linarith⟩⟩

/-- The continuation of a leg passes through the point where a leg of the same coupon is
attached only at its own start. -/
theorem legCurve_eq_legBase {ℓ ℓ' : D.graph.Leg} (hc : ℓ.coupon = ℓ'.coupon) {s : ℝ}
    (hs : s ∈ Icc 0 (τ.legTime ℓ)) (h : τ.legCurve ℓ s = D.legBase ℓ') : ℓ = ℓ' ∧ s = 0 := by
  rw [← τ.legCurve_zero ℓ'] at h
  obtain ⟨rfl, rfl⟩ := τ.legCurve_inj hc h
  exact ⟨rfl, rfl⟩

end TailSystem

end Diagram

end RibbonGraphB

end
