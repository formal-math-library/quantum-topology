/-
The times at which a picture in the order of a walk passes the crossings.
-/
import Canon.Lemmas.LowDimensionalTopology.Drawing.WalkCorners
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Basic

/-!
# Passages

Let corner data stand in the order of the corner coordinates of a walk.  A point of the walk that
is no corner is passed by the picture at a time; times grow along the walk, and the velocity there
points in the direction of the walk.

## Main definitions and results

* `LowDimensionalTopology.InOrder`: data in the order of the coordinates of a walk.
* `LowDimensionalTopology.IsPassage`: the time of a passage.
* `LowDimensionalTopology.exists_isPassage`, `LowDimensionalTopology.IsPassage.lt`: existence and order.
* `LowDimensionalTopology.IsPassage.velocity`: the direction.
-/

open Real Set Grid.RoundStair

open scoped Real

noncomputable section

namespace LowDimensionalTopology

open GridPicture

variable {N n : ℕ} {Z : ℤ → ℝ × ℝ} {C : ℤ → Prop} {j : ℤ → ℤ} {K c τ σ : ℝ} {A B : ℤ → ℝ}
  {k k' : ℤ}

/-- The data `A`, `B` stand in the order of the coordinates of the corners of the walk. -/
structure InOrder (Z : ℤ → ℝ × ℝ) (j : ℤ → ℤ) (A B : ℤ → ℝ) : Prop where
  /-- The order of the columns. -/
  fst : ∀ q q', A q < A q' ↔ turnX Z j q < turnX Z j q'
  /-- The order of the rows. -/
  snd : ∀ q q', B q < B q' ↔ turnY Z j q < turnY Z j q'

namespace InOrder

/-- Equal columns. -/
theorem fst_eq (h : InOrder Z j A B) (q q' : ℤ) : A q = A q' ↔ turnX Z j q = turnX Z j q' := by
  simp only [le_antisymm_iff, ← not_lt, h.fst]

/-- Equal rows. -/
theorem snd_eq (h : InOrder Z j A B) (q q' : ℤ) : B q = B q' ↔ turnY Z j q = turnY Z j q' := by
  simp only [le_antisymm_iff, ← not_lt, h.snd]

/-- The same segments cross. -/
theorem crosses_iff (h : InOrder Z j A B) (q p : ℤ) :
    Crosses A B q p ↔ Crosses (turnX Z j) (turnY Z j) q p := by
  simp only [Crosses, Strictly, h.fst, h.snd]

/-- The products of differences keep their sign. -/
theorem mul_pos_iff' {f g : ℤ → ℝ} (hfg : ∀ q q', f q < f q' ↔ g q < g q') (u v w x : ℤ) :
    0 < (f u - f v) * (f w - f x) ↔ 0 < (g u - g v) * (g w - g x) := by
  simp only [mul_pos_iff, sub_pos, sub_neg, hfg]

end InOrder

/-- Crossing times may be shifted by periods. -/
theorem isCrossingAt_shift (h : IsLoose n K A B) {q p : ℤ} (hx : IsCrossingAt c A B q p τ σ)
    (l l' : ℤ) : IsCrossingAt c A B (q + n * l) (p + n * l') (τ + 2 * ((n * l : ℤ) : ℝ))
      (σ + 2 * ((n * l' : ℤ) : ℝ)) := by
  have ha := fun q l => add_mul_eq h.periodic_fst q l
  have hb := fun q l => add_mul_eq h.periodic_snd q l
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Crosses, add_right_comm _ ((n : ℤ) * _) 1, ha, hb] using h1
  · exact ⟨by push_cast; linarith [h2.1], by push_cast; linarith [h2.2]⟩
  · exact ⟨by push_cast; linarith [h3.1], by push_cast; linarith [h3.2]⟩
  · rw [(h.stair_shift_eq c τ l).1, ha, h4]
  · rw [(h.stair_shift_eq c σ l').1, ha, h5]
  · rw [(h.stair_shift_eq c τ l).2, add_right_comm, hb, h6]
  · rw [(h.stair_shift_eq c σ l').2, add_right_comm, hb, h7]

/-- The times of a crossing are unique. -/
theorem isCrossingAt_unique (h : IsLoose n K A B) (hc : IsSmall K c) {q p : ℤ} {τ' σ' : ℝ}
    (hx : IsCrossingAt c A B q p τ σ) (hx' : IsCrossingAt c A B q p τ' σ') :
    τ = τ' ∧ σ = σ' := by
  constructor
  · have := injOn_moving hc (a := B) (q := q)
      (sub_ne_zero.1 (abs_pos.1 (one_pos.trans_le (h.step_snd q).1)))
      (x₁ := τ + 1) ⟨by linarith [hx.mem_vertical.1, hc.1], by linarith [hx.mem_vertical.2, hc.1]⟩
      (x₂ := τ' + 1) ⟨by linarith [hx'.mem_vertical.1, hc.1],
        by linarith [hx'.mem_vertical.2, hc.1]⟩ (hx.snd_vertical.trans hx'.snd_vertical.symm)
    linarith
  · exact injOn_moving hc (a := A) (q := p)
      (sub_ne_zero.1 (abs_pos.1 (one_pos.trans_le (h.step_fst p).1)))
      ⟨by linarith [hx.mem_horizontal.1, hc.1], by linarith [hx.mem_horizontal.2, hc.1]⟩
      ⟨by linarith [hx'.mem_horizontal.1, hc.1], by linarith [hx'.mem_horizontal.2, hc.1]⟩
      (hx.fst_horizontal.trans hx'.fst_horizontal.symm)

/-- The picture passes the point `k` of the walk, no corner, at the time `τ`. -/
def IsPassage (Z : ℤ → ℝ × ℝ) (j : ℤ → ℤ) (A B : ℤ → ℝ) (c : ℝ) (k : ℤ) (τ : ℝ) : Prop :=
  ∃ q p σ, Z k = (turnX Z j q, turnY Z j (p + 1)) ∧
    (j (2 * q) < k ∧ k < j (2 * q + 1) ∧ IsCrossingAt c A B q p τ σ ∨
      j (2 * p + 1) < k ∧ k < j (2 * p + 2) ∧ IsCrossingAt c A B q p σ τ)

/-- **Passages exist** where a vertical part meets a horizontal one. -/
theorem exists_isPassage (hT : IsTurns N n Z C j) (hO : InOrder Z j A B) (h : IsLoose n K A B)
    (hc : IsSmall K c) (hc' : 0 < c) {q p : ℤ} (hk : j (2 * q) < k ∧ k < j (2 * q + 1))
    (hk' : j (2 * p + 1) < k' ∧ k' < j (2 * p + 2)) (he : Z k' = Z k) :
    ∃ τ σ, IsCrossingAt c A B q p τ σ ∧ IsPassage Z j A B c k τ ∧ IsPassage Z j A B c k' σ := by
  obtain ⟨e1, e2, -⟩ := (hT.strictly_of_part q).1 hk.1 hk.2
  obtain ⟨f1, f2, -⟩ := (hT.strictly_of_part p).2 hk'.1 hk'.2
  rw [he] at f1 f2
  rw [e1] at f2
  rw [f1] at e2
  have hpt : Z k = (turnX Z j q, turnY Z j (p + 1)) := Prod.ext e1 f1
  obtain ⟨τ, σ, hx⟩ := exists_isCrossingAt h hc hc' ((hO.crosses_iff q p).2 ⟨f2, e2⟩)
  exact ⟨τ, σ, hx, ⟨q, p, σ, hpt, Or.inl ⟨hk.1, hk.2, hx⟩⟩,
    ⟨q, p, τ, he.trans hpt, Or.inr ⟨hk'.1, hk'.2, hx⟩⟩⟩

namespace IsPassage

/-- The part of the walk and the part of the picture. -/
theorem exists_part (h : IsPassage Z j A B c k τ) :
    ∃ i : ℤ, j i < k ∧ k < j (i + 1) ∧ τ ∈ Icc ((i : ℝ) + c) (i + 1 - c) := by
  obtain ⟨q, p, σ, -, ⟨h1, h2, hx⟩ | ⟨h1, h2, hx⟩⟩ := h
  · exact ⟨2 * q, h1, h2, by push_cast; exact hx.mem_vertical⟩
  · refine ⟨2 * p + 1, h1, by rwa [add_assoc], ?_⟩
    push_cast
    exact ⟨hx.mem_horizontal.1, by linarith [hx.mem_horizontal.2]⟩

/-- One period later. -/
theorem add_period (h : IsPassage Z j A B c k τ) (hT : IsTurns N n Z C j) (hl : IsLoose n K A B) :
    IsPassage Z j A B c (k + N) (τ + 2 * n) := by
  obtain ⟨q, p, σ, hpt, hcase⟩ := h
  refine ⟨q + n, p + n, σ + 2 * n, ?_, ?_⟩
  · rw [hT.walk.periodic, add_right_comm p, (hT.turn_periodic q).1, (hT.turn_periodic _).2, hpt]
  have hj : ∀ i, j (i + 2 * n) = j i + N := hT.periodic
  rcases hcase with ⟨h1, h2, hx⟩ | ⟨h1, h2, hx⟩
  · refine Or.inl ⟨?_, ?_, by simpa using isCrossingAt_shift hl hx 1 1⟩
    · rw [mul_add, hj]; omega
    · rw [show 2 * (q + (n : ℤ)) + 1 = 2 * q + 1 + 2 * n by ring, hj]; omega
  · refine Or.inr ⟨?_, ?_, by simpa using isCrossingAt_shift hl hx 1 1⟩
    · rw [show 2 * (p + (n : ℤ)) + 1 = 2 * p + 1 + 2 * n by ring, hj]; omega
    · rw [show 2 * (p + (n : ℤ)) + 2 = 2 * p + 2 + 2 * n by ring, hj]; omega

/-- **Times grow along the walk.** -/
theorem lt {τ' : ℝ} (h : IsPassage Z j A B c k τ) (h' : IsPassage Z j A B c k' τ')
    (hT : IsTurns N n Z C j) (hO : InOrder Z j A B) (hc : IsSmall K c) (hc' : 0 < c)
    (hkk : k < k') : τ < τ' := by
  obtain ⟨i, a1, a2, a3⟩ := h.exists_part
  obtain ⟨i', b1, b2, b3⟩ := h'.exists_part
  rcases lt_trichotomy i i' with g | rfl | g
  · have : (i : ℝ) + 1 ≤ i' := by exact_mod_cast g
    linarith [a3.2, b3.1]
  · obtain ⟨q, p, σ, hpt, ⟨h1, h2, hx⟩ | ⟨h1, h2, hx⟩⟩ := h <;>
      obtain ⟨q', p', σ', hpt', ⟨g1, g2, hx'⟩ | ⟨g1, g2, hx'⟩⟩ := h'
    all_goals
      have e1 := hT.strictMono.lt_iff_lt.1 (h1.trans a2)
      have e2 := hT.strictMono.lt_iff_lt.1 (a1.trans h2)
      have e3 := hT.strictMono.lt_iff_lt.1 (g1.trans b2)
      have e4 := hT.strictMono.lt_iff_lt.1 (b1.trans g2)
    · obtain rfl : q = q' := by omega
      have hpos := ((hT.strictly_of_part q).1 h1 h2).2.2 k' hkk g2.le
      rw [hpt, hpt'] at hpos
      suffices τ + 1 < τ' + 1 by linarith
      refine lt_of_step (a := B) (q := q) hc
        ⟨by linarith [hx.mem_vertical.1], by linarith [hx.mem_vertical.2]⟩
        ⟨by linarith [hx'.mem_vertical.1], by linarith [hx'.mem_vertical.2]⟩ ?_
      rw [hx.snd_vertical, hx'.snd_vertical]
      exact (InOrder.mul_pos_iff' hO.snd _ _ _ _).2 hpos
    · omega
    · omega
    · obtain rfl : p = p' := by omega
      have hpos := ((hT.strictly_of_part p).2 h1 h2).2.2 k' hkk g2.le
      rw [hpt, hpt'] at hpos
      refine lt_of_step (a := A) (q := p) hc
        ⟨by linarith [hx.mem_horizontal.1], by linarith [hx.mem_horizontal.2]⟩
        ⟨by linarith [hx'.mem_horizontal.1], by linarith [hx'.mem_horizontal.2]⟩ ?_
      rw [hx.fst_horizontal, hx'.fst_horizontal]
      exact (InOrder.mul_pos_iff' hO.fst _ _ _ _).2 hpos
  · have e1 := hT.strictMono.monotone (show i' + 1 ≤ i from g)
    omega

/-- The time of a passage is unique. -/
theorem unique {τ' : ℝ} (h : IsPassage Z j A B c k τ) (h' : IsPassage Z j A B c k τ')
    (hT : IsTurns N n Z C j) (hO : InOrder Z j A B) (hl : IsLoose n K A B) (hc : IsSmall K c) :
    τ = τ' := by
  obtain ⟨q, p, σ, hpt, ⟨h1, h2, hx⟩ | ⟨h1, h2, hx⟩⟩ := h <;>
    obtain ⟨q', p', σ', hpt', ⟨g1, g2, hx'⟩ | ⟨g1, g2, hx'⟩⟩ := h'
  all_goals
    have e1 := hT.strictMono.lt_iff_lt.1 (h1.trans g2)
    have e2 := hT.strictMono.lt_iff_lt.1 (g1.trans h2)
    rw [hpt, Prod.mk.injEq, ← hO.fst_eq, ← hO.snd_eq] at hpt'
  · obtain rfl : q = q' := by omega
    have := injOn_moving hc (a := B) (q := q)
      (sub_ne_zero.1 (abs_pos.1 (one_pos.trans_le (hl.step_snd q).1)))
      (x₁ := τ + 1) ⟨by linarith [hx.mem_vertical.1, hc.1], by linarith [hx.mem_vertical.2, hc.1]⟩
      (x₂ := τ' + 1) ⟨by linarith [hx'.mem_vertical.1, hc.1],
        by linarith [hx'.mem_vertical.2, hc.1]⟩
      (hx.snd_vertical.trans (hpt'.2.trans hx'.snd_vertical.symm))
    linarith
  · omega
  · omega
  · obtain rfl : p = p' := by omega
    exact injOn_moving hc (a := A) (q := p)
      (sub_ne_zero.1 (abs_pos.1 (one_pos.trans_le (hl.step_fst p).1)))
      ⟨by linarith [hx.mem_horizontal.1, hc.1], by linarith [hx.mem_horizontal.2, hc.1]⟩
      ⟨by linarith [hx'.mem_horizontal.1, hc.1], by linarith [hx'.mem_horizontal.2, hc.1]⟩
      (hx.fst_horizontal.trans (hpt'.1.trans hx'.fst_horizontal.symm))

/-- The point of the picture at a passage lies over the point of the walk. -/
theorem exists_curve_eq (h : IsPassage Z j A B c k τ) (hn : 0 < n) :
    ∃ q p, Z k = (turnX Z j q, turnY Z j (p + 1)) ∧
      curve n A B c (τ * (π / n)) = !₂[A q, B (p + 1)] := by
  have hd : π / n ≠ 0 := div_ne_zero pi_pos.ne' (Nat.cast_ne_zero.2 hn.ne')
  obtain ⟨q, p, σ, hpt, ⟨-, -, hx⟩ | ⟨-, -, hx⟩⟩ := h <;> refine ⟨q, p, hpt, ?_⟩ <;>
    rw [curve, mul_div_cancel_right₀ _ hd]
  · rw [hx.fst_vertical, hx.snd_vertical]
  · rw [hx.fst_horizontal, hx.snd_horizontal]

/-- Passages of one point of the walk are passages over one point of the picture. -/
theorem curve_eq {τ' : ℝ} (h : IsPassage Z j A B c k τ) (h' : IsPassage Z j A B c k' τ')
    (hn : 0 < n) (hO : InOrder Z j A B) (he : Z k = Z k') :
    curve n A B c (τ * (π / n)) = curve n A B c (τ' * (π / n)) := by
  obtain ⟨q, p, e1, e2⟩ := h.exists_curve_eq hn
  obtain ⟨q', p', f1, f2⟩ := h'.exists_curve_eq hn
  rw [e1, f1, Prod.mk.injEq, ← hO.fst_eq, ← hO.snd_eq] at he
  rw [e2, f2, he.1, he.2]

/-- **The velocity at a passage** points in the direction of the walk. -/
theorem velocity (h : IsPassage Z j A B c k τ) (hT : IsTurns N n Z C j) (hO : InOrder Z j A B)
    (hl : IsLoose n K A B) (hn : 0 < n) (hc : IsSmall K c) (hc' : 0 < c) {r : ZMod 4}
    (hr : Towards r (Z k) (Z (k + 1))) :
    ∃ μ : ℝ, 0 < μ ∧ deriv (curve n A B c) (τ * (π / n)) = μ • !₂[(dirVec r).1, (dirVec r).2] := by
  have hd : π / n ≠ 0 := div_ne_zero pi_pos.ne' (Nat.cast_ne_zero.2 hn.ne')
  have hdp : (0 : ℝ) < (π / n)⁻¹ := inv_pos.2 (div_pos pi_pos (Nat.cast_pos.2 hn))
  rw [towards_iff] at hr
  obtain ⟨q, p, σ, -, ⟨h1, h2, hx⟩ | ⟨h1, h2, hx⟩⟩ := h <;>
    obtain ⟨dX, dY, ⟨D1, hD1, hD1'⟩, D2, hD2, hD2'⟩ := hx.exists_hasDerivAt hl hc hc'
  · rw [← mul_div_cancel_right₀ τ hd] at dX hD1
    rw [(hasDerivAt_curve dX hD1).deriv, zero_mul]
    obtain ⟨e, -, g⟩ := (hT.strictly_of_part q).1 h1 h2
    have g := g (k + 1) (by omega) (by omega)
    have hs : 0 < D1 * ((Z (k + 1)).2 - (Z k).2) := by
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos g with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
        rcases pos_and_pos_or_neg_and_neg_of_mul_pos hD1' with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
        simp only [sub_pos, sub_neg] at a1 b1 <;>
        first
          | exact mul_pos b2 a2
          | exact mul_pos_of_neg_of_neg b2 a2
          | exact absurd a1 (not_lt.2 (((hO.snd _ _).1 b1).le))
    rcases hr with ⟨rfl, a1, a2⟩ | ⟨rfl, a1, a2⟩ | ⟨rfl, a1, a2⟩ | ⟨rfl, a1, a2⟩
    · exact ⟨D1 * (π / n)⁻¹, mul_pos (pos_of_mul_pos_left hs (by linarith)) hdp,
        by simp [dirVec, PiLp.ext_iff, Fin.forall_fin_two]⟩
    · simp [a1] at hs
    · refine ⟨-D1 * (π / n)⁻¹, mul_pos ?_ hdp, by
        simp +decide [dirVec, PiLp.ext_iff, Fin.forall_fin_two]⟩
      nlinarith
    · simp [a1] at hs
  · rw [← mul_div_cancel_right₀ τ hd] at dY hD2
    rw [(hasDerivAt_curve hD2 dY).deriv, zero_mul]
    obtain ⟨e, -, g⟩ := (hT.strictly_of_part p).2 h1 h2
    have g := g (k + 1) (by omega) (by omega)
    have hs : 0 < D2 * ((Z (k + 1)).1 - (Z k).1) := by
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos g with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
        rcases pos_and_pos_or_neg_and_neg_of_mul_pos hD2' with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
        simp only [sub_pos, sub_neg] at a1 b1 <;>
        first
          | exact mul_pos b2 a2
          | exact mul_pos_of_neg_of_neg b2 a2
          | exact absurd a1 (not_lt.2 (((hO.fst _ _).1 b1).le))
    rcases hr with ⟨rfl, a1, a2⟩ | ⟨rfl, a1, a2⟩ | ⟨rfl, a1, a2⟩ | ⟨rfl, a1, a2⟩
    · simp [a1] at hs
    · refine ⟨-D2 * (π / n)⁻¹, mul_pos ?_ hdp, by
        simp +decide [dirVec, PiLp.ext_iff, Fin.forall_fin_two]⟩
      nlinarith
    · simp [a1] at hs
    · exact ⟨D2 * (π / n)⁻¹, mul_pos (pos_of_mul_pos_left hs (by linarith)) hdp,
        by simp +decide [dirVec, PiLp.ext_iff, Fin.forall_fin_two]⟩

end IsPassage

end LowDimensionalTopology
