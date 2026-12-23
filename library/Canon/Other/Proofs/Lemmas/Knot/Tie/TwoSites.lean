import Canon.Other.Proofs.Lemmas.Knot.Tie.Chart
import Canon.Other.Proofs.Lemmas.Knot.Tie.LongKnotOf

/-!
# Tying at two sites

Long knots tied into small charts at two different parameters of a knot do not see each other, so
they may be tied in either order. With commutativity this is the associativity of the connected
sum.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function

namespace Canon.Tie

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The offsets of a parameter from `0` and from `1/2` are together at least one half. -/
lemma half_le_abs_offset_add (t : ℝ) :
    1 / 2 ≤ |Knot.offset (1 / 2) t| + |Knot.offset 0 t| := by
  set k := round (t - 1 / 2)
  set l := round (t - 0)
  have hd : (1 / 2 : ℝ) ≤ |((l : ℝ) - k) - 1 / 2| := by
    rcases le_or_gt (l - k) 0 with hc | hc
    · have : (l : ℝ) - k ≤ 0 := by exact_mod_cast hc
      rw [abs_of_nonpos (by linarith)]; linarith
    · have : (1 : ℝ) ≤ (l : ℝ) - k := by exact_mod_cast hc
      rw [abs_of_nonneg (by linarith)]; linarith
  refine hd.trans ?_
  rw [show ((l : ℝ) - k) - 1 / 2 = Knot.offset (1 / 2) t + -Knot.offset 0 t by
    simp only [Knot.offset, k, l]; ring]
  exact (abs_add_le _ _).trans_eq (by rw [abs_neg])

/-- A chart keeps being clear after tying in a chart of separate image at a separate window. -/
lemma IsClear.of_tie {K M : Knot} {χ χ' : AmbientIsotopy} {t t' W W' R r : ℝ} {ℓ : ℝ → E}
    (hc' : IsClear K χ' t' W') (hℓ : IsLongKnot R ℓ) (hr : 0 < r) (hrW : r * R < W)
    (hM : M.curve = tieFun K χ t W r ℓ)
    (hwin : ∀ u, |Knot.offset t' u| ≤ W' → W ≤ |Knot.offset t u|)
    (himg : ∀ x y, ‖x‖ ≤ W → ‖y‖ ≤ W' → χ.toFun 1 x ≠ χ'.toFun 1 y) : IsClear M χ' t' W' where
  pos := hc'.pos
  le_half := hc'.le_half
  eq_curve s hs := by
    have ho : |Knot.offset t' (t' + s)| ≤ W' := by
      rcases eq_or_lt_of_le (hs.trans hc'.le_half) with e | e
      · exact (Knot.abs_offset_le _ _).trans (e ▸ hs)
      · rw [Knot.offset_eq 0 (by simpa using e)]
        simpa using hs
    rw [hM, tieFun, Knot.replaceFun, if_neg (hwin _ ho).not_gt]
    exact hc'.eq_curve s hs
  eq_offset y u hy he := by
    rw [hM, tieFun, Knot.replaceFun] at he
    split_ifs at he with h
    · exact absurd he (himg _ _ (hℓ.norm_smul_lt hr hrW h).le hy)
    · exact hc'.eq_offset y u hy he

/-- Long knots of two knots may be tied into a third in either order. -/
theorem exists_isTieSum_right_comm (K K₂ K₃ : Knot) :
    ∃ M₂ M₃ N N', IsTieSum K K₂ M₂ ∧ IsTieSum K K₃ M₃ ∧ IsTieSum M₂ K₃ N ∧ IsTieSum M₃ K₂ N' ∧
      N.type = N'.type := by
  obtain ⟨χ₂, W₂, hc₂⟩ := exists_chart K₂ 0
  obtain ⟨χ₃, W₃, hc₃⟩ := exists_chart K₃ 0
  obtain ⟨R₂, hℓ₂⟩ := exists_isLongKnot_longFun hc₂ isTurn_turn
  obtain ⟨R₃, hℓ₃⟩ := exists_isLongKnot_longFun hc₃ isTurn_turn
  obtain ⟨χ, W, hc⟩ := exists_chart K 0
  obtain ⟨χ', W', hc'⟩ := exists_chart K (1 / 2)
  have hne : χ.toFun 1 0 ≠ χ'.toFun 1 0 := fun e => by
    have h0 := hc.eq_curve 0 (by simp [hc.pos.le])
    have h1 := hc'.eq_curve 0 (by simp [hc'.pos.le])
    simp only [axis_zero, add_zero] at h0 h1
    have := K.coe_eq_of_curve_eq (h0.symm.trans (e.trans h1))
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ)) (x := (1 : ℝ) / 2)).1
      (by rw [← this]; simp)
    simp only [zsmul_eq_mul, mul_one] at hn
    have a : (0 : ℝ) < n := by linarith
    have b : (n : ℝ) < 1 := by linarith
    have a' : (0 : ℤ) < n := by exact_mod_cast a
    have b' : n < 1 := by exact_mod_cast b
    omega
  set ε := dist (χ.toFun 1 0) (χ'.toFun 1 0) / 2
  have hε : 0 < ε := half_pos (dist_pos.2 hne)
  obtain ⟨d, hd, hdb⟩ := Metric.continuous_iff.1 (χ.smooth_at 1).continuous 0 ε hε
  obtain ⟨d', hd', hdb'⟩ := Metric.continuous_iff.1 (χ'.smooth_at 1).continuous 0 ε hε
  set a := min (min W (d / 2)) (1 / 4)
  set a' := min (min W' (d' / 2)) (1 / 4)
  have ha : 0 < a := lt_min (lt_min hc.pos (half_pos hd)) (by norm_num)
  have ha' : 0 < a' := lt_min (lt_min hc'.pos (half_pos hd')) (by norm_num)
  have hca := hc.mono ha ((min_le_left _ _).trans (min_le_left _ _))
  have hca' := hc'.mono ha' ((min_le_left _ _).trans (min_le_left _ _))
  have himg : ∀ x y, ‖x‖ ≤ a → ‖y‖ ≤ a' → χ.toFun 1 x ≠ χ'.toFun 1 y := fun x y hx hy e => by
    have h1 : dist (χ.toFun 1 x) (χ.toFun 1 0) < ε := hdb x <| by
      rw [dist_zero_right]
      linarith [(min_le_left (min W (d / 2)) (1 / 4)).trans (min_le_right W (d / 2))]
    have h2 : dist (χ'.toFun 1 y) (χ'.toFun 1 0) < ε := hdb' y <| by
      rw [dist_zero_right]
      linarith [(min_le_left (min W' (d' / 2)) (1 / 4)).trans (min_le_right W' (d' / 2))]
    rw [e] at h1
    have := dist_triangle_left (χ.toFun 1 0) (χ'.toFun 1 0) (χ'.toFun 1 y)
    simp only [ε] at h1 h2
    linarith
  have hwin : ∀ u, |Knot.offset (1 / 2) u| ≤ a' → a ≤ |Knot.offset 0 u| := fun u hu => by
    linarith [half_le_abs_offset_add u, min_le_right (min W (d / 2)) (1 / 4 : ℝ),
      min_le_right (min W' (d' / 2)) (1 / 4 : ℝ)]
  have hwin' : ∀ u, |Knot.offset 0 u| ≤ a → a' ≤ |Knot.offset (1 / 2) u| := fun u hu => by
    linarith [half_le_abs_offset_add u, min_le_right (min W (d / 2)) (1 / 4 : ℝ),
      min_le_right (min W' (d' / 2)) (1 / 4 : ℝ)]
  set r := a / (2 * R₂)
  set r' := a' / (2 * R₃)
  have hR₂ := hℓ₂.radius_pos
  have hR₃ := hℓ₃.radius_pos
  have hr : 0 < r := div_pos ha (by linarith)
  have hr' : 0 < r' := div_pos ha' (by linarith)
  have hrW : r * R₂ < a := by
    rw [show r * R₂ = a / 2 by simp only [r]; field_simp]; linarith
  have hrW' : r' * R₃ < a' := by
    rw [show r' * R₃ = a' / 2 by simp only [r']; field_simp]; linarith
  obtain ⟨M₂, hM₂⟩ := exists_tie hca hℓ₂ hr hrW
  obtain ⟨M₃, hM₃⟩ := exists_tie hca' hℓ₃ hr' hrW'
  have hcM₂ := hca'.of_tie hℓ₂ hr hrW hM₂ hwin himg
  have hcM₃ := hca.of_tie hℓ₃ hr' hrW' hM₃ hwin' fun x y hx hy e => himg y x hy hx e.symm
  obtain ⟨N, hN⟩ := exists_tie hcM₂ hℓ₃ hr' hrW'
  obtain ⟨N', hN'⟩ := exists_tie hcM₃ hℓ₂ hr hrW
  refine ⟨M₂, M₃, N, N', ⟨χ, 0, χ₂, 0, W₂, _, _, hc₂, isTurn_turn, a, r, R₂, hca, hℓ₂, hr, hrW, hM₂⟩,
    ⟨χ', 1 / 2, χ₃, 0, W₃, _, _, hc₃, isTurn_turn, a', r', R₃, hca', hℓ₃, hr', hrW', hM₃⟩,
    ⟨χ', 1 / 2, χ₃, 0, W₃, _, _, hc₃, isTurn_turn, a', r', R₃, hcM₂, hℓ₃, hr', hrW', hN⟩,
    ⟨χ, 0, χ₂, 0, W₂, _, _, hc₂, isTurn_turn, a, r, R₂, hcM₃, hℓ₂, hr, hrW, hN'⟩,
    Knot.type_eq_of_curve_eq (funext fun u => ?_)⟩
  rw [hN, hN', tieFun, tieFun, Knot.replaceFun, Knot.replaceFun, hM₂, hM₃, tieFun, tieFun,
    Knot.replaceFun, Knot.replaceFun]
  by_cases h : |Knot.offset 0 u| < a
  · rw [if_pos h, if_pos h, if_neg (hwin' u h.le).not_gt]
  · rw [if_neg h, if_neg h]

end Canon.Tie
