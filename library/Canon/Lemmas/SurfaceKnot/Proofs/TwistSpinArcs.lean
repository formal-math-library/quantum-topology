/-
Every knot is the closure of an arc for twist spinning.
-/
import Canon.Lemmas.Braid.ShortCircuitUnknot
import Canon.Lemmas.Knot.ConnectedSumUnique
import Canon.Lemmas.Links3.Proofs.Knot.TieSum
import Canon.Lemmas.SurfaceKnot.RectangleKnot
import Canon.SurfaceKnot.TwistSpin

/-!
# Every knot has an arc for twist spinning

A long knot of any given knot is tied into the top side of a rounded rectangle, within the ball
about the middle of this side.  The rectangle is an unknot, so the result is isotopic to the given
knot, and it is an arc for twist spinning with its closing arc.

## Main result

* `SurfaceKnot.exists_twistSpinArc_isotopic`
-/

open scoped Manifold ContDiff Topology
open Real Set Filter Metric SurfaceKnot.RoundedRectangle

namespace SurfaceKnot

/-- A number that stays away from `0` and `1` stays away from all integers. -/
private theorem le_abs_sub_round {x : ℝ} (hx : x ∈ Icc (1 / 24 : ℝ) (23 / 24)) :
    1 / 24 ≤ |x - round x| := by
  rcases le_or_gt (round x) 0 with h | h
  · have : (round x : ℝ) ≤ 0 := by exact_mod_cast h
    exact le_abs.2 (.inl (by linarith [hx.1]))
  · have : (1 : ℝ) ≤ round x := by exact_mod_cast h
    exact le_abs.2 (.inr (by linarith [hx.2]))

/-- **Every knot can be twist spun.**  Every knot of `ℝ³` is isotopic to the closure of an arc that
is prepared for twist spinning. -/
theorem exists_twistSpinArc_isotopic
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ c : TwistSpinArc, c.knot.IsotopicB K := by
  set R := rectangleKnot 0 0
  have hπ := pi_pos
  have hR : R.IsotopicB Knot.unknot := R.isotopic_unknot_of_planar fun t => zero_mul _
  obtain ⟨χ, W, hc⟩ := Canon.Tie.exists_chart R.toPeriodOneKnot (1 / 4)
  obtain ⟨χ₂, W₂, hc₂⟩ := Canon.Tie.exists_chart K.toPeriodOneKnot 0
  obtain ⟨r₂, hℓ⟩ := Canon.Tie.exists_isLongKnot_longFun hc₂ Canon.Tie.isTurn_turn
  -- a small ball of the chart lies in the ball of the arc
  have h0 : χ.toFun 1 0 ∈ ball twistCentre 1 := by
    have h := hc.eq_curve 0 (by simpa using hc.pos.le)
    rw [Canon.Tie.axis_zero, add_zero, Knot.Link.toPeriodOneKnot_curve] at h
    rw [h]
    exact rectangle_mem_ball (by norm_num) 0 _ ⟨by linarith, by linarith⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    ((χ.smooth_at 1).continuous.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds h0))
  set V := min W (min δ (1 / 24))
  have hV0 : 0 < V := lt_min hc.pos (lt_min hδ (by norm_num))
  have hVδ : V ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hV24 : V ≤ 1 / 24 := (min_le_right _ _).trans (min_le_right _ _)
  replace hc := hc.mono hV0 (min_le_left _ _)
  have hr₂ := hℓ.radius_pos
  set r := V / (2 * r₂) with hr
  have hr0 : 0 < r := by positivity
  have hrV : r * r₂ < V := by
    rw [hr, show V / (2 * r₂) * r₂ = V / 2 by field_simp]
    linarith
  obtain ⟨M, hM⟩ := Canon.Tie.exists_tie hc hℓ hr0 hrV
  obtain ⟨N, rfl⟩ := Published3.Links.exists_toPeriodOneKnot_eq M
  have hN : N.IsotopicB K := by
    have h1 : Knot.IsConnectedSum R K N := Published3.Links.exists_isTieSum_iff.1
      ⟨_, ⟨χ, 1 / 4, χ₂, 0, W₂, _, _, hc₂, Canon.Tie.isTurn_turn, V, r, r₂, hc, hℓ, hr0, hrV, hM⟩,
        Canon.Link.isIsotopic_refl _⟩
    exact (Knot.isConnectedSum_unknot_left_iff.1 (h1.congr hR (.refl _) (.refl _))).symm
  have hNt (t : ℝ) : N 0 t = Canon.Tie.tieFun R.toPeriodOneKnot χ (1 / 4) V r
      (Canon.Tie.longFun K.toPeriodOneKnot χ₂ 0 Canon.Tie.turn) (t / (2 * π)) := by
    rw [← hM, Knot.Link.toPeriodOneKnot_curve, mul_div_cancel₀ _ two_pi_pos.ne']
  have hRt (t : ℝ) : R.toPeriodOneKnot.curve (t / (2 * π)) = R 0 t := by
    rw [Knot.Link.toPeriodOneKnot_curve, mul_div_cancel₀ _ two_pi_pos.ne']
  -- away from the middle of the top side the two knots agree
  have hout : ∀ t ∈ Icc (7 * π / 12) (29 * π / 12), N 0 t = R 0 t := fun t ht => by
    have h1 : V ≤ |Canon.Knot.offset (1 / 4) (t / (2 * π))| := hV24.trans <|
      le_abs_sub_round ⟨by
        rw [le_sub_iff_add_le, le_div_iff₀ two_pi_pos]
        linarith [ht.1], by
        rw [sub_le_iff_le_add, div_le_iff₀ two_pi_pos]
        linarith [ht.2]⟩
    rw [hNt, Canon.Tie.tieFun, Canon.Knot.replaceFun, if_neg h1.not_gt, hRt]
  have hout' : ∀ t ∈ Icc (-(17 * π / 12)) (5 * π / 12), N 0 t = R 0 t := fun t ht => by
    rw [← N.periodic 0 t, ← R.periodic 0 t]
    exact hout _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- in the middle the knot is in the ball
  have hin : ∀ t ∈ Ioo (π / 3) (2 * π / 3), N 0 t ∈ ball twistCentre 1 := fun t ht => by
    rw [hNt, Canon.Tie.tieFun, Canon.Knot.replaceFun]
    split_ifs with h
    · exact hball (mem_ball_zero_iff.2 ((hℓ.norm_smul_lt hr0 hrV h).trans_le hVδ))
    · rw [hRt]
      exact rectangle_mem_ball (by norm_num) 0 t ht
  have hev : ∀ e ∈ ({0, π / 3, 2 * π / 3, π} : Set ℝ), ∀ᶠ t in 𝓝 e, N 0 t = R 0 t := by
    rintro e (rfl | rfl | rfl | rfl)
    · exact mem_of_superset (Icc_mem_nhds (by linarith) (by linarith)) hout'
    · exact mem_of_superset (Icc_mem_nhds (by linarith) (by linarith)) hout'
    · exact mem_of_superset (Icc_mem_nhds (by linarith) (by linarith)) hout
    · exact mem_of_superset (Icc_mem_nhds (by linarith) (by linarith)) hout
  have hoff : ∀ t ∈ Icc 0 (2 * π) \ Ioo (π / 3) (2 * π / 3), N 0 t = R 0 t := by
    rintro t ⟨ht, hn⟩
    rcases le_or_gt t (π / 3) with h | h
    · exact hout' t ⟨by linarith [ht.1], by linarith⟩
    · exact hout t ⟨by linarith [not_lt.1 fun h' => hn ⟨h, h'⟩], by linarith [ht.2]⟩
  refine ⟨⟨N, fun t ht => ?_, fun t ht => ?_, fun e he => ?_, hin, fun t ht => ?_, fun t ht => ?_,
    ?_, ?_, fun e he => ?_⟩, hN⟩
  · by_cases h : t ∈ Ioo (π / 3) (2 * π / 3)
    · have h1 := (PiLp.norm_apply_le (N 0 t - twistCentre) 2).trans_lt
        (mem_ball_iff_norm.1 (hin t h))
      simp [twistCentre] at h1
      linarith [(abs_lt.1 h1).1]
    · rw [hoff t ⟨⟨ht.1.le, by linarith [ht.2]⟩, h⟩]
      exact rectangle_pos 0 le_rfl t ht
  · rw [hout t ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    exact rectangle_neg 0 le_rfl t ht
  · have he' := hev e (by rcases he with rfl | rfl <;> simp)
    filter_upwards [he', rectangle_vertical 0 0 e he] with t h1 h2
    rw [h1, he'.self_of_nhds, h2]
  · rw [hoff t ⟨⟨ht.1.1, by linarith [ht.1.2]⟩, ht.2⟩]
    exact rectangle_not_mem_ball 0 0 t ht
  · rw [hoff t ht]
    exact rectangle_planar 0 0 t ht
  · rw [hout' _ ⟨by linarith, by linarith⟩]
    exact rectangle_pole_neg 0 0
  · rw [hout _ ⟨by linarith, by linarith⟩]
    exact rectangle_pole_pos 0 0
  · filter_upwards [hev e (by rcases he with rfl | rfl <;> simp), rectangle_axial 0 0 e he]
      with t h1 h2
    rwa [h1]

end SurfaceKnot
