/-
The change of the almost complex structure across the surface of a guide.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidePoint

/-!
# The almost complex structure of a guide

The almost complex structure of the field of a guide changes across the surface of its curve. Up to
a bounded error the change comes from that of the field along the curve.
-/

open Complex Set

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {σ K κ ℓ w δ k d : ℝ} {ν : ℂ × ℝ → ℂ} {r : ℝ → ℝ}

/-- The change of the almost complex structure across the surface of a guide is bounded, up to the
change of the field in the neck. -/
theorem IsSqueezedStrip.exists_term_bounds (H : IsSqueezedStrip w δ k d ν r) (hσ : |σ| = 1)
    (hK : 1 ≤ K) (hκ : 0 ≤ κ) (hℓ : 0 < ℓ) :
    ∃ C μ₀, 1 ≤ C ∧ 0 < μ₀ ∧ ∀ {η μ D : ℝ} {h : ℝ → ℝ} {ξ : ℝ × ℝ → ℂ} {V : ℝ × ℂ × ℝ → ℂ × ℝ},
      IsSqueezedGuide σ K κ ℓ η k d μ D ν r h ξ V → μ ≤ μ₀ → ∀ q : ℝ × ℝ, q.2 ∈ Ioo 0 D →
      let ν' := stripTurn μ ν h
      let n := guideTurn ν' ξ q
      let u := (guideField ξ V q).2
      let v := guidePart ν' ξ V q
      let x := guideSpeed ν' ξ q
      let y := turnCoord n (fderiv ℝ ξ q (0, 1))
      let V' := fderiv ℝ V (q.1, ξ q, q.2)
      ∀ b : ℂ, (b = 1 ∨ b = I) →
        let e := turnFrame n (graphFrame u (graphShear σ u v x) b)
        ‖graphTerm σ u v x y (turnRate n (fderiv ℝ ν' (ξ q, q.2) (e, 0)))
          (turnCoord n (V' (0, e, 0)).1) (V' (0, e, 0)).2 -
            (b.im * ((V' (0, fderiv ℝ ξ q (0, 1), 1)).2 / u ^ 2) : ℝ)‖ ≤ C := by
  obtain ⟨T, hT, h1⟩ := H.exists_turn_bounds
  obtain ⟨A, μ₁, hA, hμ₁, h2⟩ := H.exists_curve_bounds (ℓ := ℓ) hσ hK hκ
  obtain ⟨B, μ₂, hB, hμ₂, h3⟩ := H.exists_field_bounds (ℓ := ℓ) hσ hK hκ
  obtain ⟨P, μ₃, hP, hμ₃, h4⟩ := H.exists_isGraphPoint_guide hσ hK hκ hℓ
  obtain ⟨S, hS, hS1, hS2, hS3, hS4, hS5⟩ : ∃ S, 1 ≤ S ∧ 4 * K * T ^ 2 ≤ S ∧ 4 * T ^ 2 ≤ S ∧
      2 * B ≤ S ∧ P ≤ S ∧ A ≤ S := by
    refine ⟨4 * K * T ^ 2 + 4 * T ^ 2 + 2 * B + P + A, ?_⟩
    have : 0 ≤ 4 * K * T ^ 2 := by positivity
    have : 0 ≤ 4 * T ^ 2 := by positivity
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  refine ⟨10 * S ^ 3 + 2 * S + 23 * S ^ 4, min μ₁ (min μ₂ μ₃), ?_, by positivity,
    fun {η μ D h ξ V} G hμ q hq => ?_⟩
  · have := one_le_pow₀ hS (n := 3)
    have := one_le_pow₀ hS (n := 4)
    linarith
  obtain ⟨m1, m2, m3⟩ : μ ≤ μ₁ ∧ μ ≤ μ₂ ∧ μ ≤ μ₃ := by simpa using hμ
  obtain ⟨a1, -, -, -, -, -, a3, -⟩ := h2 G m1 q hq
  have b1 := h3 G m2 q hq (0, 1) (by simp) (by simp)
  obtain ⟨p1, p2, p3, p4, -⟩ := h4 G m3 q hq
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := h1 G.isStripHeight (ξ q) q.2 a1 ⟨hq.1.le, hq.2⟩
  have hn : 0 < (guideTurn (stripTurn μ ν h) ξ q).im :=
    H.stripTurn_pos G.isStripHeight (a1.trans_lt (by linarith [H.width_pos])) _
  have hμ0 := G.isStripHeight.pos
  intro ν' n u v x y V' b hb e
  have hb' : ‖b‖ = 1 := by obtain rfl | rfl := hb <;> simp
  set f := graphFrame u (graphShear σ u v x) b with hf
  have e1 : ‖f‖ ≤ 4 := (p1.norm_graphFrame_le b).trans_eq (by rw [hb', mul_one])
  have e2 : turnCoord n e = f := turnCoord_turnFrame hn f
  have hv : ‖v‖ ≤ 1 := (sq_le_one_iff₀ (norm_nonneg v)).1 (by linarith [sq_nonneg u, p3])
  have hu : |u| ≤ 1 := by rw [abs_of_pos] <;> linarith [p1.mem.1, p1.mem.2]
  have hx : ‖x‖ ≤ S := p1.norm_speed_le.trans hS4
  have hy : ‖y‖ ≤ S := p1.norm_slope_le.trans hS4
  obtain ht | ht := le_or_gt q.2 (D - μ * d)
  · have c1 : stripNorm (h q.2) (e, 0) ≤ T * 4 := (t4 e).trans (by
      rw [← e2] at e1
      exact mul_le_mul_of_nonneg_left e1 (by linarith))
    have c2 : stripNorm (h q.2) (V' (0, e, 0)) ≤ K * (T * 4) := by
      have := G.isGuide.stripNorm_fderiv_le q.1 _ (G.mem H hq) 0 (e, 0)
      rw [if_pos ht, abs_zero, mul_zero, zero_add] at this
      exact this.trans (by gcongr)
    have c3 : ‖turnCoord n (V' (0, e, 0)).1‖ ≤ S := by
      refine (t3 _).trans (le_trans ?_ hS1)
      calc _ ≤ T * (K * (T * 4)) := by gcongr; exact (stripNorm_fst_le _).trans c2
        _ = _ := by ring
    have c4 : |(V' (0, e, 0)).2| ≤ S := by
      refine (abs_snd_le_stripNorm _).trans (c2.trans (le_trans ?_ hS1))
      calc _ = 4 * K * (T * 1) := by ring
        _ ≤ 4 * K * (T * T) := by gcongr
        _ = _ := by ring
    have c5 : ‖turnRate n (fderiv ℝ ν' (ξ q, q.2) (e, 0))‖ ≤ S := by
      refine (t6 (e, 0)).trans (le_trans ?_ hS2)
      rw [abs_zero, zero_div, add_zero]
      have : (if q.2 ≤ μ then ‖e‖ else 0) ≤ T * 4 := by
        split_ifs with h5
        · exact (t5 h5 e).trans (by
            rw [← e2] at e1
            exact mul_le_mul_of_nonneg_left e1 (by linarith))
        · positivity
      calc _ ≤ T * (T * 4) := by gcongr
        _ = _ := by ring
    have c6 := norm_graphTerm_le hσ hS hv hu hx hy c5 c3 c4
    have c7 : ‖((b.im * ((V' (0, fderiv ℝ ξ q (0, 1), 1)).2 / u ^ 2) : ℝ) : ℂ)‖ ≤ S := by
      rw [if_pos ht, mul_one] at b1
      have d1 : |(V' (0, fderiv ℝ ξ q (0, 1), 1)).2| ≤ B := (abs_snd_le_stripNorm _).trans b1
      have d2 : |b.im| ≤ 1 := (abs_im_le_norm b).trans hb'.le
      have d3 : 1 / 2 ≤ u ^ 2 :=
        (by norm_num : (1 / 2 : ℝ) ≤ (15 / 16) ^ 2).trans
          (pow_le_pow_left₀ (by norm_num) p1.mem.1 2)
      rw [norm_real, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by linarith : 0 < u ^ 2)]
      refine le_trans (mul_le_of_le_one_left (by positivity) d2) (le_trans ?_ hS3)
      rw [div_le_iff₀ (by linarith)]
      linarith [mul_le_mul_of_nonneg_left d3 (by linarith : 0 ≤ 2 * B)]
    refine (norm_sub_le_of_le c6 c7).trans ?_
    have : 0 ≤ S ^ 4 := by positivity
    linarith
  · have h5 : μ < q.2 := by linarith [G.isStripHeight.lt]
    have h6 : n = (μ ^ 2 : ℝ) * I := by
      rw [ofReal_pow]
      exact H.stripTurn_eq_sq G.isStripHeight ht.le _
    have c1 : turnRate n (fderiv ℝ ν' (ξ q, q.2) (e, 0)) = 0 := by
      rw [H.fderiv_stripTurn_right G.isStripHeight _ h5]
      simp [turnRate]
    have hu0 : u ≠ 0 := by linarith [p1.mem.1]
    obtain ⟨c2, -⟩ := G.fderiv_field H ⟨h5, hq.2⟩ hu0 e
    obtain ⟨-, c3⟩ := G.fderiv_field H ⟨h5, hq.2⟩ hu0 (fderiv ℝ ξ q (0, 1))
    set l := (V' (0, 0, 1)).2 with hl
    have c4 : |l| ≤ 2 * B / μ := by
      rw [if_neg (not_le.2 ht), abs_one] at b1
      have := (abs_snd_le_stripNorm _).trans b1
      rw [← c3]
      refine this.trans ?_
      rw [mul_comm 2 B, mul_div_assoc]
      gcongr
      rw [le_div_iff₀ hμ0, add_mul, div_mul_cancel₀ _ hμ0.ne']
      linarith [G.isStripHeight.le_one]
    have c5 (a : ℂ) : turnCoord n a = ⟨μ * a.re, a.im / μ⟩ := by
      rw [h6, turnCoord_mul_I, Real.sqrt_sq hμ0.le]
    have c6 : e.im / μ = f.im := by rw [← e2, c5]
    have c7 : turnCoord n ((-(e.im * l) : ℝ) * I) = (-(f.im * l) : ℝ) * I := by
      rw [c5, ← c6]
      apply Complex.ext <;> simp
      ring
    have c8 : v.im = 0 := by
      have := (G.isGuide.field_eq q.1 q.2 ⟨h5, hq.2⟩).1
      have h7 : v = ⟨_, _⟩ := c5 (guideField ξ V q).1
      rw [h7]
      exact div_eq_zero_iff.2 (.inl this)
    have c9 : ‖x‖ ≤ S * μ := by
      rw [H.height_eq_sq G.isStripHeight ht.le, Real.sqrt_sq hμ0.le] at a3
      exact a3.trans (by gcongr)
    have c10 : y = graphSlope σ u v x := p2
    rw [c10] at hy
    rw [c1, c2, c3, c7, c10]
    refine (norm_neckTerm_sub_le hσ hS hμ0 G.isStripHeight.le_one c8
      ⟨by linarith [p1.mem.1], p1.mem.2⟩ p3 (by linarith [(p1.sub_mem hσ).1]) c9 hy
      (p4.trans (by gcongr)) (c4.trans (by gcongr))
        hb).trans ?_
    have : 0 ≤ S ^ 3 := by positivity
    linarith

end SeibergWitten.HeegaardPlug
