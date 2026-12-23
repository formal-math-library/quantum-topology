/-
The rates at which the field and the curve of a guide change.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuideVelocity

/-!
# Slow changes along the curve of a guide

Along the curve of a guide the field and the velocity of the curve change slowly in the sense of
`SeibergWitten.HeegaardPlug.IsSlow`.
-/

open Complex Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {σ K κ ℓ w δ k d : ℝ} {ν : ℂ × ℝ → ℂ} {r : ℝ → ℝ}

/-- The rate at which the quarter turn changes along the curve of a guide. -/
theorem IsSqueezedStrip.exists_rate_bounds (H : IsSqueezedStrip w δ k d ν r) (hσ : |σ| = 1)
    (hK : 1 ≤ K) (hκ : 0 ≤ κ) : ∃ C μ₀, 1 ≤ C ∧ 0 < μ₀ ∧ ∀ {η μ D : ℝ} {h : ℝ → ℝ}
      {ξ : ℝ × ℝ → ℂ} {V : ℝ × ℂ × ℝ → ℂ × ℝ}, IsSqueezedGuide σ K κ ℓ η k d μ D ν r h ξ V →
      μ ≤ μ₀ → ∀ q : ℝ × ℝ, q.2 ∈ Ioo 0 D →
      ∀ a : ℝ × ℝ, |a.1| ≤ 1 → |a.2| ≤ 1 →
        let g := turnRate (guideTurn (stripTurn μ ν h) ξ q)
          (fderiv ℝ (stripTurn μ ν h) (ξ q, q.2) (fderiv ℝ ξ q a, a.2))
        ‖g‖ ≤ C * (1 + |a.2| / μ) ∧ (D - μ * d < q.2 → g = 0) := by
  obtain ⟨C, hC, h1⟩ := H.exists_turn_bounds
  obtain ⟨A, μ₀, hA, hμ₀, h2⟩ := H.exists_curve_bounds (ℓ := ℓ) hσ hK hκ
  refine ⟨C * (2 * K), μ₀, one_le_mul_of_one_le_of_one_le hC (by linarith), hμ₀,
    fun {η μ D h ξ V} G' hμ q hq a ha1 ha2 => ?_⟩
  obtain ⟨g1, -⟩ := h2 G' hμ q hq
  obtain ⟨h3, -, G⟩ := G'
  have hμ0 := h3.pos
  obtain ⟨-, -, -, -, -, f⟩ := h1 h3 (ξ q) q.2 g1 ⟨hq.1.le, hq.2⟩
  constructor
  · refine (f _).trans ?_
    rw [mul_assoc]
    gcongr
    have h4 : 0 ≤ |a.2| / μ := by positivity
    have h5 : (if q.2 ≤ μ then ‖fderiv ℝ ξ q a‖ else 0) ≤ 2 * K := by
      split_ifs with h6
      · obtain ⟨-, e1, e2⟩ := G.norm_curve_le q.1 q.2 ⟨hq.1.le, hq.2⟩
        rw [if_pos (by linarith [h3.lt])] at e2
        have e3 : ‖fderiv ℝ ξ q (1, 0)‖ ≤ K :=
          (le_add_of_nonneg_right (norm_nonneg _)).trans (e1.trans (mul_le_of_le_one_right
            (by linarith) (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hκ)
              (abs_nonneg _)))))
        have e4 : ‖fderiv ℝ ξ q (0, 1)‖ ≤ K := (le_add_of_nonneg_right (norm_nonneg _)).trans e2
        rw [map_eq_fst_snd]
        refine (norm_add_le_of_le (norm_mul_le_of_le ((norm_real _).trans_le ha1) e3)
          (norm_mul_le_of_le ((norm_real _).trans_le ha2) e4)).trans_eq (by ring)
      · linarith
    calc _ ≤ 2 * K + 2 * K * (|a.2| / μ) := add_le_add h5 (le_mul_of_one_le_left h4 (by linarith))
      _ = _ := by ring
  · intro h4
    have h5 : μ < q.2 := by linarith [h3.lt]
    have h6 : h =ᶠ[𝓝 q.2] fun _ => μ ^ 2 :=
      (eventually_gt_nhds h4).mono fun t ht => H.height_eq_sq h3 (le_of_lt ht)
    rw [H.fderiv_stripTurn_right h3 _ h5, h6.deriv_eq, deriv_const]
    simp [turnRate]

/-- Along the curve of a guide the field and the velocity change slowly. -/
theorem IsSqueezedStrip.exists_isSlow (H : IsSqueezedStrip w δ k d ν r) (hσ : |σ| = 1)
    (hK : 1 ≤ K) (hκ : 0 ≤ κ) (hℓ : 0 < ℓ) : ∃ C μ₀, 1 ≤ C ∧ 0 < μ₀ ∧
      ∀ {η μ D : ℝ} {h : ℝ → ℝ} {ξ : ℝ × ℝ → ℂ} {V : ℝ × ℂ × ℝ → ℂ × ℝ},
        IsSqueezedGuide σ K κ ℓ η k d μ D ν r h ξ V → μ ≤ μ₀ → ∀ q : ℝ × ℝ, q.2 ∈ Ioo 0 D →
        ∀ a : ℝ × ℝ, |a.1| ≤ 1 → |a.2| ≤ 1 →
        let ν' := stripTurn μ ν h
        ∃ u' v' x', HasDerivAt (fun s : ℝ => (guideField ξ V (q + s • a)).2) u' 0 ∧
          HasDerivAt (fun s : ℝ => guidePart ν' ξ V (q + s • a)) v' 0 ∧
          HasDerivAt (fun s : ℝ => guideSpeed ν' ξ (q + s • a)) x' 0 ∧
          IsSlow C μ (guidePart ν' ξ V q) (guideSpeed ν' ξ q) u' v' x' ∧
          |u'| ≤ C * if q.2 ≤ D - μ * d then 1 else 1 + |a.2| / μ := by
  obtain ⟨T, hT, h1⟩ := H.exists_turn_bounds
  obtain ⟨A, μ₁, hA, hμ₁, h2⟩ := H.exists_curve_bounds (ℓ := ℓ) hσ hK hκ
  obtain ⟨B, μ₂, hB, hμ₂, h3⟩ := H.exists_field_bounds (ℓ := ℓ) hσ hK hκ
  obtain ⟨E, μ₃, hE, hμ₃, h4⟩ := H.exists_neck_bounds hσ hK hκ hℓ
  obtain ⟨R, μ₄, hR, hμ₄, h5⟩ := H.exists_rate_bounds (ℓ := ℓ) hσ hK hκ
  obtain ⟨S, hS, hS1, hS2, hS3, hS4, hS5, hS6⟩ : ∃ S, 1 ≤ S ∧ T ≤ S ∧ A ≤ S ∧ B ≤ S ∧ E ≤ S ∧
    R ≤ S ∧ K ≤ S := ⟨T + A + B + E + R + K, by constructorm* _ ∧ _ <;> linarith⟩
  refine ⟨10 * S ^ 4, min μ₁ (min μ₂ (min μ₃ μ₄)), by linarith [one_le_pow₀ hS (n := 4)],
    by positivity, fun {η μ D h ξ V} G' hμ q hq a ha1 ha2 => ?_⟩
  intro ν'
  obtain ⟨h6, -, G⟩ := id G'
  obtain ⟨m1, m2, m3, m4⟩ : μ ≤ μ₁ ∧ μ ≤ μ₂ ∧ μ ≤ μ₃ ∧ μ ≤ μ₄ := by simpa using hμ
  have hμ0 := h6.pos
  obtain ⟨a1, a3, a4, -, -, a5, a6, a7⟩ := h2 G' m1 q hq
  have b1 := h3 G' m2 q hq a ha1 ha2
  obtain ⟨c1, c2⟩ := h5 G' m4 q hq a ha1 ha2
  obtain ⟨t1, t2, t3, -⟩ := h1 h6 (ξ q) q.2 a1 ⟨hq.1.le, hq.2⟩
  have hz : |(ξ q).im| < δ := a1.trans_lt (by linarith [H.width_pos])
  have hn0 : 0 < (guideTurn ν' ξ q).im := H.stripTurn_pos h6 hz _
  have e1 : ContDiffAt ℝ ∞ ξ q := G.contDiffOn_curve.contDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, by linarith [hq.1], hq.2⟩)
  have e2 := G'.differentiableAt_field H hq
  have e3 := (H.contDiffAt_stripTurn h6 hz q.2).differentiableAt (by simp)
  have e4 : DifferentiableAt ℝ ξ q := e1.differentiableAt (by simp)
  obtain ⟨N', hN, d1⟩ : ∃ N', N' = fderiv ℝ ν' (ξ q, q.2) (fderiv ℝ ξ q a, a.2) ∧
      HasDerivAt (fun s : ℝ => guideTurn ν' ξ (q + s • a)) N' 0 :=
    ⟨_, rfl, (hasFDerivAt_guideTurn e4 e3).hasLineDerivAt a⟩
  obtain ⟨W, hW, d2⟩ : ∃ W, W = fderiv ℝ V (q.1, ξ q, q.2) (a.1, fderiv ℝ ξ q a, a.2) ∧
      HasDerivAt (fun s : ℝ => guideField ξ V (q + s • a)) W 0 :=
    ⟨_, rfl, (hasFDerivAt_guideField e4 e2).hasLineDerivAt a⟩
  obtain ⟨X, hX, d3⟩ : ∃ X, X = fderiv ℝ (fun x => fderiv ℝ ξ x (1, 0)) q a ∧
      HasDerivAt (fun s : ℝ => fderiv ℝ ξ (q + s • a) (1, 0)) X 0 :=
    ⟨_, rfl, ((((e1.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt
      (by simp)).hasFDerivAt).hasLineDerivAt a⟩
  have d4 := hasDerivAt_turnCoord d1 d2.fst (by simpa using hn0)
  have d5 := hasDerivAt_turnCoord d1 d3 (by simpa using hn0)
  simp only [zero_smul, add_zero] at d4 d5
  rw [← hW] at b1
  rw [← hN] at c1 c2
  have b2 : |W.2| ≤ B * if q.2 ≤ D - μ * d then 1 else 1 + |a.2| / μ :=
    (abs_snd_le_stripNorm W).trans b1
  have b3 : ‖turnCoord (guideTurn ν' ξ q) W.1‖ ≤
      T * (B * if q.2 ≤ D - μ * d then 1 else 1 + |a.2| / μ) :=
    (t3 _).trans (by gcongr; exact (stripNorm_fst_le W).trans b1)
  have hS7 : S ≤ 10 * S ^ 4 := by linarith [le_self_pow₀ hS (n := 4) (by norm_num)]
  refine ⟨_, _, _, d2.snd, d4, d5, ?_, b2.trans (mul_le_mul_of_nonneg_right (hS3.trans hS7)
    (by split_ifs <;> positivity))⟩
  have n1 : S ≤ S ^ 4 := le_self_pow₀ hS (by norm_num)
  have n2 : S ^ 2 ≤ S ^ 4 := pow_le_pow_right₀ hS (by norm_num)
  have n3 : S ^ 3 ≤ S ^ 4 := pow_le_pow_right₀ hS (by norm_num)
  have hμ1 := h6.le_one
  clear h1 h2 h3 h5
  obtain ht | ht := le_or_gt q.2 (D - μ * d)
  · rw [if_pos ht, mul_one] at b1 b2 b3
    obtain ⟨f1, -⟩ := a7 ht
    have f2 : ‖guidePart ν' ξ V q‖ ≤ S * μ := f1.trans (by gcongr)
    have f3 : ‖guideSpeed ν' ξ q‖ ≤ S * S := a6.trans (by gcongr; exact t2.trans hS1)
    have f4 : ‖turnRate (guideTurn ν' ξ q) N'‖ ≤ 2 * S / μ := by
      refine c1.trans ?_
      calc _ ≤ S * (1 / μ + 1 / μ) := by gcongr; rwa [le_div_iff₀ hμ0, one_mul]
        _ = _ := by ring
    have f5 : ‖X‖ ≤ 2 * S := by
      obtain ⟨-, i1, i2⟩ := G.norm_curve_le q.1 q.2 ⟨hq.1.le, hq.2⟩
      rw [if_pos ht] at i2
      have i3 : K * Real.exp (-κ * |q.1|) ≤ K := mul_le_of_le_one_right (by linarith)
        (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hκ) (abs_nonneg _)))
      rw [hX, map_eq_fst_snd]
      refine (norm_add_le_of_le (norm_mul_le_of_le ((norm_real _).trans_le ha1)
        (((le_add_of_nonneg_left (norm_nonneg _)).trans i1).trans (i3.trans hS6)))
          (norm_mul_le_of_le ((norm_real _).trans_le ha2)
            (((le_add_of_nonneg_left (norm_nonneg _)).trans i2).trans hS6))).trans_eq (by ring)
    have f6 : ‖turnCoord (guideTurn ν' ξ q) X‖ ≤ 4 * S ^ 3 / μ := by
      have i1 : 0 < √(h q.2) := Real.sqrt_pos.2 (H.height_apply_pos h6 _)
      have i2 : (√(h q.2))⁻¹ ≤ S / μ := by
        rw [le_div_iff₀ hμ0, inv_mul_le_iff₀ i1, mul_comm]
        exact t1.trans (by gcongr)
      have i3 : √(h q.2) ≤ S / μ := (t2.trans hS1).trans (le_div_self (by linarith) hμ0 hμ1)
      have i4 : stripNorm (h q.2) (X, 0) ≤ S / μ * (2 * S) + 2 * S * (S / μ) := by
        simp only [stripNorm, abs_zero, add_zero]
        rw [div_eq_mul_inv]
        gcongr
        exacts [(abs_re_le_norm X).trans f5, (abs_im_le_norm X).trans f5]
      refine (t3 X).trans ?_
      calc _ ≤ S * (S / μ * (2 * S) + 2 * S * (S / μ)) :=
            mul_le_mul hS1 i4 (stripNorm_nonneg _ _) (by linarith)
        _ = _ := by ring
    have f7 : ‖turnCoord (guideTurn ν' ξ q) W.1 - frameRate (turnRate (guideTurn ν' ξ q) N')
        (turnCoord (guideTurn ν' ξ q) (guideField ξ V q).1)‖ ≤ 5 * S ^ 2 := by
      refine (norm_sub_le_of_le (b3.trans (by gcongr : _ ≤ S * S)) ((norm_frameRate_le _ _).trans
        (by gcongr; exact f2 : _ ≤ 2 * (2 * S / μ) * (S * μ)))).trans_eq ?_
      field_simp
      ring
    have f8 : ‖turnCoord (guideTurn ν' ξ q) X - frameRate (turnRate (guideTurn ν' ξ q) N')
        (turnCoord (guideTurn ν' ξ q) (fderiv ℝ ξ q (1, 0)))‖ ≤ 8 * S ^ 3 / μ := by
      refine (norm_sub_le_of_le f6 ((norm_frameRate_le _ _).trans
        (by gcongr; exact f3 : _ ≤ 2 * (2 * S / μ) * (S * S)))).trans_eq ?_
      field_simp
      ring
    constructor
    · calc _ ≤ S * μ * (S * S) := by gcongr
        _ = S ^ 3 * μ := by ring
        _ ≤ _ := by gcongr; linarith
    · calc _ ≤ 5 * S ^ 2 * (S * S) := by gcongr
        _ = 5 * S ^ 4 := by ring
        _ ≤ _ := by linarith
    · calc _ ≤ S * μ * (8 * S ^ 3 / μ) := by gcongr
        _ = 8 * S ^ 4 := by field_simp
        _ ≤ _ := by linarith
    · exact f3.trans (by linarith)
    · exact f8.trans (by gcongr; linarith)
    · exact b2.trans ((hS3.trans hS7).trans (le_div_self (by linarith) hμ0 hμ1))
    · exact .inl ⟨f2.trans (by gcongr), f7.trans (by linarith)⟩
  · rw [if_neg (not_le.2 ht)] at b1 b2 b3
    have i1 : guideTurn ν' ξ q = μ ^ 2 * I := H.stripTurn_eq_sq h6 ht.le _
    have i2 (a : ℂ) : turnCoord (μ ^ 2 * I) a = ⟨μ * a.re, a.im / μ⟩ := by
      rw [← ofReal_pow, turnCoord_mul_I, Real.sqrt_sq hμ0.le]
    have i3 (b : ℂ) : frameRate 0 b = 0 := by simp [frameRate]
    have i4 : ‖guidePart ν' ξ V q‖ ≤ 1 := (sq_le_one_iff₀ (norm_nonneg _)).1 (by
      linarith [sq_nonneg (guideField ξ V q).2])
    have i5 : ‖guideSpeed ν' ξ q‖ ≤ S * μ := a6.trans (by
      rw [H.height_eq_sq h6 ht.le, Real.sqrt_sq hμ0.le]
      gcongr)
    have i6 : 1 + |a.2| / μ ≤ 2 / μ := by
      rw [le_div_iff₀ hμ0, add_mul, div_mul_cancel₀ _ hμ0.ne']
      linarith
    have i7 : ‖turnCoord (guideTurn ν' ξ q) W.1‖ ≤ 2 * S ^ 2 / μ := by
      refine b3.trans ?_
      calc _ ≤ S * (S * (2 / μ)) := by gcongr
        _ = _ := by ring
    have i8 : ‖turnCoord (guideTurn ν' ξ q) X‖ ≤ S := by
      rw [i1, hX]
      exact (h4 G' m3 q ⟨ht, hq.2⟩ a ha1 ha2).trans hS4
    rw [c2 ht, i3, i3, sub_zero, sub_zero]
    constructor
    · calc _ ≤ 1 * (S * μ) := by gcongr
        _ ≤ _ := by rw [one_mul]; gcongr
    · calc _ ≤ 2 * S ^ 2 / μ * (S * μ) := by gcongr
        _ = 2 * S ^ 3 := by field_simp
        _ ≤ _ := by linarith
    · calc _ ≤ 1 * S := by gcongr
        _ ≤ _ := by linarith
    · exact i5.trans ((mul_le_of_le_one_right (by linarith) hμ1).trans hS7)
    · exact i8.trans (hS7.trans (le_div_self (by linarith) hμ0 hμ1))
    · refine b2.trans ?_
      calc _ ≤ S * (2 / μ) := by gcongr
        _ = 2 * S / μ := by ring
        _ ≤ _ := by gcongr; linarith
    · have i9 (q : ℝ × ℝ) (hq : q.2 ∈ Ioo μ D) : (guideField ξ V q).1.im = 0 :=
        (G.field_eq q.1 q.2 hq).1
      have i10 : q.2 ∈ Ioo μ D := ⟨by linarith [h6.lt], hq.2⟩
      have i11 : ∀ᶠ s in 𝓝 (0 : ℝ), (q + s • a).2 ∈ Ioo μ D :=
        (Continuous.tendsto' (f := fun s : ℝ => (q + s • a).2) (by fun_prop) 0 q.2
          (by simp)).eventually (isOpen_Ioo.mem_nhds i10)
      have i12 : HasDerivAt (fun s : ℝ => (guideField ξ V (q + s • a)).1.im) W.1.im 0 :=
        imCLM.hasFDerivAt.comp_hasDerivAt 0 d2.fst
      have i13 : W.1.im = 0 := i12.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq
        (i11.mono fun s hs => i9 _ hs))
      rw [guidePart, i1, i2, i2, i9 q i10, i13]
      simp

end SeibergWitten.HeegaardPlug
