/-
The velocity of the curve of a guide in the neck.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuideCurve
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Velocities in the neck

In the neck the field of a guide may change fast along its curve. We show that the velocity of the
curve still changes slowly there.
-/

open Complex Set Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {σ K κ ℓ η w δ k d : ℝ} {ν : ℂ × ℝ → ℂ} {r : ℝ → ℝ}

section

variable {μ D : ℝ} {h : ℝ → ℝ} {ν' : ℂ × ℝ → ℂ} {ξ : ℝ × ℝ → ℂ} {V : ℝ × ℂ × ℝ → ℂ × ℝ}

theorem IsGuide.hasFDerivAt_curve (G : IsGuide σ K κ ℓ η μ d D ν' h ξ V) {q : ℝ × ℝ}
    (hq : q.2 ∈ Ioo (-ℓ) D) : HasFDerivAt ξ (fderiv ℝ ξ q) q :=
  ((G.contDiffOn_curve.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
    ⟨trivial, hq⟩)).differentiableAt (by simp)).hasFDerivAt

theorem hasFDerivAt_guideField {q : ℝ × ℝ} (hξ : DifferentiableAt ℝ ξ q)
    (hV : DifferentiableAt ℝ V (q.1, ξ q, q.2)) : HasFDerivAt (guideField ξ V)
      (fderiv ℝ V (q.1, ξ q, q.2) ∘L ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((fderiv ℝ ξ q).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)))) q :=
  hV.hasFDerivAt.comp q (hasFDerivAt_fst.prodMk (hξ.hasFDerivAt.prodMk hasFDerivAt_snd))

theorem hasFDerivAt_guideTurn {q : ℝ × ℝ} (hξ : DifferentiableAt ℝ ξ q)
    (hν : DifferentiableAt ℝ ν' (ξ q, q.2)) : HasFDerivAt (guideTurn ν' ξ)
      (fderiv ℝ ν' (ξ q, q.2) ∘L ((fderiv ℝ ξ q).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))) q :=
  hν.hasFDerivAt.comp q (hξ.hasFDerivAt.prodMk hasFDerivAt_snd)

end

/-- Bounds for the derivatives of the field along the curve of a guide. -/
theorem IsSqueezedStrip.exists_field_bounds (H : IsSqueezedStrip w δ k d ν r) (hσ : |σ| = 1)
    (hK : 1 ≤ K) (hκ : 0 ≤ κ) : ∃ C μ₀, 1 ≤ C ∧ 0 < μ₀ ∧ ∀ {η μ D : ℝ} {h : ℝ → ℝ}
      {ξ : ℝ × ℝ → ℂ} {V : ℝ × ℂ × ℝ → ℂ × ℝ}, IsSqueezedGuide σ K κ ℓ η k d μ D ν r h ξ V →
      μ ≤ μ₀ → ∀ q : ℝ × ℝ, q.2 ∈ Ioo 0 D →
      ∀ a : ℝ × ℝ, |a.1| ≤ 1 → |a.2| ≤ 1 →
        stripNorm (h q.2) (fderiv ℝ V (q.1, ξ q, q.2) (a.1, fderiv ℝ ξ q a, a.2)) ≤
          C * if q.2 ≤ D - μ * d then 1 else 1 + |a.2| / μ := by
  obtain ⟨C, hC, h1⟩ := H.exists_turn_bounds
  obtain ⟨A, μ₀, hA, hμ₀, h2⟩ := H.exists_curve_bounds (ℓ := ℓ) hσ hK hκ
  refine ⟨K + K * (C * (A * C + A) + 1), μ₀, ?_, hμ₀, fun {η μ D h ξ V} G' hμ q hq a ha1 ha2 => ?_⟩
  · have : 0 ≤ K * (C * (A * C + A) + 1) := by positivity
    linarith
  obtain ⟨g1, -, -, -, -, g3, g4, -⟩ := h2 G' hμ q hq
  have g2 := G'.mem H hq
  obtain ⟨h3, -, G⟩ := G'
  obtain ⟨-, f1, -, f2, -, -⟩ := h1 h3 (ξ q) q.2 g1 ⟨hq.1.le, hq.2⟩
  have h4 := G.stripNorm_fderiv_le q.1 _ g2 a.1 (fderiv ℝ ξ q a, a.2)
  have hμ0 := h3.pos
  have h5 : stripNorm (h q.2) (fderiv ℝ ξ q a, a.2) ≤ C * (A * √(h q.2) + |a.2| * A) + |a.2| := by
    have e1 : stripNorm (h q.2) (fderiv ℝ ξ q a, a.2) =
      stripNorm (h q.2) (fderiv ℝ ξ q a, 0) + |a.2| := by simp [stripNorm]
    have e2 := map_eq_fst_snd (fderiv ℝ ξ q) a
    rw [e1]
    gcongr
    refine (f2 _).trans ?_
    rw [e2, map_add, map_ofReal_mul, map_ofReal_mul]
    gcongr
    refine norm_add_le_of_le ?_ (norm_mul_le_of_le (norm_real _).le g3)
    rw [norm_mul, norm_real]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha1).trans g4
  refine h4.trans ?_
  have h6 : K * |a.1| ≤ K := mul_le_of_le_one_right (by linarith) ha1
  split_ifs with ht
  · rw [mul_one]
    refine add_le_add h6 (mul_le_mul_of_nonneg_left (h5.trans ?_) (by linarith))
    have : |a.2| * A ≤ A := mul_le_of_le_one_left (by linarith) ha2
    gcongr
  · have e1 : √(h q.2) = μ := by
      rw [H.height_eq_sq h3 (not_le.1 ht).le, Real.sqrt_sq hμ0.le]
    rw [e1] at h5
    have e3 : K * (C * A + 1) ≤ K * (C * (A * C + A) + 1) := by
      gcongr
      linarith [(by positivity : 0 ≤ A * C)]
    calc _ ≤ K + K / μ * (C * (A * μ + |a.2| * A) + |a.2|) := by gcongr
      _ = (K * (C * A + 1)) * 1 + K * (C * A + 1) * (|a.2| / μ) := by field_simp; ring
      _ ≤ (K + K * (C * (A * C + A) + 1)) * 1 + (K + K * (C * (A * C + A) + 1)) * (|a.2| / μ) := by
          gcongr <;> linarith
      _ = _ := by ring

/-- The second component of the velocity in the neck changes slowly. -/
theorem abs_deriv_le_of_slope {σ B C t : ℝ} (hσ : |σ| = 1) (hB : 1 ≤ B) (hC : 0 < C)
    {Y u v x y : ℝ → ℝ} {Y' u' v' x' y' : ℝ} (hY : HasDerivAt Y Y' t) (hu : HasDerivAt u u' t)
    (hv : HasDerivAt v v' t) (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t)
    (h : ∀ᶠ s in 𝓝 t, Y s * u s - σ * y s * (u s + v s * Y s) = v s * (1 + x s ^ 2))
    (h0 : C⁻¹ ≤ u t + v t * Y t) (h1 : |Y t| ≤ B) (h2 : |u t| ≤ B) (h3 : |v t| ≤ B)
    (h4 : |x t| ≤ B) (h5 : |y t| ≤ B) (h6 : |Y'| ≤ B) (h7 : |u'| ≤ B) (h8 : |v'| ≤ B)
    (h9 : |x'| ≤ B) : |y'| ≤ C * (20 * B ^ 3) := by
  have e := ((hY.mul hu).sub ((hy.const_mul σ).mul (hu.add (hv.mul hY)))).unique
    ((hv.mul ((hx.pow 2).const_add 1)).congr_of_eventuallyEq h)
  have e1 : σ * y' * (u t + v t * Y t) = Y' * u t + Y t * u' - σ * (y t * (u' + (v' * Y t +
      v t * Y'))) - (v' * (1 + x t ^ 2) + v t * (2 * (x t * x'))) := by
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply] at e
    linear_combination -e
  have hm {a b A A' : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ A') : |a * b| ≤ A * A' := by
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  have e2 : |σ * y' * (u t + v t * Y t)| ≤ B * B + B * B + 1 * (B * (B + (B * B + B * B))) +
      (B * (1 + B ^ 2) + B * (2 * (B * B))) := by
    rw [e1]
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (hm h6 h2) (hm h1 h7))) (hm hσ.le (hm h5 ((abs_add_le _ _).trans (add_le_add h7
        ((abs_add_le _ _).trans (add_le_add (hm h8 h1) (hm h3 h6))))))))) ((abs_add_le _ _).trans
          (add_le_add (hm h8 ?_) (hm h3 (hm abs_two.le (hm h4 h9))))))
    rw [abs_of_pos (by positivity), ← sq_abs]
    gcongr
  rw [abs_mul, abs_mul, hσ, one_mul, abs_of_pos ((inv_pos.2 hC).trans_le h0)] at e2
  have e3 : |y'| * C⁻¹ ≤ 20 * B ^ 3 := by
    refine (mul_le_mul_of_nonneg_left h0 (abs_nonneg _)).trans (e2.trans ?_)
    have := le_self_pow₀ hB (n := 3) (by norm_num)
    have := pow_le_pow_right₀ hB (by norm_num : 2 ≤ 3)
    linarith
  rwa [← div_eq_mul_inv, div_le_iff₀ hC, mul_comm] at e3

/-- In the neck the velocity of the curve of a guide changes slowly. -/
theorem IsSqueezedStrip.exists_neck_bounds (H : IsSqueezedStrip w δ k d ν r) (hσ : |σ| = 1)
    (hK : 1 ≤ K) (hκ : 0 ≤ κ) (hℓ : 0 < ℓ) : ∃ C μ₀, 1 ≤ C ∧ 0 < μ₀ ∧
      ∀ {η μ D : ℝ} {h : ℝ → ℝ} {ξ : ℝ × ℝ → ℂ} {V : ℝ × ℂ × ℝ → ℂ × ℝ},
        IsSqueezedGuide σ K κ ℓ η k d μ D ν r h ξ V → μ ≤ μ₀ →
        ∀ q : ℝ × ℝ, q.2 ∈ Ioo (D - μ * d) D →
        ∀ a : ℝ × ℝ, |a.1| ≤ 1 → |a.2| ≤ 1 →
          ‖turnCoord (μ ^ 2 * I) (fderiv ℝ (fun x => fderiv ℝ ξ x (1, 0)) q a)‖ ≤ C := by
  obtain ⟨A, μ₁, hA, hμ₁, h1⟩ := H.exists_curve_bounds (ℓ := ℓ) hσ hK hκ
  obtain ⟨B, μ₂, hB, hμ₂, h2⟩ := H.exists_field_bounds (ℓ := ℓ) hσ hK hκ
  refine ⟨K + (1 + A) * (20 * (A + B + K) ^ 3) + 2 * K, min μ₁ μ₂, ?_, lt_min hμ₁ hμ₂,
    fun {η μ D h ξ V} G' hμ q hq a ha1 ha2 => ?_⟩
  · have : 0 ≤ (1 + A) * (20 * (A + B + K) ^ 3) := by positivity
    linarith
  obtain ⟨h3, -, G⟩ := id G'
  have hμ0 := h3.pos
  have hE0 (q : ℝ × ℝ) (hq : q.2 ∈ Ioo (D - μ * d) D) : μ < q.2 ∧ 0 < q.2 := by
    have := h3.lt
    constructor <;> linarith [hq.1]
  have h4 (q : ℝ × ℝ) (hq : q.2 ∈ Ioo (D - μ * d) D) :
      guideTurn (stripTurn μ ν h) ξ q = μ ^ 2 * I :=
    H.stripTurn_eq_sq h3 hq.1.le _
  have h5 (a : ℂ) : turnCoord (μ ^ 2 * I) a = ⟨μ * a.re, a.im / μ⟩ := by
    rw [← ofReal_pow, turnCoord_mul_I, Real.sqrt_sq hμ0.le]
  have h6 : ContDiffAt ℝ ∞ ξ q := G.contDiffOn_curve.contDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, by linarith [(hE0 q hq).2], hq.2⟩)
  have h7 : HasFDerivAt (fderiv ℝ ξ) (fderiv ℝ (fderiv ℝ ξ) q) q :=
    ((h6.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  set L := fderiv ℝ (fderiv ℝ ξ) q with hL
  have h8 (b : ℝ × ℝ) : HasFDerivAt (fun x => fderiv ℝ ξ x b) (L.flip b) q := by
    simpa using h7.clm_apply (hasFDerivAt_const b q)
  have h9 (a b : ℝ × ℝ) : L a b = L b a := (contDiffAt_infty.1 h6 2).isSymmSndFDerivAt (by simp) a b
  rw [(h8 _).fderiv, L.flip_apply]
  have h10 : ‖L (1, 0) (1, 0)‖ ≤ K ∧ ‖L (0, 1) (1, 0)‖ ≤ K / μ := by
    obtain ⟨-, g1, g2⟩ := G.norm_curve_le q.1 q.2 ⟨(hE0 q hq).2.le, hq.2⟩
    rw [if_neg (not_le.2 hq.1)] at g2
    have e (b : ℝ × ℝ) : fderiv ℝ (fun x => fderiv ℝ ξ x (1, 0)) (q.1, q.2) b = L b (1, 0) := by
      rw [(h8 (1, 0)).fderiv, L.flip_apply]
    rw [e] at g1 g2
    refine ⟨(le_add_of_nonneg_left (norm_nonneg _)).trans (g1.trans ?_),
      (le_add_of_nonneg_left (norm_nonneg _)).trans g2⟩
    exact mul_le_of_le_one_right (by linarith)
      (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hκ) (abs_nonneg _)))
  have h14 (q : ℝ × ℝ) (hq : q.2 ∈ Ioo (D - μ * d) D) :
      let u := (guideField ξ V q).2
      let v := μ * (guideField ξ V q).1.re
      let x := μ * (fderiv ℝ ξ q (1, 0)).re
      let y := (fderiv ℝ ξ q (1, 0)).im / μ
      let Y := μ * (fderiv ℝ ξ q (0, 1)).re
      (fderiv ℝ ξ q (0, 1)).im / μ = -σ * x ∧ Y * u - σ * y * (u + v * Y) = v * (1 + x ^ 2) ∧
        (1 + A)⁻¹ ≤ u + v * Y ∧ |Y| ≤ A ∧ |u| ≤ A ∧ |v| ≤ A ∧ |x| ≤ A ∧ |y| ≤ A := by
    obtain ⟨-, g1, g2, g3, g4, g5, g6, -⟩ := h1 G' (hμ.trans (min_le_left _ _)) q
      ⟨(hE0 q hq).2, hq.2⟩
    have e1 : (guideField ξ V q).1.im = 0 := (G.field_eq q.1 q.2 ⟨(hE0 q hq).1, hq.2⟩).1
    simp only [guidePart, guideSpeed, h4 q hq, h5, e1, zero_div] at g2 g3 g4 g5 g6
    rw [H.height_eq_sq h3 hq.1.le, Real.sqrt_sq hμ0.le] at g6
    intro u v x y Y
    have e1 : 0 < u - σ * (conj (⟨v, 0⟩ : ℂ) * ⟨x, y⟩).im := by linarith
    obtain ⟨e2, e3⟩ := graphSlope_of_real hσ (v := ⟨v, 0⟩) (x := ⟨x, y⟩) rfl e1.ne'
    rw [← g4] at e2 e3
    have e4 := add_re_conj_mul_graphSlope hσ g2 e1.ne'
    rw [← g4] at e4
    have e5 : u + v * Y = u + (conj (⟨v, 0⟩ : ℂ) * ⟨Y, (fderiv ℝ ξ q (0, 1)).im / μ⟩).re := by simp
    have e6 : ‖(⟨v, 0⟩ : ℂ)‖ ≤ 1 :=
      (sq_le_one_iff₀ (norm_nonneg _)).1 (by linarith [sq_nonneg (guideField ξ V q).2])
    have e7 : ‖(⟨x, y⟩ : ℂ)‖ ≤ A := g6.trans (mul_le_of_le_one_right (by linarith) h3.le_one)
    have e8 : |σ * (conj (⟨v, 0⟩ : ℂ) * ⟨x, y⟩).im| ≤ A := by
      rw [abs_mul, hσ, one_mul]
      refine (abs_im_le_norm _).trans ?_
      rw [norm_mul, norm_conj]
      exact (mul_le_of_le_one_left (norm_nonneg _) e6).trans e7
    refine ⟨e2, e3, ?_, (abs_re_le_norm _).trans g5, ?_, (abs_re_le_norm _).trans (e6.trans hA),
      (abs_re_le_norm _).trans e7, (abs_im_le_norm _).trans e7⟩
    · rw [e5, e4, inv_eq_one_div]
      refine div_le_div₀ (by positivity) (by simp; positivity) e1 ?_
      linarith [neg_le_of_abs_le e8, g1.2]
    · rw [abs_of_pos] <;> linarith [g1.1, g1.2]
  have h15 (b : ℝ × ℝ) : HasDerivAt (fun s : ℝ => fderiv ℝ ξ (q + s • ((1 : ℝ), (0 : ℝ))) b)
      (L (1, 0) b) 0 := (h8 b).hasLineDerivAt (1, 0)
  have h16 : ∀ᶠ s in 𝓝 (0 : ℝ), (q + s • ((1 : ℝ), (0 : ℝ))).2 ∈ Ioo (D - μ * d) D := by
    simpa using hq
  have h17 : |μ * (L (1, 0) (1, 0)).re| ≤ K ∧ |μ * (L (0, 1) (1, 0)).re| ≤ K := by
    rw [abs_mul, abs_mul, abs_of_pos hμ0]
    constructor
    · exact (mul_le_of_le_one_left (abs_nonneg _) h3.le_one).trans ((abs_re_le_norm _).trans h10.1)
    · calc _ ≤ μ * (K / μ) := by gcongr; exact (abs_re_le_norm _).trans h10.2
        _ = K := by field_simp
  have h11 : |(L (1, 0) (1, 0)).im / μ| ≤ (1 + A) * (20 * (A + B + K) ^ 3) := by
    have e1 : DifferentiableAt ℝ V (q.1, ξ q, q.2) :=
      G'.differentiableAt_field H ⟨(hE0 q hq).2, hq.2⟩
    have e2 : HasDerivAt (fun s : ℝ => guideField ξ V (q + s • ((1 : ℝ), (0 : ℝ)))) _ 0 :=
      (hasFDerivAt_guideField (h6.differentiableAt (by simp)) e1).hasLineDerivAt (1, 0)
    have e3 := h2 G' (hμ.trans (min_le_right _ _)) q ⟨(hE0 q hq).2, hq.2⟩ (1, 0) (by simp) (by simp)
    set W := fderiv ℝ V (q.1, ξ q, q.2) (1, fderiv ℝ ξ q (1, 0), 0) with hW
    have e4 : HasDerivAt (fun s : ℝ => guideField ξ V (q + s • ((1 : ℝ), (0 : ℝ)))) W 0 := e2
    have e5 : stripNorm (h q.2) W ≤ B := by
      rw [if_neg (not_le.2 hq.1)] at e3
      simpa using e3
    have hre (f : ℝ → ℂ) (f' : ℂ) (hf : HasDerivAt f f' 0) :
        HasDerivAt (fun s => μ * (f s).re) (μ * f'.re) 0 :=
      (reCLM.hasFDerivAt.comp_hasDerivAt 0 hf).const_mul μ
    have him (f : ℝ → ℂ) (f' : ℂ) (hf : HasDerivAt f f' 0) :
        HasDerivAt (fun s => (f s).im / μ) (f'.im / μ) 0 :=
      (imCLM.hasFDerivAt.comp_hasDerivAt 0 hf).div_const μ
    obtain ⟨-, -, f1, f2, f3, f4, f5, f6⟩ := h14 q hq
    refine abs_deriv_le_of_slope hσ (by linarith) (by linarith) (hre _ _ (h15 (0, 1))) e4.snd
      (hre _ _ e4.fst) (hre _ _ (h15 (1, 0))) (him _ _ (h15 (1, 0)))
        (h16.mono fun s hs => (h14 _ hs).2.1) (by simpa using f1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simpa using f2.trans (by linarith)
    · simpa using f3.trans (by linarith)
    · simpa using f4.trans (by linarith)
    · simpa using f5.trans (by linarith)
    · simpa using f6.trans (by linarith)
    · rw [h9]
      linarith [h17.2]
    · exact (abs_snd_le_stripNorm W).trans (by linarith)
    · rw [abs_mul, abs_of_pos hμ0]
      have : μ * |W.1.re| ≤ stripNorm (h q.2) W := by
        rw [stripNorm, H.height_eq_sq h3 hq.1.le, Real.sqrt_sq hμ0.le, add_assoc]
        exact le_add_of_nonneg_right (by positivity)
      linarith
    · linarith [h17.1]
  have h12 : |(L (0, 1) (1, 0)).im / μ| ≤ K := by
    have e1 : HasDerivAt (fun s : ℝ => (fderiv ℝ ξ (q + s • ((1 : ℝ), (0 : ℝ))) (0, 1)).im / μ)
      ((L (1, 0) (0, 1)).im / μ) 0 := (imCLM.hasFDerivAt.comp_hasDerivAt 0 (h15 (0, 1))).div_const μ
    have e2 : HasDerivAt
        (fun s : ℝ => -σ * (μ * (fderiv ℝ ξ (q + s • ((1 : ℝ), (0 : ℝ))) (1, 0)).re))
        (-σ * (μ * (L (1, 0) (1, 0)).re)) 0 :=
        ((reCLM.hasFDerivAt.comp_hasDerivAt 0 (h15 (1, 0))).const_mul μ).const_mul (-σ)
    rw [h9, e1.unique (e2.congr_of_eventuallyEq (h16.mono fun s hs => (h14 _ hs).1)), abs_mul,
      abs_neg, hσ, one_mul]
    exact h17.1
  have h13 : L a (1, 0) = a.1 * L (1, 0) (1, 0) + a.2 * L (0, 1) (1, 0) :=
    map_eq_fst_snd (L.flip (1, 0)) a
  have h18 {a b A : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ A) : |a * b| ≤ A := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans hb
  rw [h5, h13]
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  have e1 : μ * (a.1 * L (1, 0) (1, 0) + a.2 * L (0, 1) (1, 0)).re =
    a.1 * (μ * (L (1, 0) (1, 0)).re) + a.2 * (μ * (L (0, 1) (1, 0)).re) := by simp; ring
  have e2 : (a.1 * L (1, 0) (1, 0) + a.2 * L (0, 1) (1, 0)).im / μ =
    a.1 * ((L (1, 0) (1, 0)).im / μ) + a.2 * ((L (0, 1) (1, 0)).im / μ) := by simp; ring
  simp only [e1, e2]
  linarith [abs_add_le (a.1 * (μ * (L (1, 0) (1, 0)).re)) (a.2 * (μ * (L (0, 1) (1, 0)).re)),
    abs_add_le (a.1 * ((L (1, 0) (1, 0)).im / μ)) (a.2 * ((L (0, 1) (1, 0)).im / μ)),
    h18 ha1 h17.1, h18 ha2 h17.2, h18 ha1 h11, h18 ha2 h12]

end SeibergWitten.HeegaardPlug
