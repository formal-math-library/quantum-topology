/-
The rate at which the quarter turns change behind an edge.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeWall

/-!
# Quarter turns behind an edge

The wall behind an edge comes from the rate at which the quarter turns change along the lines. We
bound this rate and its change with the time.
-/

open Complex Set

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {σ K κ ℓ k d δ w : ℝ} {ν : ℂ × ℝ → ℂ} {r : ℝ → ℝ} {X : ℂ → ℂ}

theorem turnRate_add (ν a b : ℂ) : turnRate ν (a + b) = turnRate ν a + turnRate ν b := by
  apply Complex.ext <;> simp [turnRate] <;> ring

theorem exp_edgeTime_le {c : ℝ} (hκ : 0 ≤ κ) (hc : 1 / 2 ≤ c) (z : ℂ) :
    Real.exp (-κ * |(edgeTime c z).1|) ≤ Real.exp (-κ / 2 * |z.im|) := by
  have h1 : |(edgeTime c z).1| = c * |z.im| := by
    rw [edgeTime, abs_mul, abs_of_pos (by linarith)]
  rw [h1, Real.exp_le_exp]
  nlinarith [mul_nonneg hκ (abs_nonneg z.im)]

/-- The rate at which the quarter turn changes along the lines behind the edge. -/
theorem IsSqueezedStrip.exists_edgeRate_bounds (H : IsSqueezedStrip w δ k d ν r) (hσ : |σ| = 1)
    (hK : 1 ≤ K) (hκ : 0 ≤ κ) :
    ∃ C μ₀, 1 ≤ C ∧ 0 < μ₀ ∧ ∀ {η c μ D : ℝ} {h : ℝ → ℝ} {ξ : ℝ × ℝ → ℂ}
      {V U : ℝ × ℂ × ℝ → ℂ × ℝ} {W : Set (ℝ × ℂ × ℝ)} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ},
      IsEdgeField σ K κ ℓ η k d δ c μ D ν r h X ξ V U W J → μ ≤ μ₀ → ∀ z ∈ edgeStrip ℓ c μ D,
      z.re < 0 →
      let ν' := stripTurn μ ν h
      let q := edgeTime c z
      let g := turnRate (guideTurn ν' ξ q) (fderiv ℝ ν' (ξ q, q.2) (fderiv ℝ ξ q (0, -c), -c))
      let R (z : ℂ) := stripRate ν' (ξ (edgeTime c z), (edgeTime c z).2)
      ‖R z‖ ≤ C / μ ∧ ‖g + c * R z‖ ≤ C ∧
        ‖fderiv ℝ R z I‖ ≤ C / μ * Real.exp (-κ / 2 * |z.im|) := by
  obtain ⟨T, hT, h1⟩ := H.exists_turn_bounds
  obtain ⟨A, μ₀, hA, hμ₀, h2⟩ := H.exists_curve_bounds (ℓ := ℓ) hσ hK hκ
  obtain ⟨B, hB, h3⟩ := H.exists_stripRate_bound
  refine ⟨T * K + B * K, μ₀, by nlinarith, hμ₀, fun {η c μ D h ξ V U W J} N hμ z hz hz0 => ?_⟩
  have hc := N.scale_pos
  have hG := N.toIsSqueezedGuide
  have hμ0 := hG.isStripHeight.pos
  intro ν' q g R
  have hq : q.2 ∈ Ioo 0 D := N.edgeTime_mem_pos hz hz0
  obtain ⟨a1, -⟩ := h2 hG hμ q hq
  obtain ⟨-, -, -, -, -, b1⟩ := h1 hG.isStripHeight (ξ q) q.2 a1 ⟨hq.1.le, hq.2⟩
  obtain ⟨-, c1, c2⟩ := hG.isGuide.norm_curve_le q.1 q.2 ⟨hq.1.le, hq.2⟩
  have hTB : T * 1 ≤ T * K + B * K := by
    have : 0 ≤ B * K := by positivity
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · refine (b1 (0, 1)).trans ?_
    simp only [norm_zero, ite_self, zero_add, abs_one]
    rw [mul_div_assoc']
    gcongr
  · have e1 : g + c * R z = turnRate (guideTurn ν' ξ q) (fderiv ℝ ν' (ξ q, q.2)
        (fderiv ℝ ξ q (0, -c), 0)) := by
      have e2 : (fderiv ℝ ξ q (0, -c), -c) =
          (fderiv ℝ ξ q (0, -c), 0) + -c • ((0 : ℂ), (1 : ℝ)) := by
        simp
      have e3 : R z = turnRate (guideTurn ν' ξ q) (fderiv ℝ ν' (ξ q, q.2) (0, 1)) := rfl
      simp only [g, e2, e3, map_add, map_smul, turnRate_add, real_smul, turnRate_real_mul]
      push_cast
      ring
    rw [e1]
    refine (b1 (_, 0)).trans ?_
    rw [abs_zero, zero_div, add_zero]
    have e2 : (if q.2 ≤ μ then ‖fderiv ℝ ξ q (0, -c)‖ else 0) ≤ K := by
      split_ifs with ht
      · rw [if_pos (by linarith [hG.isStripHeight.lt])] at c2
        have e3 : fderiv ℝ ξ q (0, -c) = -c • fderiv ℝ ξ q (0, 1) := by rw [← map_smul]; simp
        rw [e3, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos hc]
        exact (mul_le_of_le_one_left (norm_nonneg _) N.scale_mem.2).trans
          ((le_add_of_nonneg_right (norm_nonneg _)).trans c2)
      · linarith
    have : 0 ≤ B * K := by positivity
    nlinarith
  · have e1 : HasDerivAt (fun s : ℝ => R (z + s • I)) (fderiv ℝ R z I) 0 :=
      (((N.contDiffOn_edgeRate H).contDiffAt ((isOpen_edgeStrip ℓ c μ D).mem_nhds
        hz)).differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt I
    have e2 (s : ℝ) : (edgeTime c (z + s • I)).2 = q.2 := by simp [q, edgeTime]
    have e3 : 0 ≤ (T * K + B * K) / μ * Real.exp (-κ / 2 * |z.im|) := by positivity
    obtain ht | ht := le_or_gt q.2 μ
    · have i1 (s : ℝ) : |(ξ (edgeTime c (z + s • I))).im| < δ :=
        N.im_lt _ (N.mem _ _ (N.edgeTime_mem (by simpa [edgeStrip] using hz)))
      have i2 : |(ξ q).im| < δ := N.im_lt _ (N.mem _ _ (N.edgeTime_mem hz))
      have i3 : HasDerivAt (fun s : ℝ => ξ (edgeTime c (z + s • I))) (fderiv ℝ ξ q (c, 0)) 0 := by
        have i4 := (((N.contDiffOn H).1.contDiffAt ((isOpen_edgeStrip ℓ c μ D).mem_nhds
          hz)).differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt I
        rw [(N.fderiv_curve H hz I).1, show edgeTime c I = (c, 0) by simp [edgeTime]] at i4
        exact i4
      have i4 : HasFDerivAt (stripRate ν) (fderiv ℝ (stripRate ν) (ξ q, q.2 / μ)) (ξ q, q.2 / μ) :=
        ((contDiffOn_stripRate (isOpen_strip δ) H.contDiffOn_turn fun p hp =>
          H.turn_pos p.1 p.2 hp.1).contDiffAt ((isOpen_strip δ).mem_nhds
            (show (ξ q, q.2 / μ) ∈ _ from ⟨i2, trivial⟩))).differentiableAt (by simp) |>.hasFDerivAt
      have i5 := (HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) i4 (i3.prodMk
        (hasDerivAt_const 0 (q.2 / μ))) (by simp [q])).const_mul ((μ⁻¹ : ℝ) : ℂ)
      have i6 := e1.unique (i5.congr_of_eventuallyEq (.of_forall fun s => by
        simp only [R, e2]
        exact H.stripRate_left hG.isStripHeight (i1 s) (by linarith [hG.isStripHeight.lt])))
      have i7 : ‖fderiv ℝ ξ q (c, 0)‖ ≤ K * Real.exp (-κ / 2 * |z.im|) := by
        have i8 : fderiv ℝ ξ q (c, 0) = c • fderiv ℝ ξ q (1, 0) := by rw [← map_smul]; simp
        rw [i8, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
        refine (mul_le_of_le_one_left (norm_nonneg _) N.scale_mem.2).trans
          (((le_add_of_nonneg_right (norm_nonneg _)).trans c1).trans ?_)
        exact mul_le_mul_of_nonneg_left (exp_edgeTime_le hκ N.scale_mem.1 z) (by linarith)
      have i8 := h3 (ξ q) (q.2 / μ) a1 ⟨div_nonneg hq.1.le hμ0.le, (div_le_one hμ0).2 ht⟩
        (fderiv ℝ ξ q (c, 0))
      rw [i6]
      refine (norm_mul_le_of_le (norm_real _).le (i8.trans
        (mul_le_mul_of_nonneg_left i7 (by linarith)))).trans ?_
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hμ0)]
      have : 0 ≤ T * K / μ * Real.exp (-κ / 2 * |z.im|) := by positivity
      calc _ = (B * K) / μ * Real.exp (-κ / 2 * |z.im|) := by ring
        _ ≤ _ := by
          gcongr
          nlinarith
    · have e4 : fderiv ℝ R z I = 0 := e1.unique ((hasDerivAt_const 0 _).congr_of_eventuallyEq
        (.of_forall fun s => by
          simp only [R, e2]
          exact H.stripRate_right hG.isStripHeight ht))
      rwa [e4, norm_zero]

end SeibergWitten.HeegaardPlug
