/-
The normal planes of the surface of a guide.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GraphPoint
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GraphTerm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuideRates

/-!
# The surface of a guide

The curve of a guide sweeps out a surface. We show that its normal planes have frames in which the
almost complex structure is near its standard form, and find the change of the field across the
curve.
-/

open Complex Set

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {σ K κ ℓ w δ k d : ℝ} {ν : ℂ × ℝ → ℂ} {r : ℝ → ℝ}

/-- The normal planes of the surface of a guide have the frame `graphFrame`. -/
theorem IsSqueezedStrip.exists_isGraphPoint_guide (H : IsSqueezedStrip w δ k d ν r) (hσ : |σ| = 1)
    (hK : 1 ≤ K) (hκ : 0 ≤ κ) (hℓ : 0 < ℓ) :
    ∃ C μ₀, 1 ≤ C ∧ 0 < μ₀ ∧ ∀ {η μ D : ℝ} {h : ℝ → ℝ} {ξ : ℝ × ℝ → ℂ} {V : ℝ × ℂ × ℝ → ℂ × ℝ},
      IsSqueezedGuide σ K κ ℓ η k d μ D ν r h ξ V → μ ≤ μ₀ → ∀ q : ℝ × ℝ, q.2 ∈ Ioo 0 D →
      let ν' := stripTurn μ ν h
      let u := (guideField ξ V q).2
      let v := guidePart ν' ξ V q
      let x := guideSpeed ν' ξ q
      let y := turnCoord (guideTurn ν' ξ q) (fderiv ℝ ξ q (0, 1))
      IsGraphPoint C σ u v x y ∧ y = graphSlope σ u v x ∧ ‖v‖ ^ 2 + u ^ 2 = 1 ∧
        ‖graphShear σ u v x‖ ≤ C * μ ∧ ‖v‖ * ‖x‖ ≤ C * μ := by
  obtain ⟨A, μ₁, hA, hμ₁, h1⟩ := H.exists_curve_bounds (ℓ := ℓ) hσ hK hκ
  obtain ⟨B, μ₂, hB, hμ₂, h2⟩ := H.exists_isSlow hσ hK hκ hℓ
  have hB4 : B ≤ B ^ 4 := le_self_pow₀ hB (by norm_num)
  refine ⟨A + 18 * B ^ 4, min μ₁ (min μ₂ (1 / (64 * B ^ 4))), by linarith, by positivity,
    fun {η μ D h ξ V} G hμ q hq => ?_⟩
  obtain ⟨m1, m2, m3⟩ : μ ≤ μ₁ ∧ μ ≤ μ₂ ∧ μ ≤ 1 / (64 * B ^ 4) := by simpa using hμ
  rw [le_div_iff₀ (by positivity)] at m3
  have hμ0 := G.isStripHeight.pos
  obtain ⟨-, a1, a2, a3, a4, a5, -, -⟩ := h1 G m1 q hq
  obtain ⟨u', v', x', b1, b2, b3, b4, -⟩ := h2 G m2 q hq (1, 0) (by simp) (by simp)
  obtain ⟨-, -, -, b5⟩ := exists_hasDerivAt_graphShear hσ hB hμ0 G.isStripHeight.le_one b1 b2 b3
    (by simpa using ⟨by linarith [a1.1], a1.2⟩) (by simpa using a3) (by simpa using b4)
  simp only [zero_smul, add_zero] at b5
  have h3 : 18 * B ^ 4 * μ ≤ (A + 18 * B ^ 4) * μ := by gcongr; linarith
  have h4 : B * μ ≤ B ^ 4 * μ := by gcongr
  have h5 : 0 ≤ B ^ 4 * μ := by positivity
  have h6 := isGraphPoint_graphSlope (C := A + 18 * B ^ 4) hσ a1 a2
    (b4.norm_mul_le.trans (by linarith)) (b5.trans (by linarith)) (b4.norm_le.trans (by linarith))
    (a4 ▸ a5.trans (by linarith))
      (by linarith)
  rw [← a4] at h6
  exact ⟨h6, a4, a2, b5.trans h3, b4.norm_mul_le.trans (by linarith)⟩

/-- From the time `μ` on the field of a guide changes across the curve as it changes along it. -/
theorem IsSqueezedGuide.fderiv_field {η μ D : ℝ} {h : ℝ → ℝ} {ξ : ℝ × ℝ → ℂ}
    {V : ℝ × ℂ × ℝ → ℂ × ℝ} (G : IsSqueezedGuide σ K κ ℓ η k d μ D ν r h ξ V)
    (H : IsSqueezedStrip w δ k d ν r) {q : ℝ × ℝ} (hq : q.2 ∈ Ioo μ D)
    (hu : (guideField ξ V q).2 ≠ 0) (e : ℂ) : let V' := fderiv ℝ V (q.1, ξ q, q.2)
    V' (0, e, 0) = ((-(e.im * (V' (0, 0, 1)).2) : ℝ) * I, 0) ∧
      (V' (0, e, 1)).2 = (V' (0, 0, 1)).2 := by
  intro V'
  have hμ := G.isStripHeight.pos
  have hq' : q.2 ∈ Ioo 0 D := ⟨hμ.trans hq.1, hq.2⟩
  have hV := G.differentiableAt_field H hq'
  have h4 := G.isGuide.divergence_eq_zero q.1 _ (G.mem' H hq')
  replace G := G.isGuide
  obtain ⟨h1, h2, h3⟩ := G.field_eq q.1 q.2 hq
  simp only [Prod.mk.eta] at h1 h2 h3
  have h5 : (V' (0, I, 0)).2 = 0 := by
    have e0 (h : ℝ) (u : ℂ × ℝ) :
        turnSq (h * I) u = h * u.1.re ^ 2 + u.1.im ^ 2 / h + u.2 ^ 2 := by
      simp [turnSq, quarterTurn]
      ring
    have e1 := (G.hasFDerivAt_turnSq q.1 q.2 hq').hasLineDerivAt (0, I, 0)
    have e2 : HasDerivAt (fun s : ℝ => V ((q.1, ξ q, q.2) + s • (0, I, 0))) (V' (0, I, 0)) 0 :=
      hV.hasFDerivAt.hasLineDerivAt (0, I, 0)
    have e3 := reCLM.hasFDerivAt.comp_hasDerivAt 0 e2.fst
    have e4 := imCLM.hasFDerivAt.comp_hasDerivAt 0 e2.fst
    have e5 : HasDerivAt (fun s : ℝ => (V ((q.1, ξ q, q.2) + s • (0, I, 0))).2)
      (V' (0, I, 0)).2 0 := e2.snd
    have e5 := (((e3.pow 2).const_mul (h q.2)).add ((e4.pow 2).div_const (h q.2))).add (e5.pow 2)
    have e6 := (e5.congr_of_eventuallyEq (f₁ := fun s : ℝ => turnSq (stripTurn μ ν h
      ((q.1, ξ q, q.2) + s • ((0 : ℝ), I, (0 : ℝ))).2) (V ((q.1, ξ q, q.2) + s • (0, I, 0))))
        (.of_forall fun s => by
          have : stripTurn μ ν h ((q.1, ξ q, q.2) + s • ((0 : ℝ), I, (0 : ℝ))).2 = h q.2 * I := by
            simp [stripTurn, hq.1.le]
          exact (congrArg (turnSq · _) this).trans (e0 _ _))).unique e1
    have e7 : (V (q.1, ξ q, q.2)).2 ≠ 0 := hu
    have e8 : (V' (0, I, 0)).1.re = 0 := h3
    simpa [h1, e8, e7] using e6
  have h6 : V' (0, I, 0) = (((-(V' (0, 0, 1)).2 : ℝ) : ℂ) * I, 0) := by
    refine Prod.ext (Complex.ext ?_ ?_) h5
    · simpa using h3
    · simp only [h2, Prod.fst_zero, zero_re, zero_add] at h4
      simpa using eq_neg_of_add_eq_zero_left h4
  have h7 (e : ℂ) : V' (0, e, 0) = ((-(e.im * (V' (0, 0, 1)).2) : ℝ) * I, 0) := by
    have e1 : ((0 : ℝ), e, (0 : ℝ)) =
        e.re • ((0 : ℝ), (1 : ℂ), (0 : ℝ)) + e.im • ((0 : ℝ), I, (0 : ℝ)) := by
      simp
    rw [e1, map_add, map_smul, map_smul, h6, h2]
    simp
    ring
  refine ⟨h7 e, ?_⟩
  have e1 : ((0 : ℝ), e, (1 : ℝ)) = (0, e, 0) + (0, 0, 1) := by simp
  rw [e1, map_add, Prod.snd_add, h7, zero_add]

end SeibergWitten.HeegaardPlug
