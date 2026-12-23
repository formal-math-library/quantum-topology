/-
Frames of the normal planes along the surface of a guide.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuideTerm

/-!
# Frames along the surface of a guide

We find the rates at which the frame of the normal planes changes along the surface of a guide.

## Main definitions

* `SeibergWitten.HeegaardPlug.guideFrame`: the frame.
* `SeibergWitten.HeegaardPlug.guideCoord`: the coordinates in the frame.
-/

open Set

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The frame of the normal planes along the curve. -/
def guideFrame (σ : ℝ) (ν : ℂ × ℝ → ℂ) (ξ : ℝ × ℝ → ℂ) (V : ℝ × ℂ × ℝ → ℂ × ℝ) (q : ℝ × ℝ) :
    ℂ →L[ℝ] ℂ :=
  turnFrame (guideTurn ν ξ q) ∘L graphFrame (guideField ξ V q).2
    (graphShear σ (guideField ξ V q).2 (guidePart ν ξ V q) (guideSpeed ν ξ q))

/-- The coordinates in the frame of the normal planes. -/
def guideCoord (σ : ℝ) (ν : ℂ × ℝ → ℂ) (ξ : ℝ × ℝ → ℂ) (V : ℝ × ℂ × ℝ → ℂ × ℝ) (q : ℝ × ℝ) :
    ℂ →L[ℝ] ℂ :=
  graphCoord (guideField ξ V q).2 (graphShear σ (guideField ξ V q).2 (guidePart ν ξ V q)
    (guideSpeed ν ξ q)) ∘L turnCoord (guideTurn ν ξ q)

variable {σ K κ ℓ w δ k d : ℝ} {ν : ℂ × ℝ → ℂ} {r : ℝ → ℝ}

/-- The rates at which the frame of the normal planes changes along the curve. -/
theorem IsSqueezedStrip.exists_frame_bounds (H : IsSqueezedStrip w δ k d ν r) (hσ : |σ| = 1)
    (hK : 1 ≤ K) (hκ : 0 ≤ κ) (hℓ : 0 < ℓ) :
    ∃ C μ₀, 1 ≤ C ∧ 0 < μ₀ ∧ ∀ {η μ D : ℝ} {h : ℝ → ℝ} {ξ : ℝ × ℝ → ℂ} {V : ℝ × ℂ × ℝ → ℂ × ℝ},
      IsSqueezedGuide σ K κ ℓ η k d μ D ν r h ξ V → μ ≤ μ₀ → ∀ q : ℝ × ℝ, q.2 ∈ Ioo 0 D →
      ∀ a : ℝ × ℝ, |a.1| ≤ 1 → |a.2| ≤ 1 →
      let ν' := stripTurn μ ν h
      let u := (guideField ξ V q).2
      let u' := (fderiv ℝ V (q.1, ξ q, q.2) (a.1, fderiv ℝ ξ q a, a.2)).2
      let g := turnRate (guideTurn ν' ξ q) (fderiv ℝ ν' (ξ q, q.2) (fderiv ℝ ξ q a, a.2))
      ∃ ζ', (∀ b, HasDerivAt (fun s : ℝ => guideFrame σ ν' ξ V (q + s • a) b)
          (turnFrame (guideTurn ν' ξ q) (graphRate u u' (graphShear σ u (guidePart ν' ξ V q)
            (guideSpeed ν' ξ q)) ζ' g b)) 0) ∧
        HasDerivAt (fun s : ℝ => (guideField ξ V (q + s • a)).2) u' 0 ∧
        |u'| ≤ C * (if q.2 ≤ D - μ * d then 1 else 1 + |a.2| / μ) ∧ ‖ζ'‖ ≤ C ∧
        ‖g‖ ≤ C * (1 + |a.2| / μ) ∧ (D - μ * d < q.2 → g = 0) := by
  obtain ⟨A, μ₁, hA, hμ₁, h1⟩ := H.exists_curve_bounds (ℓ := ℓ) hσ hK hκ
  obtain ⟨B, μ₂, hB, hμ₂, h2⟩ := H.exists_isSlow hσ hK hκ hℓ
  obtain ⟨R, μ₃, hR, hμ₃, h3⟩ := H.exists_rate_bounds (ℓ := ℓ) hσ hK hκ
  have hB5 : 1 ≤ B ^ 5 := one_le_pow₀ hB
  refine ⟨B + 800 * B ^ 5 + R, min μ₁ (min μ₂ μ₃), by linarith, by positivity,
    fun {η μ D h ξ V} G hμ q hq a ha1 ha2 => ?_⟩
  obtain ⟨m1, m2, m3⟩ : μ ≤ μ₁ ∧ μ ≤ μ₂ ∧ μ ≤ μ₃ := by simpa using hμ
  have hμ0 := G.isStripHeight.pos
  obtain ⟨c1, a1, -, a3, -⟩ := h1 G m1 q hq
  obtain ⟨u', v', x', b1, b2, b3, b4, b6⟩ := h2 G m2 q hq a ha1 ha2
  obtain ⟨ζ', b7, b8, b5⟩ := exists_hasDerivAt_graphShear hσ hB hμ0 G.isStripHeight.le_one b1 b2 b3
    (by simpa using ⟨by linarith [a1.1], a1.2⟩) (by simpa using a3) (by simpa using b4)
  obtain ⟨d1, d2⟩ := h3 G m3 q hq a ha1 ha2
  have hz : |(ξ q).im| < δ := c1.trans_lt (by linarith [H.width_pos])
  have e1 : DifferentiableAt ℝ ξ q :=
    (G.isGuide.hasFDerivAt_curve ⟨by linarith [hq.1], hq.2⟩).differentiableAt
  have e2 := (hasFDerivAt_guideTurn e1 ((H.contDiffAt_stripTurn G.isStripHeight hz
    q.2).differentiableAt (by simp))).hasLineDerivAt a
  have e3 : HasDerivAt (fun s : ℝ => (guideField ξ V (q + s • a)).2)
      (fderiv ℝ V (q.1, ξ q, q.2) (a.1, fderiv ℝ ξ q a, a.2)).2 0 :=
    ((hasFDerivAt_guideField e1 (G.differentiableAt_field H hq)).hasLineDerivAt a).snd
  have hn : 0 < (guideTurn (stripTurn μ ν h) ξ q).im := H.stripTurn_pos G.isStripHeight hz _
  intro ν' u u₁ g
  have e4 : u' = u₁ := b1.unique e3
  rw [e4] at b6
  refine ⟨ζ', fun b => ?_, e3, b6.trans ?_, b8.trans ?_, d1.trans ?_, d2⟩
  · have := hasDerivAt_frame e2 e3 b7 (by simpa using hn) (by simpa using by linarith [a1.1]) b
    simp only [zero_smul, add_zero] at this
    exact this
  · exact mul_le_mul_of_nonneg_right (by linarith) (by split_ifs <;> positivity)
  · linarith
  · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end SeibergWitten.HeegaardPlug
