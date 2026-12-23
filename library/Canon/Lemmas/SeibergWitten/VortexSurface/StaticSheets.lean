/-
A wide curve whose pages and sheets do not move.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.EdgeSheets
import Canon.Lemmas.SeibergWitten.VortexSurface.StaticCurve

/-!
# Curves with static pages and sheets

The curve on a wide strip is joined from a part over the strip between the edges and from the sheets
behind them. If these parts do not move, then neither does the curve.

## Main result

* `SeibergWitten.VortexSurface.EdgeSheets.IsJoined.isStatic`: the curve is static.
-/

open Set
open scoped Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} {g : ℕ} {X : EdgeSheets Y g} {Q : WideCurve Y g} {r ℓ c : ℝ}
  {q : Fin g → Bool → ℝ} {π₀ : ℝ × Y → ℂ} {L₀ L₀' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}

/-- **A wide curve is static** if its pages and sheets are, and its normal section. -/
theorem EdgeSheets.IsJoined.isStatic (h : X.IsJoined r ℓ q π₀ L₀ L₀' Q.π Q.L Q.L') (hc : c ≠ 0)
    (hv : ∀ t, Q.v t = Q.v 0) (hσ : ∀ t, Q.σ t = Q.σ 0)
    (hf : ∀ t y, ‖Q.σ 0 y‖ < Q.d → Q.foot (t, y) = (t, (Q.foot (0, y)).2))
    (h₀ : ∀ t y, (π₀ (t, y)).re ∈ Ioo 0 1 → ∀ t', π₀ (t', y) = ⟨(π₀ (t, y)).re, t' / c⟩ ∧
      L₀ (t', y) = L₀ (t, y) ∧ L₀' (t', y) = L₀' (t, y))
    (hX : ∀ i s, ∀ z ∈ sheetPart r ℓ q i s, X.point i s z = (c * z.im, (X.point i s z.re).2) ∧
      X.field i s z = X.field i s z.re ∧ X.value i s z = X.value i s z.re) : Q.IsStatic c := by
  have key (t t' : ℝ) (y : Y) (hL : Q.L (t, y) ≠ 0 ∨ Q.L' (t, y) ≠ 0) :
      Q.π (t', y) = ⟨(Q.π (t, y)).re, t' / c⟩ ∧ Q.L (t', y) = Q.L (t, y) ∧
        Q.L' (t', y) = Q.L' (t, y) := by
    rcases h.cases (t, y) with h1 | ⟨i, s, z, hz, -, h1⟩ | ⟨-, -, h1, h2⟩
    · obtain ⟨h2, h3, h4⟩ := h₀ t y h1 t'
      obtain ⟨h5, h6, h7⟩ := h.page (t, y) h1
      obtain ⟨h8, h9, h10⟩ := h.page (t', y) (by rwa [h2])
      exact ⟨by rw [h8, h2, h5], by rw [h9, h3, h6], by rw [h10, h4, h7]⟩
    · have hz' : (⟨z.re, t' / c⟩ : ℂ) ∈ sheetPart r ℓ q i s := hz
      obtain ⟨h2, h3, h4⟩ := hX i s z hz
      obtain ⟨h5, h6, h7⟩ := hX i s _ hz'
      have h8 : X.point i s ⟨z.re, t' / c⟩ = (t', y) := by
        rw [h5, mul_div_cancel₀ t' hc]
        exact Prod.ext rfl (congrArg Prod.snd (h2.symm.trans h1) :)
      obtain ⟨h9, h10⟩ := h.sheet i s z hz
      obtain ⟨h11, h12⟩ := h.sheet i s _ hz'
      rw [h1] at h9 h10
      rw [h8] at h11 h12
      exact ⟨by rw [h11, h9], ContinuousLinearMap.ext fun b => by rw [(h12 b).1, (h10 b).1, h3, h6],
        ContinuousLinearMap.ext fun b => by rw [(h12 b).2, (h10 b).2, h4, h7]⟩
    · exact absurd hL (by simp [h1, h2])
  refine ⟨hv, hσ, hf, fun t y _ hL => (key 0 t y hL).1, fun t y _ => ?_⟩
  by_cases h1 : Q.L (0, y) ≠ 0 ∨ Q.L' (0, y) ≠ 0
  · exact (key 0 t y h1).2
  by_cases h2 : Q.L (t, y) ≠ 0 ∨ Q.L' (t, y) ≠ 0
  · exact ⟨(key t 0 y h2).2.1.symm, (key t 0 y h2).2.2.symm⟩
  push Not at h1 h2
  rw [h1.1, h1.2, h2.1, h2.2]
  exact ⟨rfl, rfl⟩

end SeibergWitten.VortexSurface
