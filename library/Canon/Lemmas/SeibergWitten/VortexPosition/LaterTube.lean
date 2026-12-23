/-
Stable sheets from each height on.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.SlowChange
import Canon.Lemmas.SeibergWitten.VortexPosition.StableTube

/-!
# Stable sheets from each height on

## Main result

* `SeibergWitten.VortexPosition.IsStableTube.mono`
-/

namespace SeibergWitten.VortexPosition

/-- Sheets that wind as often as possible do so from each height on. -/
theorem IsStableTube.mono {τ φ S S' : ℝ} {k q q' : ℕ} {a : Fin q → ℂ → ℂ} {a' : Fin q' → ℂ → ℂ}
    (h : IsStableTube τ φ S k a a') (hS : S ≤ S') : IsStableTube τ φ S' k a a' where
  pos := h.pos
  exp_ne_one := h.exp_ne_one
  isSheets := h.isSheets.mono hS
  isSheets_neg := h.isSheets_neg.mono hS
  ne_zero b hb := h.ne_zero b (hS.trans_lt hb)
  exists_le_prod j μ hj hμ h0 := (h.exists_le_prod j μ hj hμ h0).imp fun _ h1 =>
    ⟨h1.1, h1.2.imp fun _ h2 => ⟨h2.1, fun b hb => h2.2 b (hS.trans_lt hb)⟩⟩
  exists_le_prod_neg j μ hj hμ h0 := (h.exists_le_prod_neg j μ hj hμ h0).imp fun _ h1 =>
    ⟨h1.1, h1.2.imp fun _ h2 => ⟨h2.1, fun b hb => h2.2 b (hS.trans_lt hb)⟩⟩
  exists_rates hk := by
    obtain ⟨Λ, Λ', ⟨c, hc, h1⟩, h2⟩ := h.exists_rates hk
    exact ⟨Λ, Λ', ⟨c, hc, fun b hb => h1 b (hS.trans_lt hb)⟩, h2⟩

end SeibergWitten.VortexPosition
