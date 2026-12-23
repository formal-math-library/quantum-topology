/-
Official signs of ends exist for every set of labels.
-/
import Canon.Lemmas.MonopoleFloer.Signs.OfficialSums
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TotalLines

/-!
# Official signs of ends for all sets of labels

The official signs of ends are found with a first label. With one more label, whose limit is zero,
they exist for every set of labels, also if it is empty.

## Main results

* `FurtherProofs.InstantonKnot.AreAdjointSums.comp`: signs of sums for other labels.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsLimitLine.exists_areEndSigns_of_isGreenLine`: official
  signs of ends exist.
-/

open MeasureTheory UniformSpace
open scoped BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs

open InstantonKnot

/-- Signs of direct sums, for other labels. -/
theorem InstantonKnot.AreAdjointSums.comp {H S : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
    {𝓛 𝓜 : Type*} {σ : ℝ} {hσ : σ * σ = 1} {R : PathOperator H} {G : PathOperator S}
    {b : 𝓛 → H →L[ℝ] H} {β : 𝓛 → S →L[ℝ] S} {σ₁ σ₂ τ} (h : AreAdjointSums hσ R G b β σ₁ σ₂ τ)
    (f : 𝓜 → 𝓛) : AreAdjointSums hσ R G (fun s => b (f s)) (fun s => β (f s))
      (fun s t => σ₁ (f s) (f t)) (fun s t => σ₂ (f s) (f t)) fun s t => τ (f s) (f t) :=
  ⟨h.isGreenLine_left.comp f, h.isGreenLine_right.comp f, h.isGreenLine.comp f, h.isAdjointSum⟩

/-- **There are official signs** of ends for every set of labels. -/
theorem MonopoleKnot.SliceDatum.IsLimitLine.exists_areEndSigns_of_isGreenLine {D : SliceDatum}
    {β : D.ZeroTerm} {ρ : D.Limit → D.Limit →
      BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {𝓛 : Type*}
    {R : PathOperator H} {b : 𝓛 → H →L[ℝ] H}
    {σ₁ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)} (hρ : D.IsLimitLine ρ)
    (hβ : (D.line (.const ℝ β)).IsInvertible) (h₁ : IsGreenLine (one_mul (1 : ℝ)) R b σ₁) :
    ∃ τ₀, D.AreEndSigns β ρ R b σ₁ τ₀ := by
  obtain ⟨υ, hυ, h1⟩ := h₁.exists_option
  obtain ⟨τ₀, -, σ, hσ, h2⟩ := hρ.exists_areEndSigns hβ hυ
  have h3 := h2.comp (Prod.map some id : 𝓛 × D.Limit → Option 𝓛 × D.Limit)
  simp only [Prod.map_fst, h1] at h3
  exact ⟨_, hβ, σ, hσ, h3⟩

end FurtherProofs
