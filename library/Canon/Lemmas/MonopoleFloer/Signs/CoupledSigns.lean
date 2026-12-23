/-
The official sign of a path which is coupled to operators over a line.
-/
import Canon.Lemmas.MonopoleFloer.Signs.LimitSigns
import Canon.Lemmas.MonopoleFloer.Signs.OfficialSums

/-!
# Official signs of coupled paths

The linearised monopole equations along a path without clocks are coupled to operators over a line,
and then they become complex linear beside a partner.  So the official sign of the path is the ratio
of coherent signs and complex ones, which belongs to the ends of the path.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.AreEndSigns.hasClockSign`
-/

open ContinuousLinearMap Filter MeasureTheory Module Topology UniformSpace
open FurtherProofs.InstantonKnot
open scoped BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

/-- **The official sign of a path** without clocks. Its operators `b 1` are coupled to the operators
`b₁` over a line, whose sign is one. -/
theorem AreEndSigns.hasClockSign {D : SliceDatum} {β : D.ZeroTerm} {ρ : D.Limit → D.Limit →
      BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    {σ : D.Limit → D.Limit → BorderFunction (SquarePaths (Completion (SmoothSection D.pairs)))
      (SquarePaths (Completion (SmoothSection D.pairs)))}
    {H₁ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] {H' : Type*}
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] {𝓛 : Type*} {R₁ : PathOperator H₁}
    {R' : PathOperator H'} {β₁ : 𝓛 → H₁ →L[ℝ] H₁} {β' : H' →L[ℝ] H'}
    {σ₁ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H₁) (SquarePaths H₁)} {τ₀ J C}
    (h : D.AreEndSigns β ρ R₁ β₁ σ₁ τ₀) (hσ : IsPathLine β ρ σ) {l m : 𝓛} {s₀ t₀ : D.Limit}
    {s t : MovedEnd H₁ (Completion (SmoothSection D.pairs))} (hs : s.start = β - s₀.term)
    (ht : t.start = β - t₀.term) (hl : s.β₁ = β₁ l) (hm : t.β₁ = β₁ m)
    {b : unitInterval → ℝ →ᵇ D.ZeroTerm}
    {w : unitInterval → Fin 0 → SquarePaths (Completion (SmoothSection D.pairs))}
    (hb : IsMovedLine 1 (oppositeOperator (D.green β)) s t b w) {κ : ℝ} (hκ : 0 < κ)
    {b₁ : ℝ →ᵇ H₁ →L[ℝ] H₁} {N N'}
    {a : Fin 0 → SquarePaths (Completion (SmoothSection D.pairs))}
    (hc : IsCoupledLine 1 R₁ (oppositeOperator (D.green β)) R' J C κ s.toCoupledEnd
      t.toCoupledEnd β' b₁ (b 1) N N' a) {c : ℤ}
    (hr : IsRatioBeside 1 (greenSum R₁ (adjoint (oppositeOperator (D.green β)))) R' J C (s.path κ)
      (t.path κ) β' (τ₀ (l, s₀) (m, t₀)) c)
    (i₁ : (greenOperator R₁ b₁).IsInvertible)
    (h₁ : σ₁ l m (withoutBorder (greenOperator R₁ b₁)) = 1)
    {x : Fin 0 → ℝ → ℝ} {y : Fin 0 → D.Slice → Fin 3 → ℝ} {z : ℝ → MonopoleFloer.Field D.Slice}
    (hz : D.HasClockSign ρ x y t₀ s₀ z (frameSign (Pi.basisFun ℝ (Fin 0)) * (-1) ^ 0 *
      oppositeSigns σ s₀ t₀ (clockPath (oppositeOperator (D.green β)) (w 0) (b 0)))) :
    D.HasClockSign ρ x y t₀ s₀ z c := by
  have h2 := h.eq_mul hσ (l := l) (m := m) (s := s₀) (t := t₀) (k := 0) (n := 0) Even.zero
    (by simpa [hs] using hb.tendsto_atBot 0) (by simpa [ht] using hb.tendsto_atTop 0)
    (S₁ := withoutBorder (greenOperator R₁ b₁))
    (subset_hull _ ⟨b₁, hl ▸ hc.tendsto_fst_atBot, hm ▸ hc.tendsto_fst_atTop, rfl⟩)
    (isInvertible_withoutBorder i₁) (hb.isInvertible 0)
  rw [hc.eq_of_moved hκ hb hr i₁, h₁, one_mul] at h2
  have h3 : frameSign (Pi.basisFun ℝ (Fin 0)) = 1 := by
    rw [frameSign, Basis.det_isEmpty]
    simp
  rwa [h3, pow_zero, one_mul, one_mul, ← h2] at hz

end FurtherProofs.MonopoleKnot.SliceDatum
