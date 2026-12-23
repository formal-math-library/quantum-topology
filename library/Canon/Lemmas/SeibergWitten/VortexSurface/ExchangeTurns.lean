/-
Turns of the functions on a wide strip which an exchange of two copies does not see.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.FramePotentials
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedPartners
import Canon.Lemmas.SeibergWitten.VortexSurface.ExchangedSides

/-!
# The exchange of two copies and turns of the first strip

Two copies of a three-manifold, and of a wide strip, are exchanged behind the edges of the strip. If
the functions on the strip of the first copy are turned between the edges, then this commutes with
the complex structure on both copies.

## Main results

* `FloerAnalysis.IsStripExchange.turnTerm_comp`, `FloerAnalysis.IsStripExchange.mixTerm_comp`: the
  parts of the exchange on the strip.
* `SeibergWitten.VortexSurface.ExchangeSide.AreSides.exchange_comp`: **the complex structure.**
-/

open ContinuousLinearMap (adjoint)
open FloerAnalysis FloerAnalysis.Orientation MeasureTheory FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot Set

noncomputable section

set_option maxSynthPendingDepth 3

namespace FloerAnalysis.IsStripExchange

variable {d : ℕ} {K : ℝ} {p : Fin d → Bool → ℝ} {B : Bool → Matrix (Fin d) (Fin d) ℝ} {υ : ℂ}
  {c s : ℝ → ℝ} (h : IsStripExchange K p B υ c s) {α β : ℝ}
  {l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {g : IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β} (hl : IsUnitaryFrame l)
  (hg : IsFrameMul l g)
include hl hg

/-- Complex linear frames commute with the part that is not exchanged. -/
theorem turnTerm_comp : h.turnTerm α β ∘L g = g ∘L h.turnTerm α β := by
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  filter_upwards [coeFn_fibreMul h.turnField (g f), coeFn_fibreMul h.turnField f,
    hg (eq_hermitian f), hg (eq_hermitian (h.turnTerm α β f))] with x h1 h2 h3 h4
  refine h1.trans (Eq.trans ?_ h4.symm)
  rw [h3, show h.turnTerm α β f x = h.turnField x (f x) from h2]
  change (s x * υ) • hermitian d (l x _) = hermitian d (l x ((s x * υ) • (hermitian d).symm (f x)))
  rw [map_complex_smul (hl.commute x)]
  rfl

/-- Frames between the edges do not change the part that is exchanged. -/
theorem mixTerm_comp : h.mixTerm α β ∘L g = h.mixTerm α β := by
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  filter_upwards [coeFn_fibreMul h.mixField (g f), coeFn_fibreMul h.mixField f,
    hg (eq_hermitian f)] with x h1 h2 h3
  refine h1.trans (Eq.trans ?_ h2.symm)
  rw [h3]
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · have h4 : h.mixField x = 0 := by
      change c x • realMatrix (B _) = 0
      rw [h.cos_eq_zero hx, zero_smul]
    rw [h4]
    rfl
  · rw [hl.eq_one hx]
    exact congrArg (h.mixField x) ((hermitian d).apply_symm_apply _)

end FloerAnalysis.IsStripExchange

namespace SeibergWitten.VortexSurface.ExchangeSide.AreSides

variable {D D' : SliceDatum} {n : ℕ} {Z : StripSize n} {B : Bool → Matrix (Fin n) (Fin n) ℝ}
  {E : ExchangeSide D.Slice n} {E' : ExchangeSide D'.Slice n}

/-- **Turns between the edges** of the first strip commute with the exchange of both copies. -/
theorem exchange_comp (h : AreSides D D' Z B E E') {l : ℝ → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)}
    (hl : IsUnitaryFrame l) (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β)
    {g c : IntervalFunctions n Z.α Z.β →L[ℝ] IntervalFunctions n Z.α Z.β}
    (hg : IsFrameTurn l g c) :
    h.exchange ∘L termSum (termSum g (.id ℝ _)) (.id ℝ _) =
      termSum (termSum g (.id ℝ _)) (.id ℝ _) ∘L h.exchange := by
  have h1 := h.isStripExchange.mixTerm_comp (α := Z.α) (β := Z.β) hl hg.isFrameMul
  refine exchange_comp_termSum (h.isStripExchange.turnTerm_comp hl hg.isFrameMul) h1 ?_
  have h2 := congrArg adjoint h1
  rw [ContinuousLinearMap.adjoint_comp] at h2
  nth_rw 1 [← h2]
  rw [← ContinuousLinearMap.comp_assoc, hl.comp_adjoint hα hβ hg, ContinuousLinearMap.id_comp]

end SeibergWitten.VortexSurface.ExchangeSide.AreSides
